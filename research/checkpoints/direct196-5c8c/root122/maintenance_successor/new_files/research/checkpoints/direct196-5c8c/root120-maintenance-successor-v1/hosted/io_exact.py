#!/usr/bin/env python3
"""Bounded exact Git and Actions reads; no repository mutation or proof execution."""
from pathlib import Path,PurePosixPath
import base64,hashlib,json,os,urllib.request,urllib.parse,zipfile,stat
REPO='taco-jpg/p196-algorithm'
API='https://api.github.com/repos/'+REPO
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):assert pin(b)==normal(p),'Complete byte identity mismatch'
def relative(name):
 p=PurePosixPath(name);assert name and not p.is_absolute() and '..' not in p.parts and '\\' not in name
 return p
def write_new(path,b):
 path=Path(path);assert not path.is_symlink()
 for parent in path.parents:assert not parent.is_symlink()
 if path.exists():assert path.is_file() and path.read_bytes()==b;return
 path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b)
class SafeRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,req,fp,code,msg,headers,newurl):
  out=super().redirect_request(req,fp,code,msg,headers,newurl)
  assert urllib.parse.urlparse(newurl).scheme=='https'
  if out is not None and urllib.parse.urlparse(req.full_url).netloc!=urllib.parse.urlparse(newurl).netloc:
   out.remove_header('Authorization')
  return out
OPENER=urllib.request.build_opener(SafeRedirect())
def get(url,limit):
 assert url.startswith(API+'/')
 headers={'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'p196-exact-hosted-restoration'}
 token=os.environ.get('GITHUB_TOKEN');assert token
 headers['Authorization']='Bearer '+token
 with OPENER.open(urllib.request.Request(url,headers=headers),timeout=120) as r:
  b=r.read(limit+1);assert len(b)<=limit
 return b
def get_json(path,limit=4000000):return json.loads(get(API+path,limit))
def blob(p,cache):
 sha=p.get('git_blob',p.get('blob'));assert len(sha)==40 and all(c in '0123456789abcdef' for c in sha)
 path=Path(cache)/sha
 if path.exists():b=path.read_bytes();exact(b,p);return b
 j=get_json('/git/blobs/'+sha,max(4000000,p['bytes']*2+2000))
 assert j['sha']==sha and j['encoding']=='base64' and j['size']==p['bytes']
 b=base64.b64decode(''.join(j['content'].split()),validate=True);exact(b,p);write_new(path,b);return b
def artifact_zip(a,cache):
 path=Path(cache)/(str(a['id'])+'.zip')
 meta=get_json('/actions/artifacts/'+str(a['id']))
 assert meta['id']==a['id'] and meta['name']==a['name'] and meta['size_in_bytes']==a['bytes'] and meta['expired'] is False
 assert meta['workflow_run']['id']==a['run_id']
 assert meta['digest'].removeprefix('sha256:')==a['sha256']
 if not path.exists():
  headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+os.environ['GITHUB_TOKEN'],'User-Agent':'p196-exact-hosted-restoration'}
  path.parent.mkdir(parents=True,exist_ok=True);tmp=path.with_suffix('.partial')
  assert not tmp.exists()
  with OPENER.open(urllib.request.Request(API+'/actions/artifacts/'+str(a['id'])+'/zip',headers=headers),timeout=120) as src,tmp.open('xb') as dst:
   count=0;h=hashlib.sha256()
   for b in iter(lambda:src.read(1048576),b''):
    count+=len(b);assert count<=a['bytes'];h.update(b);dst.write(b)
  assert count==a['bytes'] and h.hexdigest()==a['sha256'];tmp.replace(path)
 h=hashlib.sha256();count=0
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):count+=len(b);h.update(b)
 assert count==a['bytes'] and h.hexdigest()==a['sha256']
 return path
def extract_artifact_texts(archive,dest,allowed):
 with zipfile.ZipFile(archive) as z:
  names=[x.filename for x in z.infolist() if not x.is_dir()]
  assert len(names)==len(set(names)) and set(allowed)<=set(names)
  for i in z.infolist():
   if i.is_dir() or i.filename not in allowed:continue
   relative(i.filename);assert not stat.S_ISLNK(i.external_attr>>16)
   b=z.read(i);write_new(Path(dest)/i.filename,b)
