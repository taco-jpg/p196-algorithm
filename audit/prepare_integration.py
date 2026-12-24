#!/usr/bin/env python3
"""Apply only byte-pinned reconciliation overlays to the published organization."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
PUBLICATION='92af573a93dc23479019fd189ca711318fb086a1';SOURCE='485abd0364fe5188b996da7f0bf326c3b5fc8a7c';AUDITED='9e18b921e36886b9faf4ada7b24b6445e2094483'
def need(v,m):
 if not v:raise AssertionError(m)
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def tree(ref):
 result={}
 for row in git('ls-tree','-rz','--full-tree',ref).split(b'\0'):
  if row:
   meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob source input');result[p.decode()]=(mode,h)
 return result
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
need(git('rev-parse','HEAD').decode().strip()==PUBLICATION,'wrong published checkout')
need(git('rev-parse','HEAD^{tree}').decode().strip()=='945f8877e56a78cca2d1b622aab1ebc64e675340','published tree differs')
need(git('rev-list','--parents','-n','1','HEAD').decode().split()[1:]==[SOURCE,AUDITED],'published parent order differs')
for ref in [SOURCE,AUDITED]:
 if subprocess.run(['git','-C',str(root),'cat-file','-e',ref+'^{commit}'],capture_output=True).returncode:subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','origin',ref],check=True)
pub=tree(PUBLICATION);up=tree(SOURCE);review=tree(AUDITED)
ledger=json.loads((root/'docs/audit/post_review_intake.json').read_text());added={r['path']:r['git_blob'] for r in ledger['added_files']}
need(len(added)==19 and set(pub)==set(review)|set(added)|{'docs/audit/post_review_intake.json'},'publication file universe differs')
need(all(pub[p]==review[p] for p in review if p!='README.md'),'audited organization core changed at publication')
need(all(pub[p][1]==h==up[p][1] for p,h in added.items()),'concurrent source identity differs')
need(sum(p.endswith('.lean') for p in added)==4,'new mathematical source count differs')
need(not git('status','--porcelain'),'published checkout is dirty')
git('config','user.name','P196 organization audit');git('config','user.email','noreply@github.com')
overlay=json.loads((controller/'audit/overlay.json').read_text())
need(overlay['published_organization_commit']==PUBLICATION,'overlay base mismatch')
entries=overlay['entries'];need(len(entries)==len({e['path'] for e in entries}),'duplicate overlay path')
need({e['path'] for e in entries}==set(overlay['approved_paths']),'unapproved overlay path')
new_allowed={'docs/audit/archive_receipt_collection.json'}
applied=[]
for entry in entries:
 p=entry['path'];h=entry['sha'];need((p in pub or p in new_allowed) and not p.startswith('lean/'),'overlay may not alter mathematical input')
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-published-reconciliation'}
 if os.environ.get('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+h,headers=headers)
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','blob encoding differs');raw=base64.b64decode(value['content']);need(blob(raw)==h==value['sha'],'overlay identity differs')
 (root/p).write_bytes(raw);applied.append({'path':p,'original_git_blob':pub[p][1] if p in pub else None,'current_git_blob':h})
record={'status':'prepared','published_organization_commit':PUBLICATION,'research_scope_commit':SOURCE,'preserved_added_paths':len(added),'overlays':applied}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
