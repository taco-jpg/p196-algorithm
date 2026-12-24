#!/usr/bin/env python3
"""Apply only the byte-guarded reviewed metadata overlay after proof binding."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
def need(v,m):
 if not v:raise AssertionError(m)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
raw=(root/'docs/audit/concurrent_publication_binding.json').read_bytes();binding=json.loads(raw)
need(binding['status']=='passed' and binding['current_upstream_commit']=='696a4dd23f2105cf35316b542ea4966293a0efa6' and binding['organization_parent_commit']=='acf9249cd35f436167b9431e5bf6e112cf6c20d3','new source binding incomplete')
need(tuple(binding['current_scope'][k] for k in ['active_lean_modules','registered_projects','endpoint_registrations','unique_endpoint_names'])==(6858,560,12213,11616),'bound scope differs')
o=json.loads((controller/'audit/overlay.json').read_text());need(o['research_parent']==binding['current_upstream_commit'] and o['organization_parent']==binding['organization_parent_commit'],'overlay tuple differs')
need(set(o['approved_paths'])=={e['path'] for e in o['entries']},'unreviewed overlay path')
applied=[]
for e in o['entries']:
 p=e['path'];destination=root/p;need(destination.is_file() and not p.startswith(('lean/','tools/')),'unreviewed source/tooling mutation')
 old=destination.read_bytes();need(blob(old)==e['expected_before_blob'],'overlay input changed: '+p)
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+e['sha'],headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+os.environ['GH_TOKEN'],'User-Agent':'P196-end-head-audit'})
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','unexpected blob encoding');data=base64.b64decode(value['content'])
 need(blob(data)==e['sha']==value['sha'],'overlay payload differs')
 destination.write_bytes(data);applied.append({'path':p,'before_git_blob':e['expected_before_blob'],'after_git_blob':e['sha'],'after_sha256':hashlib.sha256(data).hexdigest()})
record={'status':'applied','binding_sha256':hashlib.sha256(raw).hexdigest(),'files':applied,'tools_changed':False,'proof_sources_changed':False}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
