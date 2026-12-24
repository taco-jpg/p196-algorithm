#!/usr/bin/env python3
"""Merge only the reviewed tuple and apply byte-pinned overlays."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
UPSTREAM='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce';ORG='63bb16e2e44e6bcbabf248af17df54ec40fcd269';OLD='4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13'
GENERATED={'docs/catalog/files.csv','docs/catalog/sources.json','docs/catalog/projects.json','docs/catalog/archives.csv.gz','docs/catalog/duplicates.json','docs/catalog/summary.json','docs/catalog/audits.json','docs/catalog/endpoints.csv','docs/RESEARCH_INDEX.md','docs/DRAFT_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/FILE_INDEX.md','docs/ARCHIVE_CONTENTS.md','docs/COMPUTATION_INDEX.md'}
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
need(git('rev-parse','HEAD').decode().strip()==UPSTREAM,'wrong frozen research checkout')
for ref in [ORG,OLD]:
 if subprocess.run(['git','-C',str(root),'cat-file','-e',ref+'^{commit}'],capture_output=True).returncode:subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','origin',ref],check=True)
old=tree(OLD);up=tree(UPSTREAM);org=tree(ORG)
need(set(old)<=set(up),'upstream deleted research')
need({p for p in old if up[p]!=old[p]}<=GENERATED,'modified nongenerated upstream paths')
added=set(up)-set(old);need(sum(p.endswith('.lean') for p in added)==109,'new Lean count differs')
git('config','user.name','P196 organization audit');git('config','user.email','noreply@github.com')
merge=subprocess.run(['git','-C',str(root),'merge','--no-commit','--no-ff','--no-edit',ORG])
unmerged={p for p in git('diff','--name-only','--diff-filter=U','-z').decode().split('\0') if p}
need(merge.returncode in (0,1) and unmerged<=GENERATED,'nongenerated merge conflict')
if unmerged:git('checkout',ORG,'--',*sorted(unmerged))
need(not git('diff','--name-only','--diff-filter=U'),'unresolved merge conflict')
expected=dict(org);expected.update({p:up[p] for p in added})
paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
need(paths==set(expected),'merged file universe differs from exact two-parent union')
for p in sorted(paths-GENERATED):need(blob((root/p).read_bytes())==expected[p][1],'merge changed nongenerated source: '+p)
overlay=json.loads((controller/'audit/overlay.json').read_text())
need(overlay['base_research_commit']==UPSTREAM and overlay['organization_base']==ORG,'overlay parent mismatch')
approved={'tools/audit_checkpoints.py','tools/test_audit_checkpoints.py','.github/workflows/research-41ada-actual196-native-samples.yml','.github/workflows/research-4363-t240-acceptance.yml','reports/research/Actual196NativeSamples/README.md','reports/W20ScalarT240Acceptance.md','docs/GITHUB_REFERENCE_AUDIT.json','docs/catalog/coverage_annotations.json'}
need({e['path'] for e in overlay['entries']}==approved and len(overlay['entries'])==len(approved),'overlay path set differs')
applied=[]
for entry in overlay['entries']:
 p=entry['path'];h=entry['sha'];need(p in paths,'overlay source absent')
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-frozen-integration'}
 if os.environ.get('GH_TOKEN'):headers['Authorization']='Bearer '+os.environ['GH_TOKEN']
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+h,headers=headers)
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','blob encoding differs');raw=base64.b64decode(value['content']);need(blob(raw)==h==value['sha'],'overlay identity differs')
 (root/p).write_bytes(raw);applied.append({'path':p,'original_git_blob':expected[p][1],'current_git_blob':h})
record={'status':'prepared','research_parent':UPSTREAM,'organization_parent':ORG,'new_upstream_paths':len(added),'new_lean_modules':109,'generated_conflicts_resolved':sorted(unmerged),'overlays':applied}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
