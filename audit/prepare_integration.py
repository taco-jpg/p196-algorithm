#!/usr/bin/env python3
"""Merge only the reviewed tuple and apply byte-pinned overlays."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
UPSTREAM='ebecf62e083034c8faae625e69c190530974ed38';ORG='f58b929398c1b373881d6bbc1c5786f645c6ff60';OLD='dc10e2473f67a1036dd4ae8b387e51621dd0a0ff'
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
added=set(up)-set(old);need(sum(p.endswith('.lean') for p in added)==7,'new Lean count differs')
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
need(len(added)==48,'new path count differs')
need(git('rev-parse',ORG+'^{tree}').decode().strip()=='a17097a7149205f7be320ba7ce1fd30386c995b8','completed baseline tree differs')

overlay=json.loads((controller/'audit/overlay.json').read_text());entries=overlay['entries']
need(overlay['research_parent']==UPSTREAM and overlay['organization_parent']==ORG,'overlay source tuple differs')
need(len(entries)==len({e['path'] for e in entries}) and {e['path'] for e in entries}==set(overlay['approved_paths']),'overlay identities differ')
applied=[]
for e in entries:
 p=e['path'];need(not p.startswith('lean/') and ((root/p).exists() or p=='docs/audit/final_intake_binding.json'),'unapproved overlay path')
 previous=blob((root/p).read_bytes()) if (root/p).exists() else None
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+e['sha'],headers={'Accept':'application/vnd.github+json','User-Agent':'P196-final-bounded-reconciliation','Authorization':'Bearer '+os.environ['GH_TOKEN']})
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','unexpected blob encoding');raw=base64.b64decode(value['content'])
 need(blob(raw)==e['sha']==value['sha'],'overlay byte identity differs')
 destination=root/p;destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
 applied.append({'path':p,'previous_git_blob':previous,'current_git_blob':e['sha']})
proof=(root/'docs/audit/final_intake_binding.json').read_bytes();binding=json.loads(proof)
need(hashlib.sha256(proof).hexdigest()=='5083d1056adb5f77fe9d01fcd9708ee920b7c0825b3b4acbb2c89f5234e6d0cc' and binding['status']=='passed','completed final source binding differs')
inputs={p:blob((root/p).read_bytes()) for p in paths if p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}}
need(hashlib.sha256(json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()).hexdigest()==binding['current_mathematical_input_fingerprint_sha256'],'proof source identity changed during merge')
for p,h in binding['verification_tools_sha256'].items():need(hashlib.sha256((root/p).read_bytes()).hexdigest()==h,'verifier helper changed')
need(blob((root/'.github/workflows/verify.yml').read_bytes())=='4b1212f44706d204d02f5c3402eab42d29220f15','canonical proof workflow changed')
for p in ['tools/verify_archive.py','.github/actions/verify-archive/action.yml','.github/workflows/verify-archives.yml']:
 need(blob((root/p).read_bytes())==org[p][1],'archive profile unexpectedly changed')
record={'status':'prepared','research_parent':UPSTREAM,'organization_parent':ORG,'new_upstream_paths':len(added),'new_lean_modules':7,'generated_conflicts_resolved':sorted(unmerged),'applied_overlays':applied,'current_scope':binding['current_scope'],'new_compilation_claimed':False,'archive_profile_changes_excluded':True}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
