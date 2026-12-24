#!/usr/bin/env python3
"""Merge only the reviewed tuple and apply byte-pinned overlays."""
import ast,base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();controller=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
UPSTREAM='94b921834d08a668fdba67f352c8781d37457b70';ORG='723de060d971a5dc65649eeb9c4253952b74794a';OLD='ebecf62e083034c8faae625e69c190530974ed38'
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
changed_existing={p for p in old if up[p]!=old[p] and p not in GENERATED}
need(changed_existing=={'reports/research/Actual196PositiveSampleProvenance/publication_manifest.json'},'unexpected nongenerated upstream revisions')
need(all(org[p]==old[p] for p in changed_existing),'organization edited an incoming manifest')
manifest_changes={"reports/research/Actual196PositiveSampleProvenance/publication_manifest.json":"7b2154f7d847320b440546fe8dd63d4aeb84c32e","reports/research/Actual196TwentyOneQueryAssignments/publication_manifest.json":"eef76f55a467695bb171c72c833521e5bd44ba5b","reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_publication_manifest.json":"0edf07fedb109e64283782ba330472757a65f780","reports/research/Actual196TwentyOneQueryAssignments/source_history/attempt_0001_source_manifest.json":"664d9463ebfa4063876989f49dc66daab61e62f9","reports/research/Actual196TwentyOneQueryAssignments/source_manifest.json":"5e3fe78cd0c678fb9bd4081b01e9081a0ee0169c"}
need(all(up.get(p,('',None))[1]==h for p,h in manifest_changes.items()),'incoming manifest identities differ')
added=set(up)-set(old);need(sum(p.endswith('.lean') for p in added)==21,'new Lean count differs')
git('config','user.name','P196 organization audit');git('config','user.email','noreply@github.com')
merge=subprocess.run(['git','-C',str(root),'merge','--no-commit','--no-ff','--no-edit',ORG])
unmerged={p for p in git('diff','--name-only','--diff-filter=U','-z').decode().split('\0') if p}
need(merge.returncode in (0,1) and unmerged<=GENERATED,'nongenerated merge conflict')
if unmerged:git('checkout',ORG,'--',*sorted(unmerged))
need(not git('diff','--name-only','--diff-filter=U'),'unresolved merge conflict')
expected=dict(org);expected.update({p:up[p] for p in added|changed_existing})
paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
need(paths==set(expected),'merged file universe differs from exact two-parent union')
for p in sorted(paths-GENERATED):need(blob((root/p).read_bytes())==expected[p][1],'merge changed nongenerated source: '+p)
need(len(added)==86,'new path count differs')
need(git('rev-parse',ORG+'^{tree}').decode().strip()=='d29c86c6c981add3bb821c202a12a23c85a6ae5b','completed baseline tree differs')

overlay=json.loads((controller/'audit/overlay.json').read_text());entries=overlay['entries']
need(overlay['research_parent']==UPSTREAM and overlay['organization_parent']==ORG,'overlay source tuple differs')
need({e['path'] for e in entries}==set(overlay['approved_paths']),'overlay identities differ')
applied=[]
normalizations=[]
for e in entries:
 p=e['path'];need(not p.startswith('lean/') and ((root/p).exists() or p in overlay['approved_new_paths']),'unapproved overlay path')
 previous=blob((root/p).read_bytes()) if (root/p).exists() else None
 if e.get('expected_before_blob'):need(previous==e['expected_before_blob'],'reviewed overlay input changed: '+p)
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+e['sha'],headers={'Accept':'application/vnd.github+json','User-Agent':'P196-final-bounded-reconciliation','Authorization':'Bearer '+os.environ['GH_TOKEN']})
 with urllib.request.urlopen(request,timeout=60) as response:value=json.load(response)
 need(value['encoding']=='base64','unexpected blob encoding');raw=base64.b64decode(value['content'])
 need(blob(raw)==e['sha']==value['sha'],'overlay byte identity differs')
 if e.get('normalization')=='remove-single-empty-eof-line':
  original=(root/p).read_bytes()
  need(original==raw+b'\n' and raw.endswith(b'\n') and not raw.endswith(b'\n\n'),'normalization changed more than the single EOF blank line')
  before_ast=ast.dump(ast.parse(original,filename=p),include_attributes=False)
  after_ast=ast.dump(ast.parse(raw,filename=p),include_attributes=False)
  need(before_ast==after_ast,'archive helper AST changed during EOF normalization')
  normalizations.append({'path':p,'before_git_blob':previous,'after_git_blob':e['sha'],'before_sha256':hashlib.sha256(original).hexdigest(),'after_sha256':hashlib.sha256(raw).hexdigest(),'removed_bytes':1,'ast_equivalent':True,'ast_dump_sha256':hashlib.sha256(before_ast.encode()).hexdigest()})
 destination=root/p;destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
 applied.append({'path':p,'previous_git_blob':previous,'current_git_blob':e['sha']})
proof=(root/'docs/audit/maintenance_intake_binding.json').read_bytes();binding=json.loads(proof)
need(hashlib.sha256(proof).hexdigest()=='560e48322fad753340aeabd11f828a61a6c10318d39f437d745f8339176dc064' and binding['status']=='passed','completed final source binding differs')
inputs={p:blob((root/p).read_bytes()) for p in paths if p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}}
pinned_inputs={p:h for p,(mode,h) in up.items() if p.startswith(('lean/P196/','lean/registry.d/')) or p in {'lean/registry.json','lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain'}}
need(inputs==pinned_inputs,'proof source identity changed during merge')
for p,h in binding['verification_tools_sha256'].items():need(hashlib.sha256((root/p).read_bytes()).hexdigest()==h,'verifier helper changed')
need(blob((root/'.github/workflows/verify.yml').read_bytes())=='4b1212f44706d204d02f5c3402eab42d29220f15','canonical proof workflow changed')
need(blob((root/'tools/verify_archive.py').read_bytes())==org['tools/verify_archive.py'][1],'archive acceptance controller changed')
record={'status':'prepared','research_parent':UPSTREAM,'organization_parent':ORG,'new_upstream_paths':len(added),'new_lean_modules':21,'generated_conflicts_resolved':sorted(unmerged),'applied_overlays':applied,'covered_baseline_scope':binding['current_scope'],'concurrent_modules_pending_artifact_binding':19,'exact_incoming_manifest_updates':manifest_changes,'new_compilation_claimed':False,'archive_profile_overlay_commit':'fb5df1300497e3a936ff17eb5bddf15e5fb3f877','archive_helper_eof_normalizations':normalizations}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
