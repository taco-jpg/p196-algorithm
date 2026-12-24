#!/usr/bin/env python3
"""Merge the two exact reviewed parents; resolve only the canonical generated outputs."""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve();out=pathlib.Path(sys.argv[2]).resolve()
UP='1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86';ORG='06cb407aabc0d84d11b574b14bdc66c34f7188d5';OLD='94b921834d08a668fdba67f352c8781d37457b70'
GENERATED={'docs/catalog/files.csv','docs/catalog/sources.json','docs/catalog/projects.json','docs/catalog/archives.csv.gz','docs/catalog/duplicates.json','docs/catalog/summary.json','docs/catalog/audits.json','docs/catalog/endpoints.csv','docs/RESEARCH_INDEX.md','docs/DRAFT_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/FILE_INDEX.md','docs/ARCHIVE_CONTENTS.md','docs/COMPUTATION_INDEX.md'}
def need(v,m):
 if not v:raise AssertionError(m)
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def tree(ref):
 result={}
 for row in git('ls-tree','-rz',ref).split(b'\0'):
  if row:
   meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob input');result[p.decode()]=(mode,h)
 return result
need(git('rev-parse','HEAD').decode().strip()==UP,'wrong frozen upstream')
for ref in [ORG,OLD]:
 if subprocess.run(['git','-C',str(root),'cat-file','-e',ref+'^{commit}'],capture_output=True).returncode:subprocess.run(['git','-C',str(root),'fetch','--no-tags','--no-write-fetch-head','origin',ref],check=True)
old,up,org=tree(OLD),tree(UP),tree(ORG)
need(set(old)<=set(up),'upstream deletion')
need({p for p in old if old[p]!=up[p]}<=GENERATED,'unexpected existing nongenerated source change')
added=set(up)-set(old);need(len(added)==43 and sum(p.endswith('.lean') for p in added)==3,'unexpected source delta')
need(git('rev-list','--count',OLD+'..'+UP).decode().strip()=='14','source commit count differs')
need(git('rev-parse',ORG+'^{tree}').decode().strip()=='9e52ef6e913ac39600890ee7059b619460076139','published organization tree differs')
git('config','user.name','P196 organization audit');git('config','user.email','noreply@github.com')
result=subprocess.run(['git','-C',str(root),'merge','--no-commit','--no-ff','--no-edit',ORG])
conflicts={p for p in git('diff','--name-only','--diff-filter=U','-z').decode().split('\0') if p}
need(result.returncode in (0,1) and conflicts<=GENERATED,'nongenerated merge conflict')
if conflicts:git('checkout',ORG,'--',*sorted(conflicts))
need(not git('diff','--name-only','--diff-filter=U'),'unresolved conflict')
expected=dict(org);expected.update({p:up[p] for p in added})
paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
need(paths==set(expected),'merged universe differs')
for p in sorted(paths-GENERATED):
 raw=(root/p).read_bytes();need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==expected[p][1],'source changed in merge: '+p)
record={'status':'prepared','parents':[UP,ORG],'preceding_source_commit':OLD,'added_paths':len(added),'added_lean_modules':3,'concurrent_commits':14,'generated_conflicts_resolved':sorted(conflicts),'no_compilation':True}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
