#!/usr/bin/env python3
"""Freeze exactly the enumerated integration; do not move any remote ref."""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve();out=pathlib.Path(sys.argv[2]).resolve()
upstream='3ba5c2c903d9b7de563205a02b98fd0303fc27ab';org='e3a98aeb77c8d10287966b006b1b9e89cd71cd9d';old='0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def tree(ref):
 result={}
 for item in git('ls-tree','-rz',ref).split(b'\0'):
  if item:
   meta,p=item.split(b'\t',1);mode,kind,h=meta.decode().split();assert kind=='blob';result[p.decode()]=(mode,h)
 return result
a,b,c=tree(old),tree(upstream),tree(org);expected=dict(c);expected.update({p:b[p] for p in set(b)-set(a)})
paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
new='docs/audit/pending_intake_binding.json';assert paths==set(expected)|{new}
allowed=set(["README.md","docs/CURRENT_STATE.md","docs/RESEARCH_GUIDE.md","docs/VERIFICATION.md","docs/PRESERVATION.md","docs/audit/preservation_changes.json","docs/verification_evidence.json","tools/audit_checkpoints.py","tools/test_audit_checkpoints.py",".github/workflows/research-41ada-actual196-minimum-twenty-one.yml",".github/workflows/research-4363-outer-third51.yml","research/checkpoints/f86-root-pair-two-20261224/control.py","reports/research/Actual196TwentyOneStateLowerBound/README.md","reports/research/Actual196TwentyOneStateLowerBound/RECOVERY_STATUS.md","reports/W20ScalarT240OuterThird51.md","research/checkpoints/4363-outer-third51/CHECKPOINT.md","docs/catalog/coverage_annotations.json","docs/audit/reference_audit.json","docs/audit/external_links.tsv","docs/audit/checkpoint_inventory.tsv","docs/audit/checkpoint_audit.json","docs/audit/frozen_source_map.tsv","docs/audit/pending_intake_binding.json"])
generated={'docs/catalog/files.csv','docs/catalog/sources.json','docs/catalog/projects.json','docs/catalog/archives.csv.gz','docs/catalog/duplicates.json','docs/catalog/summary.json','docs/catalog/audits.json','docs/catalog/endpoints.csv','docs/RESEARCH_INDEX.md','docs/DRAFT_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/FILE_INDEX.md','docs/ARCHIVE_CONTENTS.md','docs/COMPUTATION_INDEX.md'}
for p in sorted(paths-allowed-generated):
 raw=(root/p).read_bytes();h=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 assert h==expected[p][1],'Unreviewed source change: '+p
subprocess.run(['git','-C',str(root),'add','-A'],check=True)
subprocess.run(['git','-C',str(root),'diff','--cached','--check'],check=True)
tree_sha=git('write-tree').decode().strip()
frozen=git('commit-tree',tree_sha,'-p',upstream,'-p',org,'-m','Freeze organization review at 3ba5 with explicit pending proof intake').decode().strip()
subprocess.run(['git','-C',str(root),'merge','--quit'],check=True)
subprocess.run(['git','-C',str(root),'reset','--soft',frozen],check=True)
assert not git('status','--porcelain')
summary=json.loads((root/'docs/catalog/summary.json').read_text())
record={'status':'frozen-pending-final-gates','local_snapshot_commit':frozen,'expected_tree':tree_sha,'parents':[upstream,org],'source_tree_fingerprint':summary['source_tree_fingerprint'],'files':len(paths)}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
