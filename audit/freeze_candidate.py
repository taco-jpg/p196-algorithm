#!/usr/bin/env python3
"""Freeze the exact bounded two-parent reconciliation without publishing any ref."""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve();out=pathlib.Path(sys.argv[2]).resolve();controller=pathlib.Path(sys.argv[3]).resolve()
base='8653bd568362d4fd2a7a24b14aee5a7453086685';organization='df7e98c7f81930c4814f11b0fd37558e205ccfd8';old='6cc00339b64099331f0b67f751a08ff6ade0cad3';source=base
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def tree(ref):
 result={}
 for item in git('ls-tree','-rz',ref).split(b'\0'):
  if item:
   meta,p=item.split(b'\t',1);mode,kind,h=meta.decode().split();assert kind=='blob';result[p.decode()]=(mode,h)
 return result
before=tree(old);upstream=tree(base);expected=tree(organization);expected.update({p:upstream[p] for p in set(upstream)-set(before)})
paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p}
new='docs/audit/current_head_extension_binding.json'
overlay=json.loads((controller/'audit/overlay.json').read_text())
assert paths==set(expected)|{new}|set(overlay['approved_new_paths'])|{e['path'] for e in overlay['entries']}
allowed={'AGENTS.md','README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/PRESERVATION.md','docs/audit/preservation_changes.json','docs/verification_evidence.json','docs/audit/post_review_intake.json','docs/MAINTENANCE.md','docs/audit/current_head_extension_sources.json','docs/audit/reference_audit.json','docs/audit/external_links.tsv','docs/audit/checkpoint_inventory.tsv','docs/audit/checkpoint_audit.json','docs/audit/frozen_source_map.tsv',new}|{e['path'] for e in overlay['entries']}|set(overlay['approved_new_paths'])
generated={'docs/catalog/files.csv','docs/catalog/sources.json','docs/catalog/projects.json','docs/catalog/archives.csv.gz','docs/catalog/duplicates.json','docs/catalog/summary.json','docs/catalog/audits.json','docs/catalog/endpoints.csv','docs/RESEARCH_INDEX.md','docs/DRAFT_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/FILE_INDEX.md','docs/ARCHIVE_CONTENTS.md','docs/COMPUTATION_INDEX.md'}
for p in sorted(paths-allowed-generated):
 raw=(root/p).read_bytes();h=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 assert h==expected[p][1],'Unreviewed source change: '+p
subprocess.run(['git','-C',str(root),'add','-A'],check=True)
subprocess.run(['git','-C',str(root),'diff','--cached','--check'],check=True)
tree_sha=git('write-tree').decode().strip()
frozen=git('commit-tree',tree_sha,'-p',base,'-p',organization,'-m','Freeze bounded final8653 source reconciliation').decode().strip()
subprocess.run(['git','-C',str(root),'merge','--quit'],check=True)
subprocess.run(['git','-C',str(root),'reset','--soft',frozen],check=True)
assert not git('status','--porcelain')
summary=json.loads((root/'docs/catalog/summary.json').read_text())
record={'status':'frozen-pending-final-gates','local_snapshot_commit':frozen,'expected_tree':tree_sha,'parents':[base,organization],'organization_review_scope_commit':source,'source_tree_fingerprint':summary['source_tree_fingerprint'],'files':len(paths)}
out.write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,sort_keys=True))
