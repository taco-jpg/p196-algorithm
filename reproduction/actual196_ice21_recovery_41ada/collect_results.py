"""Export only verified recovered bytes to this isolated recovery branch."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,sys
if not __debug__:raise RuntimeError("Assertions are required")
ROOT=Path('/workspace/scratch/41adaf5a294f')
def sha(raw):return hashlib.sha256(raw).hexdigest()
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--repository',required=True,type=Path);args=parser.parse_args()
 area=ROOT/'native_continuation_actions21';out=area/'recovered_cursor'
 report=json.loads((out/'recovery_review.json').read_text())
 assert report['status']=='PASS' and report['run']==51563774211
 assert report['inherited_refinements']==4935 and report['newly_completed_refinements']==1870
 assert report['total_completed_refinements']==6805 and report['native_state_reused'] is False
 assert report['lean_theorem'] is False and report['mathematical_status']=='P196_UNRESOLVED'
 assert report['history']['unchanged_audit_history'] is True
 assert report['history']['committed_queries_checked']==1870
 assert report['arithmetic']['solver_calls']==report['arithmetic']['new_trajectory_probes']==0
 for key in ('samples','cache','requested_word_lookup'):
  row=report[key];raw=(ROOT/row['path']).read_bytes()
  assert len(raw)==row['bytes'] and sha(raw)==row['sha256']
 destination=args.repository/'reports/research/Actual196ICE21RecoveredCursor';destination.mkdir(parents=True,exist_ok=True)
 sources=sorted(out.glob('*.json'))+[area/'payload_inventory.json',area/'native_artifact_readback.json']
 assert len({p.name for p in sources})==len(sources)
 manifest=[]
 for source in sources:
  raw=source.read_bytes();target=destination/source.name
  assert not target.exists() or target.read_bytes()==raw
  if not target.exists():target.write_bytes(raw)
  assert target.read_bytes()==raw
  manifest.append(dict(path=str(target.relative_to(args.repository)),bytes=len(raw),sha256=sha(raw)))
 receipt=dict(schema='p196-hosted-recovered-cursor-publication-v1',status='PASS',
  source_commit=os.environ['GITHUB_SHA'],recovery_workflow_run=os.environ['GITHUB_RUN_ID'],
  original_run=51563774211,original_artifact=17759974122,
  original_artifact_sha256='dbbf9bf66156a1879e8b229405ba66faf3f25062cbb70af3a4bb1332fd78a708',
  files=manifest,total_completed_refinements=6805,solver_started=False,new_trajectory_probes=0,
  native_search_state_reused=False,lean_theorem=False,mathematical_status='P196_UNRESOLVED',
  publication_target='isolated recovery branch only')
 (destination/'publication_manifest.json').write_text(json.dumps(receipt,indent=2)+'\n')
 (destination/'README.md').write_text(
  '# Ended actual196 21-state construction: recovered logical cursor\n\n'
  'This read-only recovery preserves 4935 inherited plus 1870 completed new refinements, totaling 6805. '
  'The frozen history auditor checks all 1870 committed queries on a view excluding the final complete '
  'journal and the uncommitted query. The final journal is separately bound to its candidate, validation '
  'record, saved physical counterexample, and exact logical delta before applying the frozen codec.\n\n'
  'Every supplied negative chain and physical edge is checked from saved arithmetic. Completed bounded '
  'probe records are retained; UNKNOWN adds no constraint. No solver, new trajectory probe, or native '
  'search-state restoration occurs. P196 remains unresolved. The JSON receipt and publication manifest '
  'bind the exact sources, artifact, recovered dataset, cache, and requested saved-word lookups.\n')
 print(json.dumps(receipt,indent=2),flush=True)
if __name__=='__main__':main()
