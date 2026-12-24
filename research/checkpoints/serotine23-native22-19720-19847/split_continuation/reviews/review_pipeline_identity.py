#!/usr/bin/env python3
"""Static byte/AST inspection only. Does not import production controls."""
from pathlib import Path
import ast,hashlib,json,os,tempfile,sys
B=Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847');C=B/'split_continuation/hosted_preparation';R=B/'split_continuation/reviews'
P={'run_pipeline.py':'568f975c5179f95ed600f3eb32d0557b7e988303d24e2f44a56bb726334af6fe','common.py':'a9b07e2e542edaa89ec3b60a2212c04561f8dbf7a7ad4ee1660b08b528144f47','hosted_identity.py':'c32b7f8f85a9a4bdbc08f369f1ea606fca954fcef77cc8fe37bcf36435d9ca68','workflow.yml.disabled':'fecc802f0db3ab08bda2692f6f7f4acf1afa8e29e6097345f7e465c4c0ec8593'}
def info(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def calls(n,name):return any(isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id==name for x in ast.walk(n))
def main():
 assert len(sys.argv)==2
 mp=C/'controls_manifest.json';assert info(mp)['sha256']==sys.argv[1];m=json.loads(mp.read_bytes());assert m['file_count']==len(m['files'])==23
 pins={}
 for rel,pin in m['files'].items():
  pins[rel]=info(C/rel);assert pins[rel]['sha256']==pin['sha256'] and pins[rel]['bytes']==pin['bytes'],rel
 assert sum(p['bytes'] for p in pins.values())==m['total_bytes']
 for rel,h in P.items():assert pins[rel]['sha256']==h
 t={rel:(C/rel).read_text() for rel in P}
 trees={rel:ast.parse(t[rel]) for rel in P if rel.endswith('.py')}
 w=t['workflow.yml.disabled'];assert 'runner.' not in w.split('    env:\n',1)[1].split('    steps:\n',1)[0]
 s=w.split("          python3 - <<'PY'\n",1)[1].split('\n          PY',1)[0];ast.parse('\n'.join(l[10:] for l in s.splitlines()))
 for x in ['if: ${{ always() }}','include-hidden-files: true','cancel-in-progress: false','persist-credentials: false','timeout-minutes: 190','timeout-minutes: 130','timeout-minutes: 40','timeout-minutes: 15']:assert x in w,x
 assert w.count('GH_TOKEN:')==1 and 'GITHUB_TOKEN:' not in w
 i=t['hosted_identity.py']
 for x in ["module in rows and module!=LOCAL","not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN')","activation['enabled'] is True and activation['sole_route'] is True","run['status']=='in_progress'","job['status']=='in_progress'","job['runner_name']==os.environ['RUNNER_NAME']","context['actual_workflow_sha256']==sha(CONTROL/'workflow.yml.disabled')","context['control_manifest_sha256']==sha(CONTROL/'controls_manifest.json')","context['restoration_status']=='ALL_INPUTS_HASH_VERIFIED'"]:assert x in i,x
 p=t['run_pipeline.py'];f={n.name:n for n in trees['run_pipeline.py'].body if isinstance(n,ast.FunctionDef)}
 loops=[n for n in ast.walk(f['main']) if isinstance(n,ast.For) and isinstance(n.iter,ast.Name) and n.iter.id=='rows'];assert len(loops)==1
 tr=[n for n in loops[0].body if isinstance(n,ast.Try)];assert len(tr)==1 and any(calls(n,'child') for n in tr[0].body) and any(calls(n,'capture') for n in tr[0].finalbody)
 assert isinstance(loops[0].body[-1],ast.Assert) and 'LEAN_KERNEL_CHECKED' in ast.get_source_segment(p,loops[0].body[-1])
 for x in ['OVERALL_SECONDS = 7350','CHILD_SECONDS = 3900','start_new_session=True','os.killpg(process.pid, signal.SIGTERM)','os.killpg(process.pid, signal.SIGKILL)','os.rename(temporary, destination)',"assert sha(manifest_path) == retained[short]","'retained_packet_overwritten': False","'REJECTED_ACCEPTANCE_RECEIPT'","'ACCEPTED.json' if accepted else 'rejected_acceptance.json'","'REUSE_ONLY_NO_NATIVE_TARGET'","assert sha(source) == before['sha256']"]:assert x in p,x
 plan=json.loads((C/'plan.json').read_bytes());a=json.loads((C/'activation.json').read_bytes());assert a['enabled'] is False and a['coordination_reference']==''
 assert plan['limits']['maximum_stage_total_seconds']==18000 and plan['limits']['overall_controller_wall_seconds']==7350
 report={'schema':'p196-root23-independent-split-pipeline-review-v1','status':'PASS_STATIC_WORKFLOW_IDENTITY_AND_RETENTION_PIPELINE','controls_manifest':info(mp),'manifest_file_count':23,'manifest_total_bytes':m['total_bytes'],'reviewed_inputs':{n:pins[n] for n in P},'review_helper':info(Path(__file__)),
 'mechanical_checks':['All frozen file hashes/sizes','Python AST without production import','Embedded workflow setup AST','No runner context in job environment','One token-bearing restore step','Capture in target finally before next target','Next target requires complete acceptance'],
 'manual_findings':{'identity':'Actual Actions repository/run/attempt/head/ref/workflow bytes/job/runner/controls commit and restored input hashes are bound; native environment refuses token variables. No fabricated local lease.','scope':'Exactly five ordered new modules; accepted113 and failed monolith excluded from dispatch.','retention':'Acceptance validated before snapshot. Source/object/dependency/three receipt-log pairs hash checked, atomically promoted, then immutable. Later observations do not overwrite accepted bytes.','failure':'Raw failed/interrupted files retained without acceptance. Invalid receipts marked rejected. Child group terminated at controller deadline; controller log/receipt saved.','workflow':'Pinned checkout/upload actions, finite branch/path, restored isolated directories, 40-minute restore, 130-minute gate, 15-minute always-upload, hidden files and90day retention remain.'},
 'resource_limits':{'stage_seconds':1200,'child_seconds':3900,'shared_child_wait_deadline_seconds':7350,'worst_case_all_stage_seconds':18000,'gate_seconds':7800,'qualification':'7350 bounds child waits; cleanup/capture follows. Five worst-case targets may exceed the budget, preserving only an accepted prefix. Static review does not guarantee resource sufficiency.'},
 'limitations':['Proof-stage driver has a separate review.','All five new sources remain uncompiled; only actual strict compile/official replay/all-endpoint audit may establish acceptance.'],'execution':{'producer_imports':0,'producer_calls':0,'native_processes':0,'network_calls':0,'activation_mutations':0,'new_Lean_acceptances':0}}
 raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();R.mkdir(parents=True,exist_ok=True);fd,tmp=tempfile.mkstemp(dir=R,prefix='pipeline_identity_review.')
 with os.fdopen(fd,'wb') as out:out.write(raw);out.flush();os.fsync(out.fileno())
 dst=R/'pipeline_identity_review.json';os.replace(tmp,dst);print(json.dumps(info(dst)))
if __name__=='__main__':main()
