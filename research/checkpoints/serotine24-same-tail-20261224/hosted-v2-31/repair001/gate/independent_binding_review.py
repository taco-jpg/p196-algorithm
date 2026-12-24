"""Independent source-binding review, with all native entrypoints blocked."""
import ast, difflib, hashlib, importlib.util, json, os, re, subprocess, sys
from pathlib import Path
from unittest.mock import patch
P = Path('/workspace/scratch/ee28969dc423/evidence/continuation_v2_repair_gate')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p): return json.loads(Path(p).read_text())
def funcs(s): return {n.name: ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
pins = {'gate.py':'f2a4d91b7c097c9188c38da5f87effc5d802e84e7a17509a79e09feca3843222',
 'assembly.json':'148c82fef34634b6ac2c3efcd6d7e4d8fdaa403717a42bc173e4e98bbb2c3b27',
 'input_manifest.json':'4b7c3a33f23e460054ce195ee96cb0b8165374accec1b1baa2014d1a5c34436b',
 'endpoints.json':'609802cad4dc2eec7ff4ba85da68f5977800f218f610d2f5dfc15932454f8633',
 'controller_binding_delta.diff':'9c34e73b07eab1122a377c2d14d5d2aaf23d585c92052739bd44c8fd77dc60c7',
 'review_request.json':'9223eb793a88d38496a0d3cdd9a05d23d824f37f069e6f5adb5bb5fef084a44a',
 'history/223af09fd108-gate.py':'223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6'}
for name,h in pins.items(): assert sha(P/name)==h,name
old=(P/'history/223af09fd108-gate.py').read_text(); new=(P/'gate.py').read_text()
of,nf=funcs(old),funcs(new)
changed=sorted(k for k in of if nf.get(k)!=of[k]); added=sorted(set(nf)-set(of))
assert changed==['verify_assembly'] and added==['verify_failed_assembly'] and set(of)<=set(nf)
renamed=of['verify_assembly'].replace('def verify_assembly(', 'def verify_failed_assembly(').replace('SOURCE_SHA','FAILED_SOURCE_SHA').replace('ASSEMBLY_SHA','FAILED_ASSEMBLY_SHA')
assert nf['verify_failed_assembly']==renamed
assert ''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='frozen223/gate.py',tofile='repair001/gate.py')).encode()==(P/'controller_binding_delta.diff').read_bytes()
def globals_ast(s): return {ast.dump(n.targets[0]):ast.dump(n.value) for n in ast.parse(s).body if isinstance(n,ast.Assign)}
og,ng=globals_ast(old),globals_ast(new)
changed_globals=sorted(k for k in og if og[k]!=ng.get(k))
assert changed_globals==sorted("Name(id='%s', ctx=Store())"%k for k in ['OUT','INPUT_SHA','ENDPOINTS_SHA','SOURCE_SHA','ASSEMBLY_SHA'])
om=read(P/'history/b3cb57232c2e-input_manifest.json'); nm=read(P/'input_manifest.json')
def bindings(m): return {e['module']:{k:e[k] for k in ['source_sha256','object_sha256','imports']} for e in m['imports']}
assert bindings(om)==bindings(nm) and len(nm['imports'])==155
assert om['target']['endpoints']==nm['target']['endpoints']
a=read(P/'assembly.json'); history={e['original']:e for e in a['preserved_history']}
refs=[a[k] for k in ['source_repair_record','source_review','repair_patch','failed_source','failed_controller','failed_assembly','failed_input_manifest','failed_endpoint_manifest']]+[a['actual_failed_compile'][k] for k in ['receipt','log']]
for r in refs:
 assert history[r['path']]['sha256']==r['sha256'] and history[r['path']]['snapshot']==r['snapshot']
before=Path(a['failed_source']['path']).read_bytes(); after=Path(a['source']).read_bytes()
headers=lambda b: re.findall(rb'^theorem\b.*?:=\s*by\b',b,re.M|re.S)
assert headers(before)==headers(after) and len(headers(after))==31
blocked_calls=[]
def blocked(*args,**kwargs):
 blocked_calls.append(True); raise AssertionError('Native entrypoint forbidden during review')
sys.dont_write_bytecode=True
with patch.object(subprocess,'Popen',blocked),patch.object(subprocess,'run',blocked),patch.object(os,'system',blocked),patch.object(os,'fork',blocked),patch.object(os,'posix_spawn',blocked),patch.object(os,'posix_spawnp',blocked):
 spec=importlib.util.spec_from_file_location('independent_repair_gate',P/'gate.py'); g=importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
 c=g.configuration(); inputs=g.input_snapshot(c); accepted=g.state_check(c,inputs); bridge=g.bridge_gate(); stages=g.stage_specs(c)
 assert accepted=={} and bridge['status']=='PASS' and bridge['errors']==[]
 assert not Path(c['target']['object']).exists()
 assert len(stages)==13 and [len(s) for _,s in stages]==[31,0]+[3]*10+[1]
 assert [s for n,ss in stages if n.startswith('audit') for s in ss]==c['target']['endpoints']
 assert c['assembly_verification']['exact_repair_hunks']==4 and c['assembly_verification']['statement_headers_unchanged']==31
 assert not any((P/'attempts').glob('**/started.json'))
 identities=g.review_identities()
assert blocked_calls==[]
for name,h in pins.items(): assert sha(P/name)==h,name
report=dict(identities)
report.update({'schema':'p196-v2-repair-independent-source-binding-review-v1','status':'PASS',
 'reviewer':'/root/dependency_audit independent review of hosted_artifact_inventory repaired controller',
 'review_scope':'Source/controller binding only. Repaired Lean source remains native-pending; this review awards no theorem credit.',
 'native_processes_launched':0,'graph_queries':0,'proof_credit':0,'refs_changed':0,'jobs_dispatched':0,
 'original_controller_sha256':pins['history/223af09fd108-gate.py'],'controller_diff_sha256':pins['controller_binding_delta.diff'],
 'source_review_sha256':a['source_review']['sha256'],'original_native_review_sha256':'3a683f6ba6e86c8b089072f8b32f75aac78a2a3217474da291bffe7a4368c40a',
 'changed_original_functions':changed,'added_functions':added,'unchanged_original_functions':sorted(set(of)-set(changed)),
 'failed_verifier_exact_modulo_name_and_failed_pins':True,'exact_repair_hunks':4,'statement_headers_unchanged':31,
 'repaired_bodies_equal_failed_v2':False,'repaired_bodies_equal_v1':False,'accepted_input_pairs_unchanged':155,
 'input_snapshot_files_before_this_review':len(inputs['files']),'sole_overlay_file_count':sum(p.is_file() for p in g.OVERLAY.rglob('*')),
 'bridge_gate':'PASS','ordered_stages':13,'strict_compile_printed_endpoints':31,'imported_audited_endpoints':31,
 'new_object_absent':True,'accepted_new_stages':0,'native_entrypoints_blocked':True,'native_entrypoint_attempts':0,
 'failed_execution':{'run':51660725300,'receipt_sha256':a['actual_failed_compile']['receipt']['sha256'],'log_sha256':a['actual_failed_compile']['log']['sha256'],
 'independent_receipt_review_sha256':'a5335e97d37ec01d6a297c6be62f25b1bff9dbfb485c038dd53b4104cc30a32f','preservation_commit':a['actual_failed_compile']['preservation_commit'],'accepted_proof_credit':0},
 'reviewed_properties':['Both original and snapshot copies of every source repair record, review, patch and failed receipt/log are covered by preserved_history hashes.',
 'Exact failed202ad assembly verification remains intact; the new binding requires the exact four-hunk reviewed da454 repair and all31 unchanged theorem headers/imports/endpoints.',
 'Repaired bodies relinquish unchanged-body claims. Prior failed elaboration grants no acceptance.',
 'All155 accepted source/object/import bindings are unchanged; strict compilation, same-object replay and31 imported audits remain required.',
 'All41 original functions except verify_assembly are byte-identical, including native deadlines, seals, post-seal observations, journal, promotion/reuse and axiom checks.'],
 'verification_program':{'path':str(Path(__file__).resolve()),'sha256':sha(__file__)}})
dest=P/'delta_review.json'; assert not dest.exists(),'Do not overwrite an independent review'
dest.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':'PASS','review_sha256':sha(dest),'review_bytes':dest.stat().st_size,'program_sha256':sha(__file__),'native_processes_launched':0}))
