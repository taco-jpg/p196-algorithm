"""Preserve v18 and the accepted profile integration plus the sole active query."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,zipfile
R=Path('/workspace/scratch/41adaf5a294f');P=R/'root_profile_quotient_encoder'
A=R/'inactive_profile_constructor';D=A/'derivative';N=R/'inactive_tail_concrete_witness'
OLD=P/'durable/v18/P196_IncomingProfile_Normalization_Progress.zip'
OLD_SHA='bc8c2a372ecb59c9082aabadf9ccabd822de4a363e43451876388231b1c72fea'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def ref(p,h=None):
 b=p.read_bytes();got=sha(b)
 if h:assert got==h,str(p)
 return {'path':str(p.relative_to(R)),'bytes':len(b),'sha256':got}
def main():
 assert sha(OLD.read_bytes())==OLD_SHA
 with zipfile.ZipFile(OLD) as z:
  assert len(z.namelist())==len(set(z.namelist()))
  payload={n:z.read(n) for n in z.namelist() if n!='MANIFEST.json'};pm=z.read('MANIFEST.json')
 previous=dict(payload);assert len(previous)==4158
 payload['history/v18_CURRENT_CHECKPOINT.json']=payload['CURRENT_CHECKPOINT.json'];payload['history/v18_MANIFEST.json']=pm
 cp=json.loads(payload['CURRENT_CHECKPOINT.json'])
 assert cp['p196_status']=='UNRESOLVED' and cp['complete_saved_refutation']=='UNPROVED'
 cp.update(schema='p196-actual196-root41ada-continuation-v19',previous_checkpoint_version=18,recorded_utc=datetime.now(timezone.utc).isoformat())
 binder=N/'native_binding/readback/attempt_0002/readback.json';br=read(binder)
 assert br['status']=='PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK' and br['source_file_count']==27 and br['copied_file_count']==29 and br['original_inputs_unchanged'] is True
 assert br['compile_calls']==br['checker_calls']==br['proof_replays']==br['solver_calls']==0
 cp['inactive_tail_profile_witness_source'].update(constructor_binder_status_at_snapshot='ACTUAL_REPAIRED_METADATA_BINDING_FULL_PASS',
  result_commit='f7c18650cbcd0c81bbdff99bc77f12dd7038bb69',accepted_publication=ref(N/'accepted_publication_readback.json'))
 cp['inactive_profile_native_binding']={'status':'FULL_ACTUAL_SOURCE_COPY_READBACK_ACCEPTED',
  'new_modules':1,'new_endpoints':9,'readback':ref(binder,'7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'),
  'pin':ref(N/'native_binding/inactive_profile_pin.json','63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'),
  'guard':ref(N/'native_binding/source/dfa196_search/inactive_profile_gate.py','73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'),
  'review':ref(N/'native_binding/repaired_independent_source_review.json','9568511ea317cb0033f609d68f6ecdc4ebb27e59135aa05243e2dfb2c5593195'),
  'accepted_commit':'d44d865203e5447ecc9a35589ad638c48696c316','remote_files':132,
  'publication':ref(N/'native_binding_publication/publication_readback.json'),
  'library_file_id':'libfile_56535b4bc4dc81919b8c1933fde93bae','library_version':0,'archive_bytes':2400018,
  'archive_sha256':'9fde75567b91598662833ff59d61d6644b392376e953c437d7f57705ef2bc2a5',
  'original_failure':ref(N/'native_binding/readback/attempt_0001/failure.json'),
  'history_materialization':ref(N/'native_binding/history_materialization_readback.json'),
  'preserved_initial_files':43,'metadata_attempts':2,'accepted_proof_replays':0,'new_compile_calls':0}
 controls=A/'control_execution/attempt_0001/result.json';cr=read(controls)
 assert cr['status']=='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS' and [x['states'] for x in cr['sizes']]==[20,21,23,36]
 assert cr['native_queries']==cr['solver_calls']==cr['Lean_calls']==cr['old_controls_repeated']==0 and cr['input_files_unchanged'] is True
 ct=cp['inactive_profile_guard_constructor'];ct.update(status='FIRST_DISTINCT36_PROFILE_QUERY_ACTIVE_NO_RESULT',
  actual_new_controls=ref(controls,'756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'),
  new_control_execution_status='FULL_PASS_ONCE_N20_21_23_36',new_control_commit='c714c8b84d6da9270c41621777a4322ad88947f3',
  new_control_library_file_id='libfile_715fb81b98c48191ae3730c2909beea0',new_control_library_version=0,
  new_source_deriver_execution_status='PASS_ONCE_SEVEN_SOURCE_FILES',source_derivation=ref(D/'packet/source_derivation.json','40efecd306d2c02096d52e40aba6addf56189304ebc2dd7df442f823057b36a9'),
  operations_derivation=ref(D/'packet/operations_derivation.json','2d1a3d4b55f7a4d551fc62595242a1a501708d6e29a17447486d38de117f9c26'),
  source_packet_commit='b12c4a18bba3c307630c7b2a2ef98891250dca3c',source_packet_files=366,source_packet_bytes=15817260,source_files=233,source_groups=40,
  separately_accumulated_proof_bindings=182,all_proof_bindings_including_incoming=222,
  source_manifest=ref(D/'packet/manifest.json','d9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'),
  source_publication=ref(D/'publication_readback.json'),source_review=ref(D/'review/full_packet_attempt_0001/source_review.json','c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2'),
  source_archive_library_file_id='libfile_f20481ed58e48191ada7fc57e731d548',source_archive_library_version=0,
  source_archive_bytes=4544552,source_archive_sha256='0c3e793ef4b309d1478e15da9bc829ef72052e7ede659d22a29564de77b752bd',
  source_archive_library_receipt=ref(D/'source_archive_library_receipt.json'),new_constructor_execution_status='SOLE_FIRST_RUN_51716457918_ACTIVE',
  actual_added_clauses=392288,actual_added_variables=0,expected_total_query_clauses=24990243,expected_total_query_variables=638502)
 prep=read(D/'preparation_result/preparation_pass.json');pi=read(D/'preparation_result/artifact_readback.json')
 assert prep['status']=='PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION' and pi['status']=='PASS_ORIGINAL_DIRECT36_PROFILE_PREPARATION_ARTIFACT_READBACK'
 assert prep['source_groups']==40 and len(prep['source_sha256'])==233 and prep['p196_native_queries']==prep['solver_calls']==0
 cp['inactive_profile_runtime_preparation']={'status':'FULL_FIRST_PREPARATION_AND_ORIGINAL_ARTIFACT_INTAKE_PASS',
  'run_id':51716096042,'job_id':159871401258,'attempt':1,'source_commit':'bd61fa6edaa1d6c8c44c029fa12a83e41adb716a',
  'accepted_result_commit':'c5abde95d2f938d23dd7e59ab4b9958c79bff218',
  'actual_preparation':ref(D/'preparation_result/preparation_pass.json','418527304e736c837f89c4e53a667ec109c06c4c342fe17a8c62d2e81700a2a8'),
  'sole_original_intake':ref(D/'preparation_result/artifact_readback.json','816b6348ee4eaa1512a0aa1c5e6c900e1fee65c2c6faf99fe4b86e9122c2caf6'),
  'publication':ref(D/'preparation_result_publication_readback.json'),
  'original_artifact_id':17820894271,'original_artifact_bytes':139889,
  'original_artifact_sha256':'2acd2c2840a0db3ba54c4dc02d8abd86282594f3b1a1d40e9565552d02afd54b',
  'original_artifact_library_file_id':'libfile_ca3d598ae00881919641cbf8f6b8770f','original_artifact_library_version':0,
  'original_artifact_library_receipt':ref(D/'preparation_original/library_receipt.json'),
  'members':6,'intake_executions':1,'old_proof_replays':0,'native_queries':0,'repetition_forbidden':True}
 cp['inactive_profile_constructor_run']={'status':'ACTIVE_FIRST_NATIVE_QUERY_NO_RESULT',
  'run_id':51716457918,'job_id':159872587076,'attempt':1,'source_commit':'743d8932ba21192f39e7b144edfb29d93678dea9',
  'parent_commit':'c5abde95d2f938d23dd7e59ab4b9958c79bff218','tree':'7f8c41f1b1bef48d1e3b854297a6ce709030440b',
  'branch':'research/41ada-actual196-direct36-profile','result':None,'candidate':None,
  'dispatch':ref(D/'dispatch_preparation/dispatch.json','97ee5b04593332285dca18a30ad763811f968e839fc616dec4f06582f78fe63c'),
  'preactivation':ref(D/'dispatch_preparation/preactivation_readback.json'),'activation':ref(D/'dispatch_preparation/activation_receipt.json'),
  'last_observed_job':ref(D/'dispatch_preparation/active_job_snapshot.json'),
  'query_repetition_forbidden':True,'runtime_limits':{'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512},
  'terminal_intake_status':'PENDING_COMPLETION_AND_REVIEWED_NEW_READER',
  'terminal_reader_source_owner':'frontier_audit','sole_original_terminal_intake_owner':'root',
  'full_numeric_CNF_completeness_claimed':False,'P196_decision_claimed':False}
 cp['saved20283_20288_continuation']={'status':'NEW_SOURCE_AND_API_REVIEW_PASS_FIRST_VERIFICATION_PENDING',
  'source_commit':'dcbbc714d5b178b3f63b28e070657e3869e37637','new_modules':2,'endpoints':31,'actions':[20283,20288],'learned_indices':[820,825],
  'source_review_blob':'0f63a2fc9adb876f96c7612fdfeff8a38384992d','source_review_sha256':'2cc7254b5c578133ecb267f5f028b0615c212e907c2bb387e124a2389ff5e272',
  'source_review_library_file_id':'libfile_9486dd2f76c481918e50078abe2b0f0b','source_review_library_version':0,
  'owner':'defect_research','accepted_at_snapshot':False,'full_saved22':'UNPROVED'}
 cp['continuation_requirements']=[
  'P196 UNRESOLVED; accepted original-DFA lower bound21; full saved Native22 refutation UNPROVED.',
  'Sole distinct36_profile run51716457918/job159872587076/source743d8932 is ACTIVE at snapshot, attempt1. Fetch current metadata; NEVER REDISPATCH.',
  'Root owns sole original terminal artifact intake after completion; Frontier prepares exact new reader against dispatch97ee5b04. Source-level normalization does not assert concrete numeric CNF completeness.',
  'New ProfileWitness1/9 FULL accepted f7c18650. Repaired binding d44d8652/readback7179d9bd FULL27/29; old failed locator attempt preserved. Never repeat accepted proof or readback.',
  'New guards controls FULL once at20/21/23/36,756d1424. New source packetb12c4a18 has233 sources/40 groups. Original preparation51716096042 and sole6-member intake are acceptedc5abde95. Do not repeat.',
  'Previous36tail51707123790 completed UNKNOWN; sole229-member intake/result3dd4a841 complete. All old35/36/36tail/37/38 queries, artifact scans, controls and accepted proofs stay completed.',
  'Saved20282 FULL2/6. Defect owns distinct20283–20288 source; source review passed, first verification not accepted at snapshot. Check live own issue481 comments before continuation.',
  'Preserve every failure and prior archive byte. Organizer owns main. Keep only the owned task block current; preserve all other owners and schedule/settings.']
 cp['durable_progress']={'library_file_id':'libfile_5bef816b104081918c675e70147926c8','version':18,'bytes':46765905,'sha256':OLD_SHA,'scope':'Previous completed archive; v19 has its own outer receipt.'}
 changed={}
 def add(path):
  if not path.is_file() or path.is_symlink() or '__pycache__' in path.parts or '.private.' in path.name or path.name.endswith('.tool.json'):return
  if path.suffix=='.zip' or path.name.endswith('.tmp') or path.stat().st_size>16*1024**2:return
  b=path.read_bytes();name=str(path.relative_to(R))
  if name in payload:
   if payload[name]==b:return
   dest='history/v18_payloads/'+name;assert dest not in payload;payload[dest]=payload[name];changed[name]=dest
  payload[name]=b
 for folder in [A,N,R/'post_v13_defect_delta/saved20283_20288_binding',R/'post_v13_environment_delta/saved20283_20288_source_review',R/'post_v13_environment_delta/profile_collector_control_review',P/'durable/v18']:
  assert folder.is_dir(),str(folder)
  for path in sorted(folder.rglob('*')):add(path)
 add(Path(__file__));payload['CURRENT_CHECKPOINT.json']=enc(cp)
 for name,b in previous.items():assert payload['history/v18_CURRENT_CHECKPOINT.json' if name=='CURRENT_CHECKPOINT.json' else changed.get(name,name)]==b,name
 manifest={'schema':'p196-preserved-incoming-profile-progress-v19','previous_version':18,'previous_archive_sha256':OLD_SHA,
  'preserved_previous_payloads':len(previous),'updated_paths_preserved':changed,'files':[{'path':n,'bytes':len(b),'sha256':sha(b)} for n,b in sorted(payload.items())]}
 outdir=Path('/tmp/p196_root_progress_v19_41ada');outdir.mkdir(exist_ok=False);out=outdir/'P196_IncomingProfile_Normalization_Progress.zip'
 with zipfile.ZipFile(out,'x',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(payload.items()):z.writestr(n,b)
  z.writestr('MANIFEST.json',enc(manifest))
 with zipfile.ZipFile(out) as z:
  assert len(z.namelist())==len(set(z.namelist()))==len(payload)+1 and z.testzip() is None
  for n,b in payload.items():assert z.read(n)==b,n
 local=P/'durable/v19';local.mkdir(parents=True,exist_ok=False);link=local/out.name;link.symlink_to(out)
 (P/'current_checkpoint_v19.json').write_bytes(payload['CURRENT_CHECKPOINT.json'])
 report={'path':str(out),'workspace_path':str(link),'bytes':out.stat().st_size,'sha256':sha(out.read_bytes()),'payloads':len(payload),
  'previous_version':18,'previous_archive_sha256':OLD_SHA,'preserved_previous_payloads':len(previous),'all_previous_bytes_preserved':True,
  'all_payload_bytes_read_back':True,'crc_pass':True,'native_run_id':51716457918,'native_result_at_snapshot':None,'p196_status':'UNRESOLVED'}
 (local/'archive_readback.json').write_bytes(enc(report));print(json.dumps(report))
if __name__=='__main__':main()
