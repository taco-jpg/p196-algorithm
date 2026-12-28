from pathlib import Path
from decimal import Decimal
import json,hashlib,os,re,shutil,errno

ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-first-native-0001')
SOURCE=Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-0001')
CLAIMS=Path('/workspace/scratch/root468-current-claims163-final.json')
MODULE='SeventeenOneU26OneReturn40FiveRows49'
PARENT='SeventeenOneU26OneReturn40SixHigh100Exclusion'
COMMIT='d00b80709804ddf1d7ca45959fca5299459dce95'
READBACK='dbaa37860765e5fecc6c3267c94464fa3086bff5'
SOURCE_ROOT='research/checkpoints/f86-seventeen-one-u26-one-return40-five-rows49-source-20261225'
PRIOR='612.2148865589926'
CHECKS=[]

def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def load(p):return json.loads(Path(p).read_text())
def write(n,v):
 p=ROOT/n;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def copy(src,n):
 dst=ROOT/n;dst.parent.mkdir(parents=True,exist_ok=True);b=Path(src).read_bytes()
 if dst.exists():assert dst.read_bytes()==b,n
 else:dst.write_bytes(b)
 return dict(path=n,binding=fp(b),original_path=str(src))
def ck(n,v,detail=None):
 CHECKS.append(dict(name=n,passed=bool(v),detail=detail))
 if not v:raise AssertionError(n)

def main():
 ROOT.mkdir(parents=True,exist_ok=True)
 b=load(BASE/'INPUT_BINDINGS.json');run=load(BASE/'LEAN_VERIFICATION.json');success=load(BASE/'CHECKED_PUBLICATION_COMPLETE.json')
 ck('checked_actual50_identity',success['candidate']['commit']=='2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409' and success['readback']['commit']=='12558372e92e8687afef170cf04fffc99bee706b')
 ck('closed_parent_three_stages',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and run['native_processes_started']==3 and len(run['stages'])==3 and all(s['returncode']==0 and s['timed_out'] is False for s in run['stages']))
 ck('cumulative_cost_preserved',run['all_column50_seconds']==PRIOR and Decimal(run['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(PRIOR))
 ck('parent93_exact_inputs',len(b['objects'])==93 and len({x['module'] for x in b['objects']})==93 and run['input_precheck']=={'input_objects':93,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
 ck('parent_original_input_map_pin',pin(BASE/'INPUT_BINDINGS.json')==run['input_bindings'])
 for s in run['stages']:
  ck('saved_parent_stage:'+s['stage'],s['input_postcheck']==run['input_precheck'] and s['object']==success['object'] and pin(BASE/s['log'])==s['log_binding'] and pin(BASE/s['resource_file'])==s['resource_binding'])
  copy(BASE/s['log'],'supplier/parent_stages/'+s['log']);copy(BASE/s['resource_file'],'supplier/parent_stages/'+s['resource_file'])
 expected={
 'source':{'bytes':26843,'sha256':'571626f95d477486e37cfe9b250efcea1f31cb712843022a7c28535662e6bce9','git_blob_sha1':'b272f1800592df0794e7da6482b7532299b0e6ca','mode':'100644'},
 'audit':{'bytes':21228,'sha256':'01bdde30792ad86a064fdd8ee1e9c52b9b5766c596b0bb1ebfedfc0adc4e53dd','git_blob_sha1':'051eb3b6af6df930b5f282fddc25972279185f41','mode':'100644'}}
 source_done=load(SOURCE/'PUBLICATION_COMPLETE.json');ck('current_source_publication',source_done['candidate']['commit']==COMMIT and source_done['readback']['commit']==READBACK and source_done['source_only'] is True)
 sources={}
 for role,suffix in [('source','.lean'),('audit','Audit.lean')]:
  src=SOURCE/'packet'/(MODULE+suffix);ck('current_whole_'+role,pin(src)==expected[role])
  dst=ROOT/'source'/src.name;dst.parent.mkdir(parents=True,exist_ok=True)
  if dst.exists():ck('existing_owned_'+role,pin(dst)==expected[role])
  else:shutil.copyfile(src,dst);dst.chmod(0o444)
  sources[role]=dict(path=str(dst),relative_path=dst.name,binding=pin(dst),permissions=dst.stat().st_mode&0o777)
 for row in load(SOURCE/'PACKET_MANIFEST.json'):
  src=SOURCE/'packet'/row['path'];expected_row={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
  ck('source_packet_alias:'+row['path'],pin(src)==expected_row)
  copy(src,'source_candidate/'+row['path'])
 copy(SOURCE/'PUBLICATION_COMPLETE.json','source_candidate/PUBLICATION_COMPLETE.json')
 copy(SOURCE/'readback/SOURCE_READBACK.json','source_candidate/SOURCE_READBACK.json')
 objects=[];restoration=[]
 incoming=[dict(x) for x in b['objects']]
 parent_object=BASE/'objects'/(PARENT+'.olean')
 incoming.append(dict(module=PARENT,path=str(parent_object),binding=success['object'],permissions=parent_object.stat().st_mode&0o777,
  original_path=str(parent_object),restoration='checked_parent_result',receipt_origins=[dict(module=PARENT,path=str(parent_object),binding=success['object'],origin='checked_actual50_result',receipt='supplier/PARENT_LEAN_VERIFICATION.json')]))
 for x in incoming:
  src=Path(x['path']);expected_pin=x['binding'];before=pin(src);dst=ROOT/'objects'/(x['module'].replace('.','/')+'.olean');dst.parent.mkdir(parents=True,exist_ok=True)
  if dst.exists():method='retained_exact_owned_restoration'
  else:
   try:os.link(src,dst);method='hardlink_exact_parent_overlay'
   except OSError as e:
    if e.errno!=errno.EXDEV:raise
    shutil.copy2(src,dst);method='EXDEV_exact_copy'
  same_inode=src.stat().st_dev==dst.stat().st_dev and src.stat().st_ino==dst.stat().st_ino
  after=before if same_inode else pin(dst)
  ck('exact_current_object:'+x['module'],before==expected_pin and after==expected_pin and dst.stat().st_mode&0o777==x['permissions'],dict(method=method,same_inode=same_inode,path=str(dst),binding=after))
  y=dict(x);y['path']=str(dst);y['parent_overlay_path']=str(src);y['restoration']=method
  objects.append(y);restoration.append(dict(module=x['module'],source=str(src),destination=str(dst),binding=expected_pin,method=method,same_inode=same_inode))
 ck('94_unique_objects_97_receipt_rows',len(objects)==94 and len({x['module'] for x in objects})==94 and sum(len(x['receipt_origins']) for x in objects)==97)
 ck('all_old93_receipt_rows_unchanged',all(objects[i]['receipt_origins']==x['receipt_origins'] and objects[i]['binding']==x['binding'] for i,x in enumerate(b['objects'])))
 ck('target_object_absent',not (ROOT/'objects'/(MODULE+'.olean')).exists())
 imports=re.findall(r'(?m)^import (.+)$',(ROOT/'source'/(MODULE+'.lean')).read_text());ck('single_checked_parent_import',imports==[PARENT])
 search=dict(b['search_path']);search['LEAN_PATH']=str(ROOT/'objects')+':'+str(Path(b['runtime_root'])/'lean4/lib/lean')
 inputs=dict(schema=1,status='PREPARED_DISABLED_PENDING_ROOT_REVIEW',source_commit=COMMIT,source_readback=READBACK,source_root=SOURCE_ROOT,module=MODULE,
  runtime_root=b['runtime_root'],sources=sources,objects=objects,runtime_and_standard=b['runtime_and_standard'],
  runtime_map_reused_from=dict(candidate=success['candidate'],readback=success['readback'],input_bindings=pin(BASE/'INPUT_BINDINGS.json'),successful_three_stage_postchecks=True,standard_objects=1471,runtime_components=5),
  explicit_imports=imports,explicit_project_imports=imports,transitive_foundation='P196.Foundations.LychrelDigitSums',search_path=search,other_environment=b['other_environment'],new_native_processes=0,accepted_supplier_reruns=0,global_pool_change=False,P196='UNDECIDED')
 write('INPUT_BINDINGS.json',inputs)
 ck('exact_current_source_locator',inputs['source_root']==SOURCE_ROOT and inputs['source_commit']==COMMIT)
 ck('exact_runtime_map_reuse',inputs['runtime_and_standard']==b['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
 old=(BASE/'verify_three_stages.py').read_text();new=old;groups=[]
 changes=[
  ('object_count',"assert len(inputs['objects'])==93 and","assert len(inputs['objects'])==94 and"),
  ('reported_object_count',"return {'input_objects':93,","return {'input_objects':94,"),
  ('source_commit',"==inputs['source_commit']=='f7e7b89cd4d241b793fcb13c85e73062b88ac351'","==inputs['source_commit']=='"+COMMIT+"'"),
  ('module',"module=inputs['module'];assert module=='"+PARENT+"'","module=inputs['module'];assert module=='"+MODULE+"'"),
  ('single_parent_import',"assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40SevenRows49','SixHigh100SamePredecessorExclusion']","assert inputs['explicit_imports']==['"+PARENT+"']"),
  ('cost_history',"assert prior==Decimal('584.7804392909926')","assert prior==Decimal('"+PRIOR+"')"),
  ('two_exact_public_queries',"names=['same_u26_one_return40_six_high100_excluded']","names=['same_one_ten_predecessor_high111_impossible','same_u26_one_return40_five_rows49']"),
  ('source_namespace',"source_names=['P196.Research."+PARENT+".'+x for x in names]","source_names=['P196.Research."+MODULE+".'+x for x in names]")]
 for name,before,after in changes:
  ck('unique_runner_edit:'+name,new.count(before)==1)
  new=new.replace(before,after);groups.append(dict(name=name,before=before,after=after,occurrences=1))
 inv=new
 for x in reversed(groups):
  ck('unique_runner_inverse:'+x['name'],inv.count(x['after'])==1)
  inv=inv.replace(x['after'],x['before'])
 ck('complete_runner_inverse',inv==old)
 write('verify_three_stages.py',new)
 copy(BASE/'verify_three_stages.py','reference/CHECKED_ACTUAL50_RUNNER.py')
 write('RUNNER_DELTA.json',dict(schema=1,baseline_checked=success['candidate'],baseline_runner=fp(old),current_runner=fp(new),groups=groups,complete_inverse=True,limits_changed=False,fence_changed=False,stage_logic_changed=False,native_executions=0))
 history_ref=copy(BASE/'PRIOR_ATTEMPT_HISTORY.json','history/ACTUAL50_PRIOR_ATTEMPT_HISTORY.json')
 receipt_ref=copy(BASE/'LEAN_VERIFICATION.json','supplier/PARENT_LEAN_VERIFICATION.json')
 copy(BASE/'CHECKED_PUBLICATION_COMPLETE.json','supplier/PARENT_CHECKED_PUBLICATION_COMPLETE.json')
 copy(BASE/'checked_readback/SOURCE_READBACK.json','supplier/PARENT_CHECKED_READBACK.json')
 copy(BASE/'INPUT_BINDINGS.json','reference/PARENT_INPUT_BINDINGS.json')
 copy(BASE/'CURRENT_DEPENDENCY_RESOLUTION.json','reference/PARENT_DEPENDENCY_RESOLUTION.json')
 copy(BASE/'checked_packet/CURRENT_RESULT_SCOPE.json','reference/PARENT_CURRENT_RESULT_SCOPE.json')
 copy(BASE/'source'/(PARENT+'.lean'),'supplier/'+PARENT+'.lean')
 copy(BASE/'source'/(PARENT+'Audit.lean'),'supplier/'+PARENT+'Audit.lean')
 history=dict(schema=1,status='ALL_PRIOR_COLUMN50_COSTS_RETAINED',prior_consumed_seconds=PRIOR,cost_reset=False,previous_prior_consumed_seconds=run['prior_consumed_seconds'],previous_history=history_ref,
  successful_actual50=receipt_ref,actual50_charge_seconds=run['current_charge_seconds'],actual50_processes=3,all_earlier_failures_and_costs_retained=True,new_five_rows49_native_processes=0,cause_of_historical_timeouts='UNESTABLISHED')
 write('PRIOR_ATTEMPT_HISTORY.json',history)
 claimbody=load(CLAIMS);active=claimbody['active'];task=next(x for x in active if x['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
 ck('actual_provided_fence3_snapshot',task['agentNumber']==468 and task['owner']=='bowen' and task['fence']==3 and task['status']=='active')
 copy(CLAIMS,'FROZEN_ROOT_CLAIM_SNAPSHOT.json');write('ACTUAL_NATIVE_CLAIM.json',task)
 limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3)
 disabled=dict(schema=1,status='DISABLED_PROPOSAL_NOT_AUTHORITY',native_enabled=False,agent=468,fence=3,task=task,source_commit=COMMIT,source_readback=READBACK,root_review_complete=False,new_processes_allowed=3,stages=['compile','official_replay','literal_audit'],limits=limits,prior_consumed_seconds=PRIOR,cost_reset=False,prelaunch_required=True,accepted_supplier_reruns=0,P196='UNDECIDED',canonical_admission=False)
 write('DISABLED_AUTHORITY.json',disabled)
 write('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,status='EXACT_CHECKED_PARENT_REUSED_CURRENT_TARGET_UNCOMPILED',source_candidate=source_done['candidate'],source_readback=source_done['readback'],source_independent_review=None,source_independent_review_pending=True,
  checked_parent=success['candidate'],checked_parent_readback=success['readback'],checked_parent_object=success['object'],objects=94,saved_receipt_rows=97,
  inherited93_current_object_bindings_reused=True,inherited96_saved_receipt_origins_preserved=True,only_new_result_module=PARENT,
  duplicate_origin_qualification='The inherited two ZeroGap paths and shared Foundation/ThreeTwelve origins remain separate receipt rows, with one physical object per exact module. No origin is discarded.',
  inherited_qualifications=['ThreeTwelveFutureFrame saved THREEPASS plus DATA-only postprocess completion is retained exactly; no native stage rerun.','Prior one-LF materializations, failure history and missing-draft replacement qualifications remain in the exact parent records.','Frozen old disabled/preparation/source-only phrases are historical. The parent terminal receipt is checked; this new FiveRows49 target remains uncompiled.'],
  next_e613_continuation_not_an_input=True,standard_runtime_map_reused_exactly=True,new_native_processes=0))
 write('INPUT_RESTORATION_PLAN.json',dict(schema=1,status='PASS_DATA_ONLY_RESTORATION',unique_modules=94,receipt_rows=97,objects=restoration,accepted_source_or_proof_checks_rerun=False,native_processes=0))
 write('NATIVE_PROPOSAL.json',dict(schema=1,status='DISABLED_PENDING_ROOT_AUTHORITY_AND_COMPLETE_PRELAUNCH',task=task,module=MODULE,source_commit=COMMIT,limits=limits,
  commands=[['lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o','objects/'+MODULE+'.olean','source/'+MODULE+'.lean'],['lean4checker',MODULE],['lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','source/'+MODULE+'Audit.lean']],
  stage_order=['compile','official_replay','literal_audit'],stop_first_failure=True,planned_new_processes=3,accepted_supplier_reruns=0,prior_consumed_seconds=PRIOR))
 write('PREPARATION_SCOPE.json',dict(schema=1,status='COMPLETE_DISABLED_PREPARATION_PENDING_INDEPENDENT_SOURCE_AND_ROOT_CONTROL_REVIEW',source=expected['source'],audit=expected['audit'],module=MODULE,source_commit=COMMIT,source_readback=READBACK,
  exact_runner_groups=8,runner=fp(new),objects=94,saved_receipt_rows=97,standard_objects=1471,runtime_components=5,limits=limits,prior_consumed_seconds=PRIOR,
  fresh_physical_object_hashes=94,runtime_map='Exact1476-row body reuse from checked Actual50; its three postchecks passed. The runner will freshly hash the entire map before native launch and after every stage.',
  source_independent_review=None,source_independent_review_pending=True,actual_native_authority=None,prelaunch_publication=None,new_native_processes=0,source_compilation=False,accepted_supplier_stage_reruns=0,canonical_admission=False,P196='UNDECIDED'))
 ck('no_activation_materialized',not (ROOT/'PRELAUNCH_AUTHORITY.json').exists() and not (ROOT/'PRELAUNCH_PUBLICATION.json').exists() and not (ROOT/'ACTIVATION_CONSUMED.json').exists() and not (ROOT/'LEAN_VERIFICATION.json').exists())
 ck('source_axon_query_order',re.findall(r'(?m)^#print axioms (.+)$',(ROOT/'source'/(MODULE+'.lean')).read_text())==['same_one_ten_predecessor_high111_impossible','same_u26_one_return40_five_rows49'])
 ck('audit_axon_query_order',re.findall(r'(?m)^#print axioms (.+)$',(ROOT/'source'/(MODULE+'Audit.lean')).read_text())==['literal_same_one_ten_predecessor_high111_impossible','literal_same_u26_one_return40_five_rows49'])
 write('PREPARATION_DATA_REPORT.json',dict(schema=1,status='PASS_CURRENT_DISABLED_PREPARATION_DATA',total=len(CHECKS),passed=len(CHECKS),failed=0,records=CHECKS,prior396_or18_suites_rerun=False,controller_or_native_executions=0))
 write('README.md','FiveRows49 first native preparation.\n\nStatus: disabled, no execution. The exact d00 source and full literal audit remain uncompiled. The checked actual50 object is the only new object added to its94-module dependency union. Existing costs612.2148865589926seconds and all failure qualifications remain preserved. Eight runner edits affect only the current target, counts, source locator, query names and cumulative cost; strict CPU3/60s/8GiB/64MiB stage control is unchanged. Independent source review and exact Root authority are required before a separately published, wholly read-back prelaunch can execute.\n')
 files=[p for p in sorted(ROOT.rglob('*')) if p.is_file() and 'objects' not in p.relative_to(ROOT).parts and p.name not in ['PREPARATION_PACKET_MANIFEST.json','PREPARATION_TEXT_EXPORT.json']]
 rows=[dict(path=p.relative_to(ROOT).as_posix(),**pin(p)) for p in files]
 write('PREPARATION_PACKET_MANIFEST.json',dict(schema=1,scope='All preparation files except this manifest and object binaries; runtime and checked objects are bound in INPUT_BINDINGS.',rows=rows))
 print(json.dumps({'status':'PASS_DISABLED','records':len(CHECKS),'objects':94,'receipt_rows':97,'runner':fp(new),'input_bindings':pin(ROOT/'INPUT_BINDINGS.json'),'files_without_manifest':len(rows),'native_processes':0,'prior':PRIOR},indent=2))

if __name__=='__main__':main()
