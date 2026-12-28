from pathlib import Path
import hashlib,json,ast
R=Path('/workspace/scratch/audit-six-high100-same-history-first-native-0001');B=Path('/workspace/scratch/audit-return40-six-port-first-native-0001')
old=(B/'verify_three_stages_fence2.py').read_text();text=old;ops=[]
def pin(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def rep(before,after,label):
 global text
 assert text.count(before)==1,(label,text.count(before));text=text.replace(before,after);ops.append(dict(label=label,before=before,after=after))
rep("assert len(inputs['objects'])==0 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])==5 and len(inputs['runtime_and_standard'])==1476",'five exact inputs')
rep("return {'input_objects':0,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}","return {'input_objects':5,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}",'five postchecked inputs')
rep("assert authority['source_commit']==inputs['source_commit']=='7709ce9af159009b52ab7f67f0d35e13f492ced0'","assert authority['source_commit']==inputs['source_commit']=='c277dc47aabe2b88641616a0232b010e6f098c0d'",'exact source42')
rep("assert authority['new_processes_allowed']==3 and authority['limits']==limits","assert authority['new_processes_allowed']==3 and authority['limits']==limits\nassert authority['root_review_complete'] is True",'explicit Root review')
rep("('runner','verify_three_stages_fence2.py')","('runner','verify_three_stages.py')",'new self binding')
rep("module=inputs['module'];assert module=='Return40SixPortScalars'\nassert inputs['explicit_imports']==['Lean.Elab.Tactic.Omega'] and inputs['explicit_project_imports']==[]","module=inputs['module'];assert module=='SixHigh100SamePredecessorExclusion'\nassert inputs['explicit_imports']==['SixFifteenFutureReturn','ThreeTwelveFutureFrame','Return40TwelveRows50','Return40SixPortScalars']\nassert inputs['explicit_project_imports']==inputs['explicit_imports']",'module and four exact suppliers')
rep("assert prior==Decimal('522.2489548869926') and history['cost_reset'] is False","assert prior==Decimal('558.6059059059926') and history['cost_reset'] is False",'complete column50 ledger')
rep("'explicit_project_imports':[],'whole5145_runtime_equivalence_claimed':False,","'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,",'reported import scope')
before="names=['incoming_two_eleven','triple_000_small','low_ut_future_support_bound','tail_eight_seventeen_eighteen_lower','eighteen_tail_eight']\nsource_names=['P196.Research.Return40SixPortScalars.'+x for x in names]\naudit_names=['P196.Research.Return40SixPortScalarsAudit.literal_'+x for x in names]"
after="names=['same_six_high100_excluded','same_actual_head_six_high100_excluded']\nsource_names=['P196.Research.SixHigh100SamePredecessorExclusion.'+x for x in names]\naudit_names=['literal_'+x for x in names]"
rep(before,after,'two source and two full literal reports')
ast.parse(text);back=text
for o in reversed(ops):
 assert back.count(o['after'])==1,o['label'];back=back.replace(o['after'],o['before'])
assert back==old and not (R/'verify_three_stages.py').exists()
(R/'verify_three_stages.py').write_text(text);(R/'reference').mkdir(exist_ok=True);(R/'reference/CHECKED_SIXPORT_RUNNER.py.txt').write_text(old)
(R/'RUNNER_ADAPTATION.json').write_text(json.dumps(dict(schema=1,baseline=pin(B/'verify_three_stages_fence2.py'),current=pin(R/'verify_three_stages.py'),operations=ops,exact_forward_and_inverse=True,runner_executed=False,python_ast_only=True),indent=2)+'\n')
limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3)
template=dict(schema=1,native_enabled=False,agent=468,fence=2,task=None,source_commit='c277dc47aabe2b88641616a0232b010e6f098c0d',source_readback='dcbc657d169bf9a851476ddeaf905047cd23ee22',runner_file='verify_three_stages.py',runner=pin(R/'verify_three_stages.py'),new_processes_allowed=3,root_review_complete=False,limits=limits,prior_column50_charge_seconds='558.6059059059926',one_attempt_only=True,stop_on_first_failure=True,P196='UNDECIDED')
(R/'PROPOSED_AUTHORITY_TEMPLATE.json').write_text(json.dumps(template,indent=2)+'\n')
scope=dict(schema=1,status='DISABLED_SOURCE42_FIRST_NATIVE_PREPARATION',source_status='SOURCE_ONLY_UNCOMPILED',original_source_unchanged=True,original_audit_unchanged=True,public_interfaces=['same_six_high100_excluded','same_actual_head_six_high100_excluded'],parameter_counts=[36,42],scope='Conditional SAME P/U contradiction and actual SAME A/P/U head derivation; no full original196 consumer or global branch closure.',complete_original_source_and_literal_audit=True,four_checked_suppliers_and_Foundation=True,accepted_supplier_stage_reruns_allowed=0,previous_target_native_attempts=0,proposed_processes=3,native_processes=0,limits=limits,prior_column50_seconds='558.6059059059926',old_timeout_causes='UNESTABLISHED',canonical_pool_admission=False,P196='UNDECIDED')
(R/'PREPARATION_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
print(json.dumps(dict(status='SOURCE42_RUNNER_PREPARED_DISABLED',runner=pin(R/'verify_three_stages.py'),inverse_groups=len(ops),native=0)))
