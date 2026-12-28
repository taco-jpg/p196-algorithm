from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,re
R=Path(__file__).resolve().parent
def J(n):return json.loads((R/n).read_text())
def P(n):
 b=(R/n).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
rows=[]
def C(n,v,d=None):rows.append({'check':n,'pass':bool(v),'detail':d})
code=(R/'verify_three_stages.py').read_text();delta=J('RUNNER_DELTA.json');inverse=code
for i,op in reversed(list(enumerate(delta['operations']))):
 C('unique inverse '+str(i),inverse.count(op['after'])==op['count'])
 inverse=inverse.replace(op['after'],op['before'])
C('whole inverse recovers checked six-stage runner',inverse==(R/'reference/BASELINE_SIX_STAGE_RUNNER.py').read_text())
C('current runner identity',P('verify_three_stages.py')==delta['current'])
tree=ast.parse(code)
stage_assignment=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets))
stage_nodes=stage_assignment.value.elts
C('exact three stage tuples',len(stage_nodes)==3)
for i,(node,kind) in enumerate(zip(stage_nodes,['compile','official_replay','literal_audit'])):
 C('stage '+str(i)+' exact kind',ast.literal_eval(node.elts[2])==kind)
 C('stage '+str(i)+' only new module',isinstance(node.elts[1],ast.Name) and node.elts[1].id=='module')
C('one child launch callsite',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(tree))==1)
C('source and original parent stages absent',not any(x in code for x in ['core_names=','bridge_names=','01_core_compile','core_module']))
i=J('INPUT_BINDINGS.json');pub=J('SOURCE_PUBLICATION_BINDINGS.json');rb=J('SOURCE_READBACK.json');auth=J('DISABLED_PRELAUNCH_AUTHORITY.json');desc=J('PRELAUNCH_PUBLICATION.json');hist=J('PRIOR_ATTEMPT_HISTORY.json')
source={'source_commit':'8b56448b42b6eeef71ac52a61311c21d59e08fdc','source_root':'research/checkpoints/f86-original-seventeen-same-witness-six-high100-source','source_readback':'2da6000f189aa3821f8d6cfd4e59afd0a1d97820','source_readback_root':'research/checkpoints/f86-original-seventeen-same-witness-six-high100-source-readback'}
for label,obj in [('inputs',i),('authority template',auth),('publication template',desc)]:
 for key,value in source.items():C(label+' '+key,obj[key]==value)
C('source descriptor exact',pub['source']['commit']==source['source_commit'] and pub['source']['root']==source['source_root'])
C('source complete readback exact',pub['readback']['commit']==source['source_readback'] and pub['readback']['root']==source['source_readback_root'] and P('SOURCE_READBACK.json')==pub['readback']['binding'])
C('actual source readback status selector',rb['status']=='PASS_COMPLETE_SOURCE_ONLY_READBACK' and "source_readback['status']=='PASS_COMPLETE_SOURCE_ONLY_READBACK'" in code)
C('actual source readback row selector',len(rb['physical_rows'])==33 and "source_readback['physical_rows']" in code)
actual={x['path']:x for x in rb['physical_rows']}
C('only new source and literal audit selected',set(pub['files'])==set(i['sources'])=={'source','audit'})
for key,x in i['sources'].items():
 expected=pub['files'][key]
 C('exact source pin '+key,x['binding']==expected['binding']=={k:actual[x['candidate_path']][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 C('current source bytes '+key,P('source/'+x['relative_path'])==x['binding'])
 C('source local path '+key,x['path']==str(R/'source'/expected['native_path']) and x['relative_path']==expected['native_path'])
union=J('reference/EXACT_OBJECT_DEPENDENCY_UNION.json');bound={r['module']:r for r in union['objects']}
C('235 unique exact input modules',len(i['objects'])==235 and len({r['module'] for r in i['objects']})==235)
C('all input bindings match the frozen supplier union',all(x['binding']==bound[x['module']]['binding'] and x['source_path']==bound[x['module']]['local_exact_path'] for x in i['objects']))
C('all input module paths exact',all(x['path']==str(R/'objects'/x['relative_path']) and x['relative_path']==x['module'].replace('.','/')+'.olean' for x in i['objects']))
C('all objects use hardlinks without provider requests',all(x['method']=='hardlink' for x in i['objects']))
base=J('reference/BASELINE_INPUT_BINDINGS.json')
C('complete runtime and standard map unchanged',i['runtime_and_standard']==base['runtime_and_standard'])
C('1471 standard and five runtime bindings',len(i['runtime_and_standard'])==1476 and sum(r['kind']=='standard' for r in i['runtime_and_standard'])==1471 and sum(r['kind']=='runtime' for r in i['runtime_and_standard'])==5)
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
C('pinned search variables exact',i['search_path']=={'LEAN_PATH':str(R/'objects')+':'+str(runtime/'lean4/lib/lean'),'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin'})
C('new target absent from prepared imports',i['module'] not in bound and not (R/'objects'/(i['module'].replace('.','/')+'.olean')).exists())
C('three supplier outputs are inputs',all(n in bound for n in ['Original17CheckedExitWitnessPorts','SeventeenOneU26OneReturn40SixHigh100Exclusion','P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport']))
C('measured materialization belongs to exact input map',J('INPUT_MATERIALIZATION.json')['input_map']==P('INPUT_BINDINGS.json'))
C('original153 prior and residual preserved',hist['prior_consumed_seconds']=='987.701066582997596' and hist['remaining_seconds']=='212.298933417002404' and hist['reset'] is False)
C('shared 1200 exact Decimal accounting',Decimal(hist['prior_consumed_seconds'])+Decimal(hist['remaining_seconds'])==Decimal(hist['ceiling_seconds'])==Decimal(1200))
C('two-second reserve and streaming budget guard retained',"ceiling-prior-elapsed()<=Decimal(2)" in code and "wall=min(Decimal(60),ceiling-prior-current_charge-Decimal(2))" in code and 'budget_guard()' in code)
C('all launch wait cleanup CPU fields retained',all(x in code for x in ['launch_start','launch_end','wait_start','wait_end','timeout_cleanup_start','timeout_cleanup_end','child_cpu_delta','child_maxrss_cumulative_kib','process_still_running']))
C('first failure stops sequence',"if code!=0 or timed_out:" in code and "report['status']='FAILED';save();print(json.dumps(record),flush=True);break" in code)
C('exception cleanup and durable report retained',all(x in code for x in ['except BaseException as exc:','cleanup_process()','partial_object_binding','update_charge();save()']))
C('strict replay empty-log guard retained',"if kind=='official_replay':assert log.read_bytes()==b''" in code)
C('whole-log exact axiom parsing retained',"assert position==len(text)" in code and "'sorryAx' not in text" in code)
C('actual authority remains absent',not (R/'PRELAUNCH_AUTHORITY.json').exists())
C('disabled authority template cannot enable native',auth['native_enabled'] is False and auth['new_processes_allowed']==3 and auth['audit_selection']['selected'] is False and auth['review']['complete_current_source_and_controls'] is False)
C('current task snapshot proposed explicitly',auth['task']==J('ACTUAL_SOURCE_TASK_SNAPSHOT.json') and auth['agent']==468 and auth['fence']==1)
C('source task and exact fence assertions match',"TASK_ID='"+auth['task']['taskId']+"'" in code and "authority['fence']==1" in code and "authority['task']['fence']==1" in code)
C('acyclic preparation reference retained',"authority['approved_preparation_commit']==publication['approved_preparation_commit']" in code and "authority['review']['commit']!=publication['commit']" in code)
C('external activation commit is recorded',"'prelaunch_commit':publication['commit']" in code)
C('actual final approval and publication remain unset',desc['commit'] is None and desc['approved_preparation_commit'] is None and auth['review']['commit'] is None and desc['authority'] is None)
C('no consumed activation or native result exists',not (R/'ACTIVATION_CONSUMED.json').exists() and not (R/'LEAN_VERIFICATION.json').exists())
C('original17 boundary retained in input contract',i['original_binders']==17 and i['original_premises']==14 and i['conclusion_implications']==5 and i['new_premises']==0)
C('full5145 and canonical pool claims absent',i['whole5145_runtime_equivalence_claimed'] is False and i['global_pool_admission'] is False)
report={'schema':1,'status':'PASS_CURRENT_DISABLED_CONTROLS_DATA' if all(r['pass'] for r in rows) else 'FAIL_CURRENT_DISABLED_CONTROLS_DATA','checks':len(rows),'passed':sum(r['pass'] for r in rows),'failed':sum(not r['pass'] for r in rows),'records':rows,'native_executions':0,'historical_suites_rerun':0,'runner_imported_or_executed':False}
(R/'CURRENT_PREPARATION_DATA.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='records'},indent=2))
if report['failed']:raise SystemExit(1)
