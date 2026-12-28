from pathlib import Path
import json,hashlib,ast
R=Path(__file__).resolve().parent
old=(R/'reference/ROOT_COMPACT_SIX_STAGE_RUNNER.py.txt').read_text();s=old;ops=[]
def change(label,before,after):
 global s
 assert s.count(before)==1,(label,s.count(before))
 s=s.replace(before,after,1);ops.append({'label':label,'before':before,'after':after,'occurrences':1})
change('CPU3 exact affinity field',"'cpus':1,'cpu':1}","'cpus':1,'cpu':3}")
change('zero project inputs',"assert len(inputs['objects'])==228 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])==0 and len(inputs['runtime_and_standard'])==1476")
change('two exact immutable source files',"    for x in inputs['sources'].values(): assert pin(x['path'])==x['binding'],x['path']\n    return {'input_objects':228,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}","    for x in inputs['sources'].values():\n        assert pin(x['path'])==x['binding'],x['path']\n        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']\n    return {'input_objects':0,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}")
change('owned column50 authority',"'p196-f86-original17-two-checked-exit-successors-full153'","'p196-f86-u26-one-sevenrows49-column50-continuation'")
change('exact new source commit',"'e252c346652c4aba23de979da54ba6b0e04a3c6e'","'7709ce9af159009b52ab7f67f0d35e13f492ced0'")
change('three processes only',"authority['new_processes_allowed']==6","authority['new_processes_allowed']==3")
change('selected current module and no shared original budget',"assert 1 in os.sched_getaffinity(0)\ncore=inputs['core_module'];module=inputs['module'];endpoint=inputs['endpoint']\nfor name in [core,module]:assert not (objects/(name.replace('.','/')+'.olean')).exists()\nprior=Decimal(history['prior_consumed_seconds']);ceiling=Decimal(history['ceiling_seconds'])\nassert ceiling==1200 and prior==Decimal('657.473090396997596') and ceiling-prior==Decimal(history['remaining_seconds'])","assert 3 in os.sched_getaffinity(0)\nmodule=inputs['module'];assert module=='Return40SixPortScalars'\nassert inputs['explicit_imports']==['Lean.Elab.Tactic.Omega'] and inputs['explicit_project_imports']==[]\nassert not (objects/(module+'.olean')).exists()\nprior=Decimal(history['prior_consumed_seconds'])\nassert prior==Decimal('522.2489548869926') and history['cost_reset'] is False")
change('record component scope and full retained ledger',"    'prior_consumed_seconds':str(prior),'ceiling_seconds':str(ceiling),'current_charge_seconds':'0',\n    'remaining_seconds':str(ceiling-prior),'components':{},'canonical_pool_admission':False,\n    'whole5145_runtime_equivalence_claimed':False,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}","    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_column50_seconds':str(prior),\n    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],\n    'explicit_project_imports':[],'whole5145_runtime_equivalence_claimed':False,\n    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}")
begin=s.index("core_names=");end=s.index('current_charge=Decimal(0)',begin)
change('five complete queries and three exact stages',s[begin:end],"names=['incoming_two_eleven','triple_000_small','low_ut_future_support_bound','tail_eight_seventeen_eighteen_lower','eighteen_tail_eight']\nsource_names=['P196.Research.Return40SixPortScalars.'+x for x in names]\naudit_names=['P196.Research.Return40SixPortScalarsAudit.literal_'+x for x in names]\nstages=[\n ('01_compile',module,'compile',[str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources']['source']['relative_path']],source_names),\n ('02_official_replay',module,'official_replay',[str(checker),module],[]),\n ('03_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],audit_names)]\n")
change('remove separate original153 budget consumption',"        remaining=ceiling-prior-current_charge\n        assert remaining>Decimal(2), 'Shared original153 budget exhausted before next launch'\n",'')
change('unchanged 60-second wait limit',"        wall=min(Decimal(60),remaining-elapsed_pre-Decimal(2));assert wall>0","        wall=Decimal(60)")
change('CPU3 enforced in child',"os.setsid();os.sched_setaffinity(0,{1})","os.setsid();os.sched_setaffinity(0,{3})")
change('CPU3 measured in child',"'file_bytes':[67108864]*2,'affinity':[1]}","'file_bytes':[67108864]*2,'affinity':[3]}")
change('current and preserved combined charge',"        report['all_attempts_seconds']=str(prior+current_charge);report['remaining_seconds']=str(ceiling-prior-current_charge)","        report['all_column50_seconds']=str(prior+current_charge)")
change('no wrong original153 ceiling assertion',"        assert prior+current_charge<=ceiling\n",'')
change('three-stage scalar status',"        report['status']='PASS_BOTH_COMPONENTS_SIX_STAGES';report['full_original196_endpoint_compiled']=True;save()","        report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()")
change('exception preserves complete column50 cost',"    report['current_charge_seconds']=str(current_charge);report['all_attempts_seconds']=str(prior+current_charge)\n    report['remaining_seconds']=str(ceiling-prior-current_charge)","    report['current_charge_seconds']=str(current_charge);report['all_column50_seconds']=str(prior+current_charge)")
change('component summary and exit status',"print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],\n                  'remaining_seconds':report['remaining_seconds'],'P196':'UNDECIDED'}),flush=True)\nraise SystemExit(0 if report['status']=='PASS_BOTH_COMPONENTS_SIX_STAGES' else 1)","print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],\n                  'all_column50_seconds':report['all_column50_seconds'],'P196':'UNDECIDED'}),flush=True)\nraise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)")
change('self pin uses actual prepared runner name',"('runner','verify_six_stages.py')","('runner','verify_three_stages.py')")
assert 'ceiling' not in s and 'core_names' not in s
ast.parse(s)
r=s
for op in reversed(ops):
 if op['after']:
  assert r.count(op['after'])==1,op['label'];r=r.replace(op['after'],op['before'],1)
 else:
  # Empty replacements need an exact inverse position; this is checked by forward reconstruction below.
  pass
forward=old
for op in ops:
 assert forward.count(op['before'])==1;forward=forward.replace(op['before'],op['after'],1)
assert forward==s
(R/'verify_three_stages.py').write_text(s)
def p(b):
 b=b.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
d={'schema':1,'status':'DISABLED_PREPARATION_ONLY','baseline':'Root draft compact156 runner already statically reviewed at36f7e5d; no baseline execution is asserted','before':p(old),'after':p(s),'operations':ops,'whole_before':old,'whole_after':s,'exact_forward_reconstruction':True,'exact_whole_inverse':'Replace whole_after by whole_before; both complete bodies and hashes are retained. Empty per-span deletions are not misreported as unique local inverses.','source_changes':0,'native_execution':0,'purpose':'Adapt only wrapper routing, module/query count, CPU affinity and independent column50 ledger; retain exact source/audit and current runtime map.'}
(R/'WRAPPER_ADAPTATION.json').write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps({'runner':p(s),'operations':len(ops),'python_syntax_only':True,'native_execution':0}))
