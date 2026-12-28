import pathlib,json,hashlib,ast,sys,os
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
 p=pathlib.Path(root);checks=[]
 def ck(name,v):checks.append({'name':name,'pass':bool(v)})
 def data(n):return (p/n).read_bytes()
 def js(n):return json.loads(data(n))
 plan=js('PLANNED_OBJECT_OVERLAY.json');physical=js('PHYSICAL_OVERLAY_READBACK.json');old=js('history/PARENT_PLANNED_OBJECT_OVERLAY.json');native=js('history/PARENT_LEAN_VERIFICATION.json');handoff=js('history/PARENT_CHECKED_HANDOFF.json');api=js('PUBLIC_INTERFACES.json');review=js('ROOT_SOURCE_REVIEW.json');auth=js('attempt_01/NATIVE_SLOT_AUTHORITY.json')
 source=data('NormalSixteenSixRowsLowCarryPersistence.lean');audit=data('NormalSixteenSixRowsLowCarryPersistenceAudit.lean')
 sourcepin=pin(source);auditpin=pin(audit)
 ck('source exact',sourcepin==api['source']==auth['source'])
 ck('expanded audit exact',auditpin==api['audit']==auth['audit'])
 ck('Root source binding',all(sourcepin[k]==review['source'][k] for k in review['source']))
 ck('Root audit binding',all(auditpin[k]==review['audit'][k] for k in review['audit']))
 ck('Root source review retained',review['status']=='SOURCE_REVIEW_NO_CONCRETE_BLOCKER' and pin(data('ROOT_SOURCE_REVIEW.json'))==auth['root_source_review_binding'])
 ck('actual51 unchanged',len(api['actual51_arguments'])==51 and api['additional_actual_premises']==0)
 ck('whole source parent retained',api['parent_source_result_verbatim'] in source.decode())
 ck('whole expanded literal parent retained',api['parent_expanded_literal_result_verbatim'] in audit.decode())
 ck('only current direct import',source.decode().splitlines()[0]=='import NormalSixteenSixRowsFutureCut')
 ck('literal audit imports current module',audit.decode().splitlines()[0]=='import NormalSixteenSixRowsLowCarryPersistence')
 ck('no full closure claimed',api['complete_six_state_closure'] is False)
 ck('source97 identity',plan['source_commit']==auth['source_commit']=='97de031c8b424bef90a390bf05a15bd6f44154b7')
 ck('source83 readback',plan['source_readback']==auth['source_readback']=='83fae403a58259302b479e17201cad1bded53cb6')
 ck('checked parent committed',plan['parent_checked_commit']==handoff['candidate']['commit']=='e0b285fc2154d086b278afa291147b2d3a4fc4b3')
 ck('parent readback',plan['parent_checked_readback']==handoff['readback']['commit']=='25e06e2ee122bcd24eb6b8624e58021267cbe13c')
 ck('parent native status',native['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
 ck('parent native raw fingerprint',pin(data('history/PARENT_LEAN_VERIFICATION.json'))=={k:handoff['native_report'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 ck('parent three stages preserved',[s['stage'] for s in native['stages']]==['compile','official_replay','imported_audit'] and all(s['returncode']==0 and s['timed_out'] is False and s['object']==native['object'] for s in native['stages']))
 ck('parent spent cost separate',abs(sum(s['seconds'] for s in native['stages'])-plan['parent_current_seconds'])<1e-12 and plan['current_prior_seconds']==0)
 rows=plan['module_path_and_whole_byte_bindings'];oldrows=old['module_path_and_whole_byte_bindings']
 ck('56 unique inputs',len(rows)==56 and len({r['relative_path'] for r in rows})==56)
 ck('55 project plus Foundation',sum(r['role']=='pinned_input' for r in rows)==55 and sum(r['role']=='pinned_foundation' for r in rows)==1)
 ck('sum bytes exact',plan['input_bytes']==sum(r['expected_binding']['bytes'] for r in rows))
 ck('only one newly required module',set(r['module'] for r in rows)-set(r['module'] for r in oldrows)=={'NormalSixteenSixRowsFutureCut'})
 for r in rows:
  if r['module']=='NormalSixteenSixRowsFutureCut':
   ck('parent result input exact',r['expected_binding']==native['object']==handoff['object'] and r['provenance']['commit']==handoff['candidate']['commit'])
  else:
   prior=[x for x in oldrows if x['module']==r['module']]
   ck('prior input '+r['module'],len(prior)==1 and prior[0]['expected_binding']==r['expected_binding'] and prior[0]['relative_path']==r['relative_path'] and prior[0]['overlay_path']==r['original_path'])
  ph=[x for x in physical['rows'] if x['module']==r['module']]
  ck('physical input '+r['module'],len(ph)==1 and ph[0]['binding']==r['expected_binding'] and ph[0]['original_path']==r['original_path'] and ph[0]['overlay_path']==r['overlay_path'] and ph[0]['relative_path']==r['relative_path'])
 ck('physical plan hash',physical['plan']==pin(data('PLANNED_OBJECT_OVERLAY.json'))==auth['overlay'])
 ck('physical56 status',physical['status']=='PASS_STREAMED_EXACT56_OVERLAY_NO_NATIVE' and physical['project_inputs']==55 and physical['separate_foundation']==1 and physical['total_inputs']==56)
 ck('physical no native',physical['native_processes']==0 and physical['source_and_audit_execution']==0 and physical['parent_stages_rerun']==0)
 ck('CPU2 physically available',physical['selected_cpu']==2 and physical['cpus']==1 and 2 in os.sched_getaffinity(0))
 ck('scope of runtime honest',physical['whole5145_runtime_equivalence'] is False)
 for row in plan['source_and_audit_copies']:
  ck('physical source '+pathlib.Path(row['overlay_path']).name,pin(pathlib.Path(row['original_path']).read_bytes())==row['binding']==pin(pathlib.Path(row['overlay_path']).read_bytes()))
 for name,current_name,old_name in [('wrapper','attempt_01/verify_three_stages.py','history/PARENT_CHECKED_WRAPPER.py.txt'),('materializer','MATERIALIZE_EXACT_OVERLAY.py','history/PARENT_MATERIALIZER.py.txt')]:
  delta=js('WRAPPER_DELTA.json' if name=='wrapper' else 'MATERIALIZER_DELTA.json')
  before=data(old_name).decode();after=data(current_name).decode();work=before
  ck(name+' six operations',len(delta['operations'])==6)
  for i,op in enumerate(delta['operations']):
   ck(name+' forward unique '+str(i),work.count(op['before'])==1);work=work.replace(op['before'],op['after'])
  ck(name+' whole forward',work==after)
  for i,op in enumerate(reversed(delta['operations'])):
   ck(name+' inverse unique '+str(i),work.count(op['after'])==1);work=work.replace(op['after'],op['before'])
  ck(name+' whole inverse',work==before)
  ck(name+' current fingerprint',pin(after.encode())==delta['current'])
  ast.parse(after);ck(name+' Python AST',True)
 wrapper=data('attempt_01/verify_three_stages.py').decode();baseline=data('history/PARENT_CHECKED_WRAPPER.py.txt').decode();tree=ast.parse(wrapper)
 ck('entire stage/resource/parser tail unchanged',wrapper[wrapper.index('def save():'):] == baseline[baseline.index('def save():'):])
 values={'lean':'/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean','checker':'/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker','obj':plan['planned_output_object'],'module':'NormalSixteenSixRowsLowCarryPersistence','flags':['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']}
 def ev(x):
  if isinstance(x,ast.Constant):return x.value
  if isinstance(x,ast.Name):return values[x.id]
  if isinstance(x,ast.BinOp) and isinstance(x.op,ast.Add):return ev(x.left)+ev(x.right)
  if isinstance(x,ast.Call) and isinstance(x.func,ast.Name) and x.func.id=='str':return str(ev(x.args[0]))
  if isinstance(x,(ast.List,ast.Tuple)):
   out=[]
   for item in x.elts:
    if isinstance(item,ast.Starred):out.extend(ev(item.value))
    else:out.append(ev(item))
   return out
  raise ValueError(ast.dump(x))
 cmd=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='commands' for t in n.targets))
 commands=ev(cmd.value)
 expected=[['compile',[values['lean'],*values['flags'],'-o',values['obj'],values['module']+'.lean']],['official_replay',[values['checker'],values['module']]],['imported_audit',[values['lean'],*values['flags'],values['module']+'Audit.lean']]]
 ck('three exact actual command vectors',commands==expected)
 popens=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen']
 ck('one stage-loop Popen',len(popens)==1)
 if len(popens)==1:
  call=popens[0];kw={x.arg:ast.dump(x.value) for x in call.keywords}
  ck('Popen actual command variable',ast.dump(call.args[0])=="Name(id='command', ctx=Load())")
  ck('Popen cwd/env/setup variables',kw['cwd']=="Name(id='source_root', ctx=Load())" and kw['env']=="Name(id='env', ctx=Load())" and kw['preexec_fn']=="Name(id='setup', ctx=Load())")
 ck('single public endpoint parser',"endpoints=['same_u26_nine_one_nine_six_rows_low_carry']" in wrapper)
 ck('native authority disabled',auth['authorized'] is False and auth['task'] is None and auth['root_review_complete'] is False and auth['root_review_binding'] is None)
 ck('no output object',not pathlib.Path(plan['planned_output_object']).exists())
 ck('no current report/logs',not (p/'attempt_01/LEAN_VERIFICATION.json').exists() and not list((p/'attempt_01').glob('*.log')) and not list((p/'attempt_01').glob('*.resource.json')))
 ck('one first attempt only',auth['one_attempt_only'] is True and auth['native_processes']==0 and auth['original_provider_calls']==0)
 return {'schema':1,'status':'PASS_DISABLED_CURRENT_PREPARATION_DATA' if all(r['pass'] for r in checks) else 'FAIL_DISABLED_CURRENT_PREPARATION_DATA','checks':len(checks),'failed':sum(not r['pass'] for r in checks),'records':checks,'actual_commands':commands,'source_and_audit_execution':0,'native_launches':0,'provider_calls':0,'parent_stages_rerun':0,'historical_suites_rerun':0}
if __name__=='__main__':
 out=verify(sys.argv[1]);pathlib.Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:out[k] for k in ['status','checks','failed']}))
 if out['failed']:raise SystemExit(1)
