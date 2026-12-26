#!/usr/bin/env python3
"""Independent suffix13 review. Reads frozen text/data only; never imports a gate."""
import argparse,ast,hashlib,json,re
from pathlib import Path,PurePosixPath

def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(d):return {k:d[k] for k in ('bytes','sha256','git_blob')}
def dumps(d):return (json.dumps(d,ensure_ascii=False,indent=2)+'\n').encode()
def textpin(s):return pin(s.encode())
def funcs(s):
 return {n.name:ast.get_source_segment(s,n)+'\n' for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def literal(s,name):
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets):return ast.literal_eval(n.value)
 raise KeyError(name)
def tree_hash(files):
 root={};trees={}
 for path,d in files.items():
  node=root
  for part in path.split('/')[:-1]:node=node.setdefault(part,{})
  node[path.split('/')[-1]]=d['git_blob']
 def rec(node,path):
  parts=[]
  for name,v in sorted(node.items(),key=lambda kv:kv[0]+('/' if isinstance(kv[1],dict) else '')):
   sub=path+'/'+name if path else name;mode='40000' if isinstance(v,dict) else '100644';sha=rec(v,sub) if isinstance(v,dict) else v
   parts.append((mode+' '+name+'\0').encode()+bytes.fromhex(sha))
  body=b''.join(parts);sha=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest();trees[path]=sha;return sha
 return rec(root,''),trees

def review(proposal_raw,data_raw,owner_raw):
 p=json.loads(proposal_raw);d=json.loads(data_raw);owner=json.loads(owner_raw);checks=[]
 def ok(name,test,evidence=None):
  row={'name':name,'passed':bool(test)}
  if evidence is not None:row['evidence']=evidence
  checks.append(row)
  if not test:raise AssertionError(name)
 expected={'bytes':17811152,'sha256':'35d12ff7972a4b1922304d4629fcd9a14a9da872c858f4d5ce9fb3dcda9f7828','git_blob':'e4c9773c6412f4eeab774a999990300a23aee8ea'}
 ok('Exact frozen proposal bytes',pin(proposal_raw)==expected,expected)
 ok('Independent actual-data corpus binds proposal',d['proposal']==expected)
 ok('Frozen inactive local status',p['status']=='FROZEN_INACTIVE_PENDING_INDEPENDENT_REVIEW' and p['local_only'] is True)
 ok('No author native/provider/ref actions',p['native_execution']==p['provider_original_requests']==p['ref_actions']==0)
 scope={'new_modules':13,'full_endpoints':14,'new_native_stages':39,'old_modules':64,'old_selected_files':133,'old_native_stages':0,'project_closure':77}
 ok('Exact separately scoped suffix',p['scope']==scope)
 fs=p['files'];ok('224 exact files',len(fs)==p['payload_files']==224 and set(fs)==set(d['actual_payload']))
 inline=refs=0
 for name,v in fs.items():
  ok('Safe frozen path: '+name,not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts and '\\' not in name)
  ok('Actual full file pin: '+name,d['actual_payload'][name]==core(v),core(v))
  if 'content' in v:
   inline+=1;ok('Whole inline body: '+name,textpin(v['content'])==core(v))
  else:
   refs+=1;read=d['actual_reference_reads'][name];ok('Actual copied reference: '+name,read['path']==v['reference']['local_path'] and read['pin']==core(v))
 ok('155 inline and 69 actual binary/trace references',inline==155 and refs==69 and len(d['actual_reference_reads'])==69)
 th,trees=tree_hash(fs);ok('Exact complete Git tree',th==p['payload_tree_computed']=='56b203a972b94354d8088a8c0d58928b93233ef6',{'tree':th,'tree_count':len(trees)})
 def txt(name):return fs[name]['content']
 def js(name):return json.loads(txt(name))
 m=js('payload_manifest.json');oldm=json.loads(d['baseline_manifest']['content']);oldc=json.loads(d['baseline_control']['content']);c=json.loads(p['prepared_control']['content'])
 for key in ('manifest','control'):ok('Actual original '+key+' pin',textpin(d['baseline_'+key]['content'])==p['baseline'][key])
 oldfiles=dict(oldm['files']);oldfiles['payload_manifest.json']=p['baseline']['manifest']
 ok('Original complete virtual payload208',len(oldfiles)==208)
 changed=sorted(n for n in oldfiles if n in fs and core(oldfiles[n])!=core(fs[n]));added=sorted(set(fs)-set(oldfiles));removed=sorted(set(oldfiles)-set(fs))
 expected_changes=['actual_paired_gate.py','archive_inventory.py','frozen_input_binding.py','payload_manifest.json','prepare_actual_paired.py','provenance/BUNDLE_ORIGIN.json','provenance/NEW20_FULL22_PLAN.json','save_job_outcomes.py','targets/ElevenSixFourteenAfterFirstFour/source.lean.txt']
 ok('Exact nine modified paths',changed==expected_changes,changed)
 ok('Seventeen added paths and sole workflow removal',len(added)==17 and removed==['workflow.template.yml'],{'added':added,'removed':removed})
 for name,v in oldfiles.items():
  target=name if name in fs and core(fs[name])==core(v) else 'history/hosted_suffix15/'+name
  ok('Every original body retained: '+name,target in fs and core(fs[target])==core(v),{'current_or_history_path':target,'pin':core(v)})
 ok('Strict current manifest membership',set(m['files'])==set(fs)-{'payload_manifest.json'} and m['scope']==scope)
 for name,v in m['files'].items():ok('Manifest exact pin: '+name,core(v)==core(fs[name]))
 recipes=p['recipes'];ok('Twenty explicit reversible recipes',len(recipes)==20)
 paths=sorted({r['path'] for r in recipes});ok('Only five executable files have recipes',paths==['actual_paired_gate.py','archive_inventory.py','frozen_input_binding.py','prepare_actual_paired.py','save_job_outcomes.py'])
 for path in paths:
  current=txt('history/hosted_suffix15/'+path);start=current;rs=[r for r in recipes if r['path']==path]
  for index,r in enumerate(rs):
   pos=r['character_offset'];ok('Forward exact span '+path+' '+str(index),current[pos:pos+len(r['before'])]==r['before'],{'label':r['label'],'before':textpin(r['before']),'after':textpin(r['after'])})
   current=current[:pos]+r['after']+current[pos+len(r['before']):]
  ok('Whole forward result '+path,current==txt(path))
  for index,r in enumerate(reversed(rs)):
   pos=r['character_offset'];ok('Inverse exact span '+path+' '+str(index),current[pos:pos+len(r['after'])]==r['after'])
   current=current[:pos]+r['before']+current[pos+len(r['after']):]
  ok('Whole inverse restores original '+path,current==start)
 expected_changed={'frozen_input_binding.py':{'read_context','selected_files','required_payload_files','validate_texts','expected_copy_receipt','prepare_model'},'prepare_actual_paired.py':{'prepare'},'actual_paired_gate.py':{'main'},'archive_inventory.py':{'inventory'},'save_job_outcomes.py':{'main'}}
 expected_new={'frozen_input_binding.py':{'validate_hosted_prefix2','validate_observed_source_repair'},'actual_paired_gate.py':{'validate_root_local_activation'}}
 preserved=[];changed_functions=[]
 for path in sorted(n for n in fs if n.endswith('.py') and '/' not in n):
  current=txt(path);ast.parse(current);original=txt('history/hosted_suffix15/'+path) if path in paths else current
  oldfn,newfn=funcs(original),funcs(current)
  actualchange={n for n in oldfn if n in newfn and oldfn[n]!=newfn[n]}
  ok('Exact changed function set '+path,actualchange==expected_changed.get(path,set()))
  ok('Exact added function set '+path,set(newfn)-set(oldfn)==expected_new.get(path,set()))
  ok('No removed function '+path,not(set(oldfn)-set(newfn)))
  for name in sorted(set(oldfn)&set(newfn)):
   if name in actualchange:changed_functions.append({'path':path,'function':name,'before':textpin(oldfn[name]),'after':textpin(newfn[name])})
   else:
    ok('Whole unchanged function '+path+'::'+name,oldfn[name]==newfn[name]);preserved.append({'path':path,'function':name,'pin':textpin(newfn[name])})
 helper=txt('successor_gate.py');driver=txt('actual_paired_gate.py');baseline_driver=txt('history/hosted_suffix15/actual_paired_gate.py');binding=txt('frozen_input_binding.py')
 ok('Whole helper source unchanged',core(fs['successor_gate.py'])==core(oldfiles['successor_gate.py']))
 runstage=funcs(helper)['run_stage'];ok('Exact inherited stage helper',textpin(runstage)['bytes']==2118 and textpin(runstage)['sha256']=='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
 def native(s):return s[s.index('            records.append(h.run_stage("compile",'):s.index('            axioms = h.parse_axioms')]
 ok('Exact native compile/replay/audit span',native(driver)==native(baseline_driver) and textpin(native(driver))['bytes']==686 and textpin(native(driver))['sha256']=='dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5')
 ok('Unchanged source policy and runtime hydrator',all(core(fs[n])==core(oldfiles[n]) for n in ['lean_source.py','consumer_runtime_hydrate.py']))
 ok('Explicit exclusive execution modes','add_mutually_exclusive_group(required=True)' in driver and 'mode.add_argument("--prepare-only", action="store_true")' in driver and 'mode.add_argument("--execute-local", action="store_true")' in driver)
 main=funcs(driver)['main'];activation=funcs(driver)['validate_root_local_activation']
 ok('Prepare-only returns before Root execution authorization',main.index('if args.prepare_only:')<main.index('        h.require(args.execute_local')<main.index('activation_raw, activation = validate_root_local_activation')<main.index('h.validate_runtime(args, control)')<main.index('for index, row in enumerate(rows):')<main.index('records.append(h.run_stage("compile",'))
 for phrase in ['Actual prepared control reconstruction differs','Actual old copy receipt differs','No proof process is allowed during validation','Old native execution is forbidden','New object already present before native execution','Each attempt needs a fresh ordinary output directory','New target object must be absent','Target object changed between proof stages','Exactly thirty-nine new native proof stages required']:
  ok('Current mandatory driver guard: '+phrase,phrase in driver)
 for phrase in ['args.root_activation is not None','len(args.source_commit) == 40','os.environ.get("GITHUB_ACTIONS") != "true"','hashlib.sha256(raw).hexdigest() == args.expected_root_activation','p196-root-local-suffix13-activation-v1','AUTHORIZED_LOCAL_NATIVE_ONCE','activation["source_commit"] == args.source_commit','activation["control_sha256"] == args.expected_control','activation["driver_sha256"] == digest(__file__)','activation["payload_manifest_sha256"] == control["payload_manifest"]["sha256"]','activation["packet"] == str(packet)','activation["output"] == str(output)','activation["new_order"] == control["new_order"]','activation["max_new_native_stages"] == 39','activation["old_native_stages"] == 0','activation["root_prefix2_admission"] == binding.ROOT_PREFIX2_ADMISSION_PIN','activation["runtime"] == control["runtime"]','activation.get("github_run") is None','activation.get("github_attempt") is None']:
  ok('Root activation field guard: '+phrase,phrase in activation)
 ok('No false hosted result identity',driver.count('"workflow_run": None, "workflow_attempt": None')==4 and '"workflow_branch": None' in driver and '"ROOT_OWNED_LOCAL"' in driver)
 ok('Accepted prior current targets only after all three stages',main.index('axioms = h.parse_axioms')<main.index('accepted.append(item)') and 'for item in accepted' in main and '"uncompleted_modules": MODULES[len(accepted):]' in main)
 ok('Archive maps current13 at original index7', 'plan["modules"][len(binding.ALL_PREFIX_MODULES):]' in txt('archive_inventory.py') and '"original_index": index + len(binding.ALL_PREFIX_MODULES)' in txt('archive_inventory.py'))
 ok('Local outcomes cannot grant acceptance',"'new_acceptance_by_this_record':False" in txt('save_job_outcomes.py') and "'workflow_run':None,'workflow_attempt':None,'workflow_branch':None" in txt('save_job_outcomes.py'))
 cr=p['prepared_control']['content'];cp=textpin(cr)
 ok('Exact prepared control',cp==core(p['prepared_control'])==d['data_execution']['prepared_control'] and cp['bytes']==1537352 and cp['sha256']=='35eb552a8e10dfb23a45973c116cce3d61e8ce4b01d7044b059955b3ee18e59f',cp)
 ok('Current local control scope',c['scope']==scope and c['schema']=='p196-actual20-local-suffix13-full14-control-v1' and c['branch'] is None and c['execution_environment']=='ROOT_OWNED_LOCAL')
 ok('Original suffix15 control binding',c['original_suffix15_control']==p['baseline']['control'])
 ok('Actual prepared240 exact members',len(d['actual_prepared'])==240 and set(d['actual_prepared'])==set(c['files'])|{'control.json'} and d['actual_prepared']['control.json']==cp)
 for name,v in c['files'].items():ok('Actual prepared body '+name,d['actual_prepared'][name]==v)
 ok('Componentwise prepared serialization order',list(c['files'])==sorted(c['files'],key=lambda n:tuple(n.split('/'))))
 ok('Remaining13 is exact original suffix after first2',c['new_order']==oldc['new_order'][2:] and [r['module'] for r in c['modules']]==c['new_order'])
 ok('Old62 plus the admitted2 only',c['old_order']==oldc['old_order']+oldc['new_order'][:2] and len(c['old_order'])==len(set(c['old_order']))==64)
 ok('No new/old intersection and exact77 closure inventory',not(set(c['new_order'])&set(c['old_order'])) and len(set(c['new_order']+c['old_order']))==77)
 ok('Old native zero in every control field',c['dependency_compilations']==c['dependency_replays']==c['dependency_audits']==0)
 ok('Runtime, toolchain and checker unchanged',all(c[k]==oldc[k] for k in ['runtime','toolchain','checker_commit']))
 ok('Resource caps unchanged',c['limits']==oldc['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'jobs':1})
 ok('Root exclusively preserves local originals',c['original_intake']=={'preferred':'ROOT_PRESERVED_LOCAL_ARCHIVE','provider_acquisitions_by_controller':0,'console_binary_export':False,'root_exclusive_acquisition':True})
 plan=js('provenance/NEW20_FULL22_PLAN.json');oldplan=json.loads(txt('history/hosted_suffix15/provenance/NEW20_FULL22_PLAN.json'));origin=js('provenance/BUNDLE_ORIGIN.json')
 ok('Full original20/22 context retained',plan['new_order']==oldplan['new_order'] and len(plan['modules'])==20 and sum(r['full_endpoint_count'] for r in plan['modules'])==22)
 newbind=plan['source_revision']['source_bindings'];oldbind=oldplan['source_revision']['source_bindings'];target=c['new_order'][0]
 ok('Only current first source authority changes',{k for k in newbind if newbind[k]!=oldbind[k]}=={target})
 ok('Current source revision pins agree with executable literals',literal(binding,'CURRENT_SOURCE_BINDINGS')==newbind and origin['source_revision']['source_bindings']==newbind)
 endpoint_table=[];all_sources={};available=set(c['old_order'])
 for module in c['old_order']:
  n='work/'+module.replace('.','/')+'.lean';all_sources[module]=txt(n)
 for i,(row,oldrow) in enumerate(zip(c['modules'],oldc['modules'][2:])):
  module=row['module'];allowed={'index'} | ({'source_sha256','source_bytes','source_git_blob','source_origin','canonical_source'} if i==0 else set())
  ok('Only allowed per-module control delta '+module,{k:v for k,v in row.items() if k not in allowed}=={k:v for k,v in oldrow.items() if k not in allowed})
  ok('Exact current/original indices '+module,row['index']==i and row['original_index']==i+7)
  stem=module.rsplit('.',1)[1];srcpath='targets/'+stem+'/source.lean.txt';source=txt(srcpath);audit=txt(row['audit_path']);meta=js(row['metadata_path']);sp=textpin(source)
  ok('Current source body and prepared path '+module,sp=={'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}==c['files'][row['source_path']])
  ok('Literal unchanged full audit '+module,textpin(audit)=={'bytes':row['audit_bytes'],'sha256':row['audit_sha256'],'git_blob':row['audit_git_blob']}==core(oldfiles[row['audit_path']]))
  ok('Unchanged raw endpoint metadata '+module,core(fs[row['metadata_path']])==core(oldfiles[row['metadata_path']]))
  ok('Entire full intended types '+module,row['type_examples']==oldrow['type_examples']==meta['type_examples'] and row['endpoints']==oldrow['endpoints']==meta['endpoints'] and row['full_endpoint_count']==len(meta['type_examples'])==len(meta['endpoints']))
  rendered=meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints'])
  ok('Full literal audit render '+module,rendered==audit)
  imports=re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',source,re.M)
  ok('Literal imports and dependency precedence '+module,imports==row['imports'] and {n for n in imports if n.startswith('P196.')}<=available)
  ok('New source has no preexisting object '+module,row['source_path'][:-5]+'.olean' not in c['files'])
  if i:ok('Other12 complete sources unchanged '+module,sp==core(oldfiles[srcpath]) and row['source_origin']==oldrow['source_origin'])
  else:ok('Only R4 current source owner/body',sp==p['r4_source'] and row['source_origin']==p['r4_source_owner'])
  all_sources[module]=source;available.add(module)
  endpoint_table.extend({'module':module,'endpoint':name,'literal_type_example':example,'audit':textpin(audit)} for name,example in zip(row['endpoints'],row['type_examples']))
 ok('Fourteen complete unique endpoint contracts',len(endpoint_table)==len({r['endpoint'] for r in endpoint_table})==14)
 for row,oldrow in zip(plan['modules'],oldplan['modules']):
  mod=row['module'];stem=mod.rsplit('.',1)[1]
  ok('Full20 immutable audit and endpoint fields '+mod,row['audit']==oldrow['audit'] and row['endpoints_file']==oldrow['endpoints_file'] and row['endpoints']==oldrow['endpoints'])
  if mod!=target:ok('Full other19 current source field '+mod,row['source']==oldrow['source'] and row['selected_source_authority']==oldrow['selected_source_authority'])
 todo=list(c['new_order']);semantic=set()
 while todo:
  module=todo.pop()
  if module in semantic:continue
  ok('Every reached project import is retained '+module,module in all_sources);semantic.add(module)
  todo.extend(n for n in re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',all_sources[module],re.M) if n.startswith('P196.'))
 ok('Exact inventory contains semantic closure',semantic<=set(c['old_order']+c['new_order']))
 prefix=js('provenance/ACCEPTED_HOSTED_PREFIX2.json');rootraw=prefix['root_admission']['content'];root=json.loads(rootraw);peerraw=prefix['independent_original_review']['content'];peer=json.loads(peerraw)
 ok('Genuine Root admission complete bytes',textpin(rootraw)==p['root_prefix2_admission']==c['root_prefix2_admission']==literal(binding,'ROOT_PREFIX2_ADMISSION_PIN') and rootraw==d['actual_root_prefix2_admission']['content'])
 ok('Distinct Root accepted2/full3/6 with original aggregate7',root['status']=='ACCEPTED_ORIGINAL_PREFIX2_FULL3_SIX_STAGES' and root['accepted_module_count']==2 and root['accepted_full_endpoint_count']==3 and root['successful_original_stage_count']==6 and root['aggregate_original_native']==7 and root['old_native']==root['native_processes_this_admission']==0)
 ok('Actual independent prefix2 review pinned unchanged',textpin(peerraw)==p['prefix2_review']==root['independent_original_review'] and peer['check_count']==len(peer['checks'])==4764 and all(v['passed'] is True for v in peer['checks']))
 ok('Root admission is not pending or granted by adapter',prefix['status']=='ROOT_ADMITTED_HOSTED_PREFIX2' and prefix['root_admission_required_before_freeze'] is False and prefix['old_native_by_this_adapter']==0 and prefix['new_admission_by_adapter'] is False)
 ok('Original two are exactly positions5/6',prefix['completed_order']==plan['new_order'][5:7] and prefix['remaining_order']==plan['new_order'][7:] and prefix['original_full20_order']==plan['new_order'] and prefix['original_suffix15_order']==oldc['new_order'] and prefix['original_old62_order']==oldc['old_order'])
 ok('Original hosted identity is distinct',prefix['original_identity']['candidate']=='9a5bda4786b43e8c1039bbf00fc08e0b31931afb' and str(prefix['original_identity']['run'])=='52005758547')
 for name,item in prefix['files'].items():ok('Preserved actual original context text '+name,textpin(item['content'])==core(item))
 ok('Entire original suffix15 control retained',prefix['files']['run/control.json']['content']==d['baseline_control']['content'])
 aggregate=json.loads(prefix['files']['run/result.json']['content'])
 ok('Original failed-third boundary retained',aggregate['status']=='FAILED' and aggregate['native_processes']==7 and len(aggregate['accepted_modules'])==2 and aggregate['failed_module']==target and aggregate['old_native_stages']==0)
 ok('First2 objects published from actual original bytes',root['object_publication_from_actual_original_bytes'] is True)
 for i,admitted in enumerate(root['accepted_modules']):
  module=admitted['module'];desc=prefix['modules'][module];dep=c['dependencies'][module]
  ok('Admitted two exact ordered suppliers '+module,module==c['old_order'][-2+i] and admitted['original20_index']==i+5)
  for k in ('source','object','audit'):ok('Root admitted '+k+' exact '+module,admitted[k]==desc[k])
  ok('Root original result exact '+module,admitted['result']==desc['original_result']==dep['original_result'])
  ok('New copied dependency Root authority '+module,dep['source']==desc['source'] and dep['object']==desc['object'] and dep['root_admission']==p['root_prefix2_admission'] and dep['original_record_in']=='provenance/ACCEPTED_HOSTED_PREFIX2.json')
  result=json.loads(prefix['files']['run/'+desc['original_result_path']]['content'])
  ok('All successful original receipt records preserved '+module,result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS' and [r['stage'] for r in result['records']]==['compile','replay','audit'] and all(r['status']=='PASS' and r['exit_code']==0 and r['object_sha256']==desc['object']['sha256'] for r in result['records']))
  ok('Whole original endpoint/axiom sets preserved '+module,result['endpoints']==desc['full_endpoints'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in result['axioms'].values()))
 for module,olddep in oldc['dependencies'].items():ok('Every previous62 dependency descriptor exact '+module,c['dependencies'][module]==olddep)
 selected={}
 for module in c['old_order']:
  dep=c['dependencies'][module]
  for field,suffix in [('source','.lean'),('object','.olean')]:
   name='work/'+module.replace('.','/')+suffix;selected[name]=dep[field]
   ok('Actual selected '+field+' '+module,d['actual_payload'][name]==d['actual_prepared'][name]==dep[field])
  if 'selected_trace' in dep:
   name='work/'+module.replace('.','/')+'.trace';selected[name]=dep['selected_trace'];ok('Actual selected trace '+module,d['actual_payload'][name]==d['actual_prepared'][name]==dep['selected_trace'])
 ok('133 actual copy pins and five traces',len(selected)==133 and sum(n.endswith('.trace') for n in selected)==5 and sum(n.endswith('.olean') for n in selected)==64)
 ok('No selected object removed/rebuilt',set(n for n in c['files'] if n.endswith(('.olean','.trace')))==set(n for n in selected if n.endswith(('.olean','.trace'))))
 repair=js('provenance/SOURCE_REPAIR_R4.json');rpraw=repair['packet']['content'];rp=json.loads(rpraw);rrraw=repair['independent_review']['content'];rr=json.loads(rrraw)
 ok('Exact source-repair packet and independent authority',textpin(rpraw)==p['r4_packet']==literal(binding,'SOURCE_REPAIR_PACKET_PIN') and textpin(rrraw)==p['r4_review']==literal(binding,'SOURCE_REPAIR_REVIEW_PIN'))
 ok('Source-only R4 review reused without mathematical reproof',rr['check_count']==len(rr['checks'])==89 and all(r['passed'] is True for r in rr['checks']) and repair['native_processes']==0)
 prior=rp['files']['original/source.lean.txt']['content'];current=rp['files']['ElevenSixFourteenAfterFirstFour.r4.lean.txt']['content'];before='  have hPrev : z-1=j := by dsimp [z]; omega\n';after='  have hPrev : z-1=j := by dsimp [z]\n'
 ok('Only observed seven-byte repair',prior.count(before)==1 and prior.replace(before,after,1)==current and len(prior.encode())-len(current.encode())==7)
 ok('Current source packet/body agrees with exact published owner',textpin(current)==p['r4_source']==core(fs['targets/ElevenSixFourteenAfterFirstFour/source.lean.txt']) and repair['current_source_origin']==p['r4_source_owner'])
 ok('Cached whole immutable source-owner readback',owner['full_readback_exact'] is True and owner['ref']==p['r4_source_owner']['ref'] and owner['path']==p['r4_source_owner']['path'] and owner['git_blob']==p['r4_source']['git_blob'] and owner['original_provider_requests']==0)
 ok('Original full2 audit unchanged',rp['audit']==core(fs[c['modules'][0]['audit_path']]))
 for field in ['PREFIX2_ADMISSION_FIELDS','PREFIX2_REVIEW_FIELDS','SOURCE_REPAIR_REVIEW_FIELDS']:
  body=root if field=='PREFIX2_ADMISSION_FIELDS' else peer if field=='PREFIX2_REVIEW_FIELDS' else rr
  for path,expected_value in literal(binding,field):
   value=body
   for key in path:value=value[key]
   ok('Explicit pinned semantic authority '+field+' '+'.'.join(map(str,path)),value==expected_value)
 platform=js('LOCAL_PLATFORM.json');runtime=d['actual_runtime_reads'];ex=d['data_execution']
 ok('Four actual runtime inputs read',set(runtime)=={'compiler','checker','export_receipt','manifest'})
 for name,row in runtime.items():ok('Actual Runtime36 bytes '+name,row['path']==platform['runtime_paths'][name] and row['pin']==platform['runtime_pins'][name],row)
 for name,key in [('compiler','lean_sha256'),('checker','checker_sha256'),('export_receipt','export_receipt_sha256'),('manifest','manifest_sha256')]:ok('Runtime actual/control binding '+name,runtime[name]['pin']['sha256']==c['runtime'][key])
 ok('Actual Python full validation and model serialization',ex['all_actual_copy_and_prepare_guards_passed'] is True and ex['selected_old_files']==133 and ex['selected_old_bytes_hashed']==sum(v['bytes'] for v in selected.values()) and ex['prepared_members']==240 and ex['actual_payload_members']==224)
 ok('Every generated receipt bound to control',all(c['files'][name]==v for name,v in ex['generated_files'].items()))
 ok('Independent DATA process/network guard active',ex['process_and_network_audit_hook_active'] is True and ex['native_processes']==ex['provider_original_acquisitions']==ex['ref_actions']==0)
 ok('Eight actual rejection cases',len(ex['rejection_cases'])==8 and len({r['name'] for r in ex['rejection_cases']})==8)
 for case in ex['rejection_cases']:ok('Actual rejection: '+case['name'],case['rejected'] is True and case['exception']=='ValueError',case['message'])
 authority=json.loads(d['hosted_review']['content']);ok('Prior independent hosted machinery review retained',textpin(d['hosted_review']['content'])==core(d['hosted_review']) and core(d['hosted_review'])['git_blob']=='686b71f526234697392fd57254b3b2cca12a95bb')
 ok('Author report raw bytes remain frozen',textpin(p['author_report']['content'])==core(p['author_report']))
 findings=[
  'This is an independent review of Support-authored local controller changes, reusing the prior independently reviewed hosted machinery. It does not repeat source mathematics or native proofs.',
  'The frozen proposal is inactive and contains exactly 224 payload files. Full Git object identities computed by this reviewer are not claims that the objects were created remotely.',
  'The only current proof scope is thirteen remaining modules, fourteen full endpoint audits, and at most thirty-nine new compile/replay/audit stages.',
  'The complete original twenty-module/twenty-two-endpoint source context remains authenticated. The first five and following two are separately admitted copied suppliers.',
  'All sixty-four old source/object pairs and five selected traces were hashed as actual local bytes: 133 selected files. Descriptor fixtures were not credited as byte reads.',
  'All original sixty-two dependency records remain exact. Only the two actually Root-admitted original hosted-prefix suppliers are added; no trace is invented for them.',
  'The Root prefix-two admission is a distinct genuine authority, not the independent proposal. It binds original two/full-three/six successful stages within a failed aggregate of seven stages.',
  'The failed third original module and its original failure remain preserved. This controller neither admits that failure nor reruns the two successful original suppliers.',
  'The sole current source change is the independently reviewed seven-byte redundant-tactic deletion in AfterFirstFour. Its exact published owner was separately read in full and is retained as a cached readback record.',
  'The twelve other current sources are byte-exact. Every original twenty-module audit and raw endpoint metadata file is retained; the fourteen current full literal type examples match original contracts.',
  'All twenty forward edits and exact inverse edits reproduce the entire five changed executable files. Function-level comparisons bind each preserved body and each permitted changed or new function.',
  'The inherited 686-byte native command span, 2118-byte run_stage body, complete successor helper, source policy, and runtime hydrator are unchanged.',
  'Runtime36 compiler, checker, export receipt, and complete manifest were actually read and hashed. The original one-thread, 8 GiB, 1200-second limits remain exact.',
  'The driver requires mutually exclusive prepare-only or execute-local mode. Prepare-only returns before any native call; actual execution requires a separate exact Root activation.',
  'The activation validator binds source commit, driver, manifest, prepared control, paths, current order, admitted-prefix authority, runtime, scope, and stage ceiling. A GitHub Actions identity is explicitly rejected.',
  'The current control branch and all provider-run fields are null for this distinct local route. The review does not fabricate a hosted run or an activation record.',
  'The active hosted workflow is deliberately removed and its complete original bytes are retained under history. The actual change set is nine modified paths, seventeen additions, and this one active-path removal.',
  'Every one of the original 208 payload bodies remains exact at its active path or explicit history path. Strict membership, all hashes, full source-context checks, and actual-copy guards remain enforced.',
  'Actual Python DATA validation reconstructed the 1,537,352-byte prepared control exactly, using componentwise path ordering. It checked all 240 prepared files and generated receipts.',
  'Eight independent rejection cases exercised pending or altered authorities, wrong source owner, wrong object pin, missing activation, and false hosted identity. Every case rejected with ValueError before native execution.',
  'Failure handling preserves current accepted-prefix results, raw stage receipts/logs, failed-module identity, and uncompleted scope. A complete three-stage result remains distinct from Root final admission.',
  'Reviewer native execution, provider-original acquisition, activation creation, and ref mutation are all zero. Root alone may create the genuine local activation and execute this reviewed route.'
 ]
 return {'schema':'p196-independent-local-suffix13-controller-review-v1','reviewer':'/root/verification_route','author':'/root/support_witness_lean','verdict':'PASS_INDEPENDENT_LOCAL_CONTROLLER_DATA_REVIEW','proposal':expected,'proposal_transfer':'d98c5e79ee7c574c20ae4ef76e66333844d09a92','payload_tree_computed':th,'payload_files':len(fs),'tree_count':len(trees),'prepared_control':cp,'scope':scope,'check_count':len(checks),'checks':checks,'rejection_case_count':len(ex['rejection_cases']),'rejection_cases':ex['rejection_cases'],'finding_count':len(findings),'findings':findings,'whole_native_block':textpin(native(driver)),'run_stage':textpin(runstage),'preserved_function_count':len(preserved),'preserved_functions':preserved,'changed_functions':changed_functions,'payload_delta':{'modified':changed,'added':added,'active_removed_but_historically_retained':removed},'semantic_closure':sorted(semantic),'restoration_context_only':sorted(set(c['old_order'])-semantic),'full_endpoint_table':endpoint_table,'root_prefix2_admission':p['root_prefix2_admission'],'independent_prefix2_review':p['prefix2_review'],'source_repair_packet':p['r4_packet'],'source_repair_review':p['r4_review'],'source_owner_readback':owner,'actual_data_execution':ex,'runtime_reads':runtime,'previous_hosted_controller_review':core(d['hosted_review']),'reproduction_inputs':{'proposal':pin(proposal_raw),'data':pin(data_raw),'source_owner_readback':pin(owner_raw)},'controller_correction_required':False,'root_activation_required':True,'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0}

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('proposal',type=Path);ap.add_argument('data',type=Path);ap.add_argument('source_owner',type=Path);ap.add_argument('output',type=Path);args=ap.parse_args()
 result=review(args.proposal.read_bytes(),args.data.read_bytes(),args.source_owner.read_bytes());raw=dumps(result);args.output.write_bytes(raw)
 print(json.dumps({'verdict':result['verdict'],'checks':result['check_count'],'rejections':result['rejection_case_count'],'findings':result['finding_count'],'report':pin(raw),'native':0}))
