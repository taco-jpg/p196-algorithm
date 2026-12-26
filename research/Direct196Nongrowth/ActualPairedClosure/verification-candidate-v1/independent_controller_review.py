#!/usr/bin/env python3
"""Independent Actual20 DATA-ONLY controller review; no native/network/ref actions."""
from __future__ import annotations
import argparse, ast, copy, hashlib, importlib.util, json, re, sys, tempfile
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode = True
CANONICAL='18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e'
CANONICAL_DIRECTORY='research/Direct196Nongrowth/ActualPairedClosure/native-preparation-v1'
BRANCH='research/serotine91-actual-paired-ancestry-verify-20261224'
DIRECTORY='research/checkpoints/serotine91-actual-paired-ancestry-verification-20261224'
WORKFLOW_PATH='.github/workflows/serotine91-actual-paired-ancestry.yml'
SCOPE={'new_modules':20,'full_endpoints':22,'new_native_stages':60,'old_modules':57,'old_selected_files':119,'old_native_stages':0,'project_closure':77}
PROPOSAL_PIN={'bytes':5899711,'sha256':'982baa3e2e7014119f14dfbc165a81c59f24d7b9eb52ccd95138e638f5f5ed37','git_blob':'2731766609a7ab021f6522ac7e73ff24b6fcd74e'}
ORIGIN_PIN={'bytes':33369,'sha256':'9c3f76a60eea945bb5ba250db6ebec664c25fe2024533e24c6152d61e085aebd','git_blob':'4a626077f75d18cb19cb0b7b3d0568a486cd3b7b'}
DOCUMENT_PINS={
 'NEW20_FULL22_PLAN.json':{'bytes':48299,'sha256':'debfaddc7755593f05aae71a025e18873bb7e506af0b4edf54ca330a0ea20b3c','git_blob':'66cfec475c1be3e2baa81f7b0aceebd0385b959f'},
 'ACCEPTED_OLD57_INPUTS.json':{'bytes':303827,'sha256':'848c99a2b320acc6e0a7e50339fc76955d3adf89b3e2b2027a71fee3c3172725','git_blob':'54380d1eeea2738e018a7c1d18a8dcbf3bed78f8'},
 'ROOT_INPUT_CHECKS.json':{'bytes':5075,'sha256':'14b833d2fff159bb6878f552dfda12b5793f667557bde60ce5c2e5577a79c28b','git_blob':'05f42223440847c46a99c2a92b952474403c88b5'},
 'CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json':{'bytes':71965,'sha256':'49d6182864c1fb1ecac897871b845c0215f226c0c8f7dd45bbdb6ebbaf8985ce','git_blob':'147e12fe220e1624375d4e792f554d2490dd7614'}}
HELPER_BLOBS={'successor_gate.py':'1168180f307e7f4dd05e81a8a07198923e75fbac','lean_source.py':'e5be91155c1263d12742047dee17bfc1a831b411','consumer_runtime_hydrate.py':'c8523ab3ec2d26bc584ef08ac2f0432c52f46970'}
CODE_FILES=set(HELPER_BLOBS)|{'frozen_input_binding.py','prepare_actual_paired.py','actual_paired_gate.py','archive_inventory.py','save_job_outcomes.py'}
checks=[]
denied_actions=[]

def audit_guard(event,args):
 if event.startswith(('subprocess.','socket.connect','socket.bind','os.exec','os.posix_spawn')) or event in {'os.system','urllib.Request'}:
  denied_actions.append(event)
  raise RuntimeError('Review forbids process/network action: '+event)
sys.addaudithook(audit_guard)

def pin(raw):
 if isinstance(raw,str): raw=raw.encode()
 return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def core(row): return {k:row[k] for k in ('bytes','sha256','git_blob')}
def dumps(value): return (json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()

def check(name,condition,evidence=None):
 row={'name':name,'passed':bool(condition)}
 if evidence is not None: row['evidence']=evidence
 checks.append(row)
 if not condition: raise AssertionError(name)

def relative(name):
 p=PurePosixPath(name)
 if not isinstance(name,str) or not p.parts or p.is_absolute() or p.as_posix()!=name or '\\' in name or any(x in {'.','..'} for x in p.parts): raise ValueError('Unsafe independent path')
 return p

def ordered(rows): return {n:rows[n] for n in sorted(rows,key=lambda n:PurePosixPath(n).parts)}

def load_module(name,path):
 spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);sys.modules[name]=module;spec.loader.exec_module(module);return module

def function(source,name):
 nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name==name]
 if len(nodes)!=1: raise ValueError('Function not unique: '+name)
 n=nodes[0];return ''.join(source.splitlines(keepends=True)[n.lineno-1:n.end_lineno]),n

def sequence(text,markers,name):
 positions=[text.find(x) for x in markers]
 check(name,all(x>=0 for x in positions) and positions==sorted(positions),{'markers':markers,'positions':positions})

def rejection(name,callback,expected):
 try: callback()
 except Exception as error:
  check('rejection:'+name,expected in str(error),{'exception':type(error).__name__,'expected_message_fragment':expected});return
 check('rejection:'+name,False,'Unexpected acceptance')

def git_tree(files):
 trie={}
 for path,item in files.items():
  node=trie;parts=relative(path).parts
  for part in parts[:-1]:
   node=node.setdefault(part,{})
   if not isinstance(node,dict): raise ValueError('Directory/blob collision')
  if parts[-1] in node: raise ValueError('Duplicate path')
  node[parts[-1]]=item['git_blob']
 records=[]
 def emit(node,prefix):
  entries=[]
  for name,child in node.items():
   directory=isinstance(child,dict);digest=emit(child,prefix+name+'/') if directory else child
   entries.append((name+('/' if directory else ''),name,digest,directory))
  raw=b''.join(('40000' if directory else '100644').encode()+b' '+name.encode()+b'\0'+bytes.fromhex(digest) for _,name,digest,directory in sorted(entries))
  digest=hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest();records.append({'path':prefix[:-1],'sha':digest,'entries':len(entries)});return digest
 return emit(trie,''),records

def root_and_payload(proposal_path,input_dir):
 raw=proposal_path.read_bytes();check('proposal:exact_frozen_bytes',pin(raw)==PROPOSAL_PIN,pin(raw));p=json.loads(raw)
 check('proposal:inactive_schema',p['schema']=='p196-actual20-controller-proposal-v1' and p['status']=='FROZEN_INACTIVE_DATA_ONLY_PROPOSAL')
 check('proposal:exact_scope',p['scope']==SCOPE)
 check('proposal:repository_and_locations',p['repository']=='taco-jpg/p196-algorithm' and p['required_primary_parent']==CANONICAL and p['branch']==BRANCH and p['directory']==DIRECTORY and p['workflow_path']==WORKFLOW_PATH)
 check('proposal:root_ownership_and_review_outside',p['required_independent_review'] is True and p['activation_owner']=='Root only' and p['review_and_publication_metadata_outside_strict_payload'] is True)
 intake=p['original_intake'];check('proposal:intake_zero',intake['log_downloads_now']==intake['artifact_downloads_now']==0 and intake['future_owner']=='Root only' and intake['preferred']=='ONE_ZIP')
 origin_raw=(input_dir/'BUNDLE_ORIGIN.json').read_bytes();check('root:origin_exact',pin(origin_raw)==ORIGIN_PIN)
 origin=json.loads(origin_raw)
 check('root:origin_authority',origin['canonical_commit']==CANONICAL and origin['canonical_directory']==CANONICAL_DIRECTORY and origin['new_plan']==DOCUMENT_PINS['NEW20_FULL22_PLAN.json'] and origin['old_inputs']==DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'])
 check('root:128_inputs',len(origin['files'])==128)
 root_raw={'BUNDLE_ORIGIN.json':origin_raw}
 for name,expected in origin['files'].items():
  path=input_dir/relative(name)
  check('root:ordinary:'+name,path.is_file() and not any(x.is_symlink() for x in [path,*path.parents]))
  raw=path.read_bytes();check('root:exact:'+name,pin(raw)==expected,expected);root_raw[name]=raw
 for name,expected in DOCUMENT_PINS.items(): check('root:fixed_document:'+name,pin(root_raw[name])==expected)
 context={name:json.loads(root_raw[name]) for name in list(DOCUMENT_PINS)+['BUNDLE_ORIGIN.json','RUNTIME_AUTHORITY.json','AUDIT_RENDER_ORDERS.json']}
 plan,old,root_checks,api=(context[n] for n in DOCUMENT_PINS)
 check('root:schemas',plan['schema']=='P196_ACTUAL20_FULL22_MINIMAL_OLD57_PLAN_V1' and old['schema']=='P196_ACTUAL20_CURRENT_ACCEPTED_OLD57_V1')
 check('root:original_authority',plan['authority_commit']==old['authority_commit']=='685ab527c7d56dd810724fed04f89b52c0bc4db5')
 check('root:20_22_60_57_0_77_119',[plan[k] for k in ['new_modules','full_endpoints','new_native_stages','old_modules','old_native_stages','project_closure','old_selected_copied_files']]==[20,22,60,57,0,77,119])
 check('root:matching_orders',plan['new_order']==old['new_order'] and plan['old_order']==old['old_order'])
 new_order,old_order=plan['new_order'],old['old_order']
 check('root:unique_disjoint_orders',len(new_order)==len(set(new_order))==20 and len(old_order)==len(set(old_order))==57 and not set(new_order)&set(old_order))
 check('root:input_verdict',root_checks['status']=='PASS_DATA_ONLY' and root_checks['old57_whole_source_hashes_checked'] is True and root_checks['all57_original_object_git_locators_bound'] is True and root_checks['new_native_processes']==root_checks['old_native_processes']==0)
 check('root:per_target_input_checks',[r['module'] for r in root_checks['checks']]==new_order and all(all(r[k] is True for k in ['literal_dependencies_precede','complete_endpoint_metadata','source_inventory_exact']) for r in root_checks['checks']))
 check('root:api_eleven',api['status']=='PASS_ELEVEN_DIRECT_ACCEPTED_IMPORT_INTERFACES' and api['actual_source_nodes']==20 and api['direct_accepted_imports']==len(api['bindings'])==11)
 check('root:api_old_bindings',plan['old_inputs']==DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'] and plan['source_api_bindings']==old['api_bindings']==DOCUMENT_PINS['CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json'])
 check('root:trace_policy',root_checks['old_trace_policy']==old['trace_policy'])
 inline={n:r['content'].encode() for n,r in p['files'].items()}
 check('payload:77_inline_119_references',len(inline)==77 and len(p['immutable_references'])==119 and not set(inline)&set(p['immutable_references']))
 for name,raw in inline.items():
  relative(name);check('payload:inline:'+name,pin(raw)==core(p['files'][name]),pin(raw))
 for name,blob in HELPER_BLOBS.items(): check('helper:whole_exact:'+name,inline[name]==root_raw['helpers/'+name] and pin(inline[name])['git_blob']==blob)
 for name in context: check('payload:root_provenance:'+name,inline['provenance/'+name]==root_raw[name])
 check('payload:old_driver_exact',inline['history/physical_four_gate.py']==root_raw['helpers/physical_four_gate.py'] and pin(inline['history/physical_four_gate.py'])['git_blob']=='68cc2b4a6ad6852a07b2bd92aaa3003b57d7cb1b')
 for name in ['manifest','expected_prepared_control','workflow']: check('payload:exact_'+name,pin(p[name]['content'])==core(p[name]),core(p[name]))
 return p,origin,root_raw,context,inline

def old_and_new(p,origin,root_raw,context,inline,payload):
 plan=context['NEW20_FULL22_PLAN.json'];old=context['ACCEPTED_OLD57_INPUTS.json'];new_order=plan['new_order'];old_order=old['old_order']
 policy=load_module('actual20_review_source_policy',payload/'lean_source.py')
 helper=load_module('actual20_review_helper_definitions',payload/'successor_gate.py')
 check('helper:zero_and_limits',helper.NATIVE_PROCESSES==0 and helper.MEMORY==8589934592 and helper.SECONDS==1200)
 check('old:exact_record_keys',set(old['modules'])==set(old['imports'])==set(old_order))
 selected,sources,graph,old_report={},{},{},[]
 for module in old_order:
  row=old['modules'][module];check('old:record_module:'+module,row['module']==module)
  source=root_raw['old-sources/'+module.replace('.','/')+'.lean.txt']
  check('old:actual_source:'+module,pin(source)==core(row['source'])==row['source_readback'])
  imports=[n for n in policy.imports(source.decode()) if n.startswith('P196.')]
  check('old:literal_imports:'+module,imports==old['imports'][module]);check('old:selected_dependencies:'+module,set(imports)<=set(old_order))
  sources[module]=source;graph[module]=imports
  if row.get('acceptance') is not None: authority=bool(re.fullmatch(r'[0-9a-f]{40}',row['acceptance']))
  else: authority=bool(row.get('status','').startswith('ACCEPTED') and row.get('accepted_key') and row.get('report') and (row.get('carrier') or row.get('copy_receipt')))
  check('old:existing_root_authority:'+module,authority)
  for field,suffix in [('source','.lean'),('object','.olean'),('selected_trace','.trace')]:
   if row.get(field) is None: continue
   expected=core(row[field]);name='work/'+module.replace('.','/')+suffix
   check('old:pin_shape:'+name,type(expected['bytes']) is int and expected['bytes']>=0 and re.fullmatch(r'[0-9a-f]{64}',expected['sha256']) and re.fullmatch(r'[0-9a-f]{40}',expected['git_blob']))
   check('old:unique_path:'+name,name not in selected);selected[name]=expected
   ref={'pin':expected,'repository':'taco-jpg/p196-algorithm','commit':CANONICAL,'path':CANONICAL_DIRECTORY+'/accepted-work/'+module.replace('.','/')+suffix,'mode':'100644','type':'blob','authority':DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'],'body_read_by_author':suffix=='.lean'}
   check('old:canonical_reference:'+name,p['immutable_references'][name]==ref)
   if suffix=='.lean':
    path=payload/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
  old_report.append({'module':module,'source':core(row['source']),'object':core(row['object']),'selected_trace':core(row['selected_trace']) if row['selected_trace'] else None,'original_record':'provenance/ACCEPTED_OLD57_INPUTS.json','original_record_key':module,'acceptance':row.get('acceptance'),'carrier':row.get('carrier'),'accepted_key':row.get('accepted_key'),'complete_root_record_retained':True})
 check('old:119_files_five_traces',len(selected)==119 and sum(n.endswith('.trace') for n in selected)==5)
 check('old:byte_totals',sum(old['modules'][m]['source']['bytes'] for m in old_order)==old['source_bytes']==965614 and sum(old['modules'][m]['object']['bytes'] for m in old_order)==old['object_bytes']==99648408)
 check('old:62_bodies_absent',all(not (payload/n).exists() for n in selected if not n.endswith('.lean')))
 rows,full_types,direct_old=[],[],set();available=set(old_order);orders=context['AUDIT_RENDER_ORDERS.json']
 check('new:audit_order20',[r['module'] for r in orders]==new_order and all(r['order']=='examples_then_queries' for r in orders))
 for index,row in enumerate(plan['modules']):
  module=row['module'];prefix='targets/'+module.rsplit('.',1)[1]+'/'
  check('new:ordered_module:'+module,row['index']==index and module==new_order[index]);bodies={}
  for field,name in [('source','source.lean.txt'),('audit','ImportedAudit.lean.txt'),('endpoints_file','ENDPOINTS.json')]:
   path=prefix+name;raw=inline[path];bodies[field]=raw
   check('new:canonical_path:'+path,row[field]['path']==CANONICAL_DIRECTORY+'/'+path)
   check('new:whole_body:'+path,raw==root_raw[path] and pin(raw)==core(row[field])==origin['files'][path])
  source,audit,meta=bodies['source'],bodies['audit'],json.loads(bodies['endpoints_file'])
  imports=policy.imports(source.decode());project=[n for n in imports if n.startswith('P196.')]
  check('new:literal_imports:'+module,imports==row['literal_imports']);check('new:topological_order:'+module,set(project)<=available)
  direct_old|=set(project)&set(old_order)
  check('new:endpoint_identity:'+module,meta['module']==module and meta['endpoints']==row['endpoints'] and all(n.startswith(module+'.') for n in meta['endpoints']))
  count=row['full_endpoint_count'];check('new:full_count:'+module,count in {1,2} and len(meta['endpoints'])==len(meta['type_examples'])==count==orders[index]['count'])
  rendered=(meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in meta['endpoints'])).encode()
  check('new:whole_expanded_audit:'+module,rendered==audit);check('new:audit_import:'+module,policy.imports(audit.decode())==[module])
  check('new:literal_full_example_count:'+module,len(re.findall(r'(?m)^example(?:\s|:|$)',policy.strip(audit.decode())))==count)
  helper.validate_source(source,policy,imports);check('new:accepted_source_policy:'+module,helper.NATIVE_PROCESSES==0)
  helper.validate_source(audit,policy,[module]);check('new:accepted_audit_policy:'+module,helper.NATIVE_PROCESSES==0)
  for endpoint,example in zip(meta['endpoints'],meta['type_examples']):
   short=endpoint.rsplit('.',1)[1]
   check('new:public_declaration_full_example:'+endpoint,bool(re.search(r'(?m)^(?:theorem|lemma)\s+'+re.escape(short)+r'\b',policy.strip(source.decode()))) and endpoint in example)
   full_types.append({'module':module,'endpoint':endpoint,'complete_type_example':example,'pin':pin(example)})
  rows.append({'index':index,'module':module,'imports':imports,'source_sha256':row['source']['sha256'],'source_bytes':row['source']['bytes'],'source_git_blob':row['source']['git_blob'],'source_origin':row['original_source_authority'],'canonical_source':row['source'],'source_path':'work/'+module.replace('.','/')+'.lean','audit_path':prefix+'ImportedAudit.lean.txt','audit_sha256':row['audit']['sha256'],'audit_bytes':row['audit']['bytes'],'audit_git_blob':row['audit']['git_blob'],'metadata_path':prefix+'ENDPOINTS.json','metadata_pin':core(row['endpoints_file']),'endpoints':meta['endpoints'],'type_examples':meta['type_examples'],'audit_header':meta['audit_header'],'audit_query_order':'examples_then_queries','original_audit_layout':row['original_audit_layout'],'full_endpoint_count':count})
  sources[module]=source;graph[module]=project;available.add(module)
 check('new:22_distinct_endpoints',len(full_types)==len({r['endpoint'] for r in full_types})==22)
 closure,todo=set(),list(new_order)
 while todo:
  module=todo.pop()
  if module not in closure:
   check('closure:source:'+module,module in graph);closure.add(module);todo.extend(graph[module])
 check('closure:exact77',closure==set(new_order)|set(old_order) and len(closure)==77);check('closure:eleven_direct_old',len(direct_old)==11)
 return selected,sources,graph,old_report,rows,full_types,direct_old,helper

def review_apis(api,old,sources,direct_old):
 report=[];identified=set()
 for label,record in api['bindings'].items():
  current=record.get('current_accepted_source',record.get('current_accepted',record.get('accepted_source')))
  matches=[m for m in old['old_order'] if core(old['modules'][m]['source'])==core(current)]
  check('api:unique_current_supplier:'+label,len(matches)==1)
  module=matches[0];identified.add(module);text=sources[module].decode()
  check('api:exact_current_supplier:'+label,pin(sources[module])==core(current))
  if 'module' in record: check('api:module:'+label,record['module']==module)
  interfaces=[]
  for item in record.get('checks',[]):
   check('api:literal_interface:'+label+':'+item['name'],item['identical'] is True and item['text'] in text)
   interfaces.append({'kind':item['kind'],'name':item['name'],'pin':pin(item['text'])})
  if 'current_header' in record:
   check('api:unchanged_header_record:'+label,record['header_identical'] is True and record['all_identical'] is True and record['old_header']==record['current_header'])
   for line in record['current_header']: check('api:actual_header_line:'+label+':'+line,line in text)
  if record.get('whole_source_identical') is True: check('api:whole_source_identity:'+label,core(record['old_source'])==core(current))
  if 'native_executions' in record: check('api:existing_data_only_review:'+label,record['native_executions']==record['new_theorems']==0)
  if label=='q16Continuation':
   check('api:q16_complete_signature',record['complete_public_signature'] in text and pin(record['complete_public_signature'])==core(record['public_signature']))
   check('api:q16_genuine_prior_authority',record['accepted_authority']['carrier']=='17b2cf7b36f12dc5536cda75ca7510ac842755c3' and record['accepted_authority']['key']=='q16_batch_ElevenSixFourteenQSixteenFiveContinuation')
  if label=='ordinaryPrefix':
   removal=record['exact_removed_text'];positions=[0]+[m.end() for m in re.finditer('\n',text)]
   candidates=[pos for pos in positions if pin(text[:pos]+removal+text[pos:])==core(record['historical'])]
   check('api:ordinary_prefix_exact_inverse',len(candidates)==1,{'insertion_character_offset':candidates[0] if candidates else None,'removed_bytes':len(removal.encode())})
   check('api:ordinary_prefix_named_interfaces',all(re.search(r'(?m)^def\s+'+re.escape(name)+r'\b',text) for name in record['definitions_unchanged']) and bool(re.search(r'(?m)^theorem\s+'+re.escape(record['full_theorem_type_and_proof_unchanged'])+r'\b',text)))
  if label=='afterCenter':
   check('api:after_center_whole_source',core(record['historical_source_pin'])==core(current))
   check('api:after_center_retained_full_type',len(record['full_type_examples'])==1 and 'example' in record['full_type_examples'][0])
  report.append({'label':label,'module':module,'accepted_source':core(current),'interfaces':interfaces,'root_interface_record_preserved':True})
 check('api:all_eleven_equal_direct_old_imports',identified==direct_old)
 return report

def independent_model(context,inline,manifest_raw,selected,rows):
 plan=context['NEW20_FULL22_PLAN.json'];old=context['ACCEPTED_OLD57_INPUTS.json']
 validation={'schema':'p196-actual20-frozen-input-validation-v1','status':'PASS_SOURCE_AND_DESCRIPTOR_DATA_ONLY','canonical_commit':CANONICAL,'plan':DOCUMENT_PINS['NEW20_FULL22_PLAN.json'],'accepted_inventory':DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'],'root_input_checks':DOCUMENT_PINS['ROOT_INPUT_CHECKS.json'],'current_accepted_api_bindings':DOCUMENT_PINS['CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json'],'scope':SCOPE,'new_order':plan['new_order'],'old_order':old['old_order'],'full_endpoints':[n for r in rows for n in r['endpoints']],'source_policy_checked_new_modules':20,'full_audits_exact':20,'old_source_bodies_checked':57,'selected_trace_policy':old['trace_policy'],'native_processes':0,'old_binary_body_validation':'Performed separately by actual_copy_receipt; descriptors alone do not validate objects'}
 copy_receipt={'schema':'p196-actual20-old57-copy-receipt-v1','status':'ACTUAL_SELECTED_BYTES_MATCH_ROOT_ACCEPTED_INPUTS','authority_commit':CANONICAL,'root_accepted_inventory':DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'],'modules':old['old_order'],'files':ordered(selected),'selected_files':119,'selected_traces':5,'trace_policy':old['trace_policy'],'old_compilations':0,'old_replays':0,'old_audits':0,'new_admission_by_copy_adapter':False}
 generated={'evidence/FROZEN_INPUT_VALIDATION.json':dumps(validation),'evidence/OLD57_COPY_RECEIPT.json':dumps(copy_receipt),'payload_manifest.json':manifest_raw}
 files={**{n:pin(raw) for n,raw in inline.items()},**selected,**{n:pin(raw) for n,raw in generated.items()}}
 for row in rows:
  check('model:new_source_no_collision:'+row['module'],row['source_path'] not in files)
  files[row['source_path']]={'bytes':row['source_bytes'],'sha256':row['source_sha256'],'git_blob':row['source_git_blob']}
 dependencies={}
 for module in old['old_order']:
  row=old['modules'][module];d={'source_sha256':row['source']['sha256'],'object_sha256':row['object']['sha256'],'source':core(row['source']),'object':core(row['object']),'original_record_in':'provenance/ACCEPTED_OLD57_INPUTS.json','original_record_key':module}
  if row['selected_trace'] is not None: d.update({'trace_sha256':row['selected_trace']['sha256'],'selected_trace':core(row['selected_trace'])})
  dependencies[module]=d
 runtime=context['RUNTIME_AUTHORITY.json']
 control={'schema':'p196-actual20-full22-control-v1','branch':BRANCH,'canonical_commit':CANONICAL,'canonical_directory':CANONICAL_DIRECTORY,'scope':SCOPE,'source_plan':DOCUMENT_PINS['NEW20_FULL22_PLAN.json'],'accepted_inputs':DOCUMENT_PINS['ACCEPTED_OLD57_INPUTS.json'],'root_input_checks':DOCUMENT_PINS['ROOT_INPUT_CHECKS.json'],'current_accepted_api_bindings':DOCUMENT_PINS['CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json'],'payload_manifest':pin(manifest_raw),'files':ordered(files),'modules':rows,'new_order':plan['new_order'],'old_order':old['old_order'],'dependencies':dependencies,'dependency_compilations':0,'dependency_replays':0,'dependency_audits':0,'runtime':runtime['runtime'],'toolchain':runtime['toolchain'],'checker_commit':runtime['checker_commit'],'limits':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'jobs':1},'original_intake':{'preferred':'ONE_ZIP_ARTIFACT','provider_acquisitions_by_controller':0,'console_binary_export':False,'root_exclusive_acquisition':True},'scope_note':"Compile/replay/full-audit only these twenty original targets. Copy exactly Root's accepted old57/119 files. No claim about the unresolved whole196 problem."}
 return control,generated,validation

def review_python(inline):
 sources={n:r.decode() for n,r in inline.items() if n.endswith('.py')};records=[]
 for name,source in sources.items():
  tree=ast.parse(source,filename=name);compile(tree,name,'exec')
  fs=[n for n in ast.walk(tree) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))]
  check('python:AST_compile_only:'+name,True,{'pin':pin(source),'function_count':len(fs)})
  records.append({'path':name,'pin':pin(source),'function_count':len(fs),'execution':'AST/bytecode compilation only; no main call'})
 check('python:eight_current_one_history',set(sources)==CODE_FILES|{'history/physical_four_gate.py'})
 for name in ['frozen_input_binding.py','prepare_actual_paired.py','archive_inventory.py','save_job_outcomes.py']:
  tree=ast.parse(sources[name]);imports=[n.names[0].name for n in ast.walk(tree) if isinstance(n,ast.Import)]
  check('python:data_only_imports:'+name,not set(imports)&{'subprocess','socket','requests','urllib','httpx'})
  check('python:no_native_invocation:'+name,not re.search(r'\.(?:run_stage|system|Popen|execv|spawn|connect)\s*\(',sources[name]))
 helper=sources['successor_gate.py'];gate=sources['actual_paired_gate.py'];baseline=sources['history/physical_four_gate.py']
 run_stage,_=function(helper,'run_stage');parse_axioms,_=function(helper,'parse_axioms');runtime,_=function(helper,'validate_runtime')
 check('native:run_stage2118',len(run_stage.encode())==2118,pin(run_stage))
 start='            records.append(h.run_stage("compile",';end='            axioms = h.parse_axioms'
 native=gate[gate.index(start):gate.index(end)];old_native=baseline[baseline.index(start):baseline.index(end)]
 check('native:686_exact_unchanged',native==old_native and len(native.encode())==686 and pin(native)['sha256']=='dec056f01ee384b23b9482d99a0e701c1c9c555867c828ece36b3295f09798e5',pin(native))
 check('native:three_literal_calls',len(re.findall(r'h\.run_stage\(',gate))==3)
 sequence(gate,['records.append(h.run_stage("compile"','h.require(obj.is_file()','snapshots[str(obj)] = object_hash','records.append(h.run_stage("replay"','records.append(h.run_stage("audit"','axioms = h.parse_axioms','h.require(digest(obj) == object_hash','h.check_snapshots(snapshots)','h.validate_runtime(args, control)\n            result =','h.require(result["native_processes"] == 3','accepted.append(item)'],'native:stage_acceptance_order')
 check('native:exact_compile_replay_audit_commands','[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)]' in native and '[checker, "-v", current]' in native and '[compiler, "-DwarningAsError=true", "-j1", str(audit)]' in native)
 check('native:old_zero_new_loop_only','for index, row in enumerate(rows):' in gate and 'MODULES = control["new_order"]' in gate and 'control["dependency_compilations"] == control["dependency_replays"] == control["dependency_audits"] == 0' in gate)
 check('native:actual_branch_guard','os.environ.get("GITHUB_ACTIONS") == "true"' in gate and 'os.environ.get("GITHUB_REF_NAME") == BRANCH' in gate)
 check('native:runtime_paths','Path("/workspace/scratch/ffba608bf883/native_runtime")' in gate and 'rt / "runtime/toolchain/bin/lean"' in gate and 'rt / "runtime/checker/.lake/build/bin/lean4checker"' in gate)
 check('native:one_thread_affinity','LEAN_NUM_THREADS="1"' in gate and 'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})' in gate)
 check('native:60_stages_22_endpoints','h.NATIVE_PROCESSES == 60' in gate and 'len(MODULES) == 20 and len(endpoints) == len(set(endpoints)) == 22' in gate)
 sequence(gate,['control_raw = binding.ordinary','hashlib.sha256(control_raw).hexdigest() == args.expected_control','binding.members(packet) == set(control["files"])','binding.file_pin(packet / name) == expected','digest(__file__) == control["files"]','binding.read_context(packet)','binding.validate_texts(packet, context)','binding.actual_copy_receipt(packet, context, selected)','binding.prepare_model(packet','binding.dumps(expected_control) == control_raw','output = args.output.absolute()'],'gate:validation_before_staging')
 check('gate:actual_copy_receipt_comparison','generated["evidence/OLD57_COPY_RECEIPT.json"] == binding.dumps(actual_copy)' in gate)
 check('gate:raw_control_preserved','h.install(output / "control.json", control_raw)' in gate and 'snapshots[str(output / "control.json")] = args.expected_control' in gate)
 check('gate:old_and_new_snapshots','snapshots[str(src)] = pin["sha256"]' in gate and 'snapshots[str(dest)] = pin["sha256"]' in gate and 'snapshots[str(obj)] = object_hash' in gate)
 sequence(gate,['if args.prepare_only:','"new_acceptance": False','return 0','h.require(os.environ.get("GITHUB_ACTIONS")'],'gate:preflight_stops_before_runtime')
 check('gate:new_object_absent_twice',gate.count('not source.with_suffix(".olean").exists()')==1 and gate.count('not obj.exists()')==1)
 check('gate:completed_prefix_only','for item in accepted' in gate and 'accepted.append(item)' in gate and '"uncompleted_modules": MODULES[len(accepted):]' in gate)
 check('gate:failure_records_retained','"completed_records": records' in gate and '"accepted_modules": accepted' in gate and '"failed_module": current' in gate and 'Root admission remains separate' in gate)
 check('gate:complete_types_and_axioms','"explicit_type_examples": row["type_examples"]' in gate and '"axioms": axioms' in gate and '"full_type_examples": len(row["type_examples"])' in gate)
 recipes=review_execution_tail(baseline,gate)
 review_data_guards(sources)
 return {'python':records,'run_stage':pin(run_stage),'parse_axioms':pin(parse_axioms),'validate_runtime':pin(runtime),'native_block':pin(native),'execution_tail':recipes,'new_validation_head':pin(gate[:gate.index('    output = args.output.absolute()')]),'native_mains_executed':0}

def review_execution_tail(baseline,gate):
 before=baseline[baseline.index('    output = args.output.absolute()'):];after=gate[gate.index('    output = args.output.absolute()'):]
 recipes=[
 ('    h.require(not output.exists(), "Each attempt needs a fresh output directory")\n','    h.require(not output.exists() and not any(p.is_symlink() for p in [output, *output.parents]),\n              "Each attempt needs a fresh ordinary output directory")\n'),
 ('        h.save(output / "control.json", control)\n','        h.install(output / "control.json", control_raw)\n        snapshots[str(output / "control.json")] = args.expected_control\n'),
 ('                "native_processes": 0, "accepted_modules": [],\n','                "native_processes": 0, "accepted_modules": [], "scope": binding.SCOPE,\n                "old_native_stages": 0, "new_acceptance": False,\n'),
 ('                "original_source_commit": row["original_source_commit"],\n                "original_source_packet_blob": row["source_origin"]["packet_blob"],\n                "independent_source_review_blob": row["source_origin"]["review_blob"],\n                "independent_source_review_blobs": row["source_origin"]["review_blobs"],\n','                "original_source_authority": row["source_origin"],\n                "canonical_source": row["canonical_source"],\n                "source_plan": binding.PLAN_PIN, "accepted_inputs": binding.OLD_PIN,\n'),
 ('        h.require(h.NATIVE_PROCESSES == 9, "Exactly nine new native proof stages required")\n','        h.require(h.NATIVE_PROCESSES == 60, "Exactly sixty new native proof stages required")\n'),
 ('            "status": "THREE_MODULES_SIX_ENDPOINTS_PASS",\n','            "status": "TWENTY_MODULES_TWENTYTWO_ENDPOINTS_PASS",\n'),
 ('            "scope": "Three new reviewed suffix modules, six complete endpoint audits and nine new stages. Exact original Foundation, QNine, Inlet and Root-admitted MirroredNext are copied with zero old native. The original Physical4 four-module/full8 mixed outcome and exact prefix context remain explicit.",\n','            "scope": binding.SCOPE, "old_native_stages": 0,\n            "original_intake": "Root-exclusive one ZIP artifact; no console binary export",\n'),
 ('        print(json.dumps({"status": "THREE_MODULES_SIX_ENDPOINTS_PASS", "native_processes": 9}))\n','        print(json.dumps({"status": "TWENTY_MODULES_TWENTYTWO_ENDPOINTS_PASS", "native_processes": 60}))\n'),
 ('            "scope": "Only separately completed module results retain acceptance",\n','            "scope": "Only separately completed three-stage module results form the completed prefix; Root admission remains separate",\n            "new_order": MODULES, "old_native_stages": 0,\n            "uncompleted_modules": MODULES[len(accepted):],\n')]
 transformed=before;records=[]
 for i,(left,right) in enumerate(recipes):
  check('driver:unique_forward:'+str(i),transformed.count(left)==1)
  records.append({'index':i,'before':left,'after':right,'offset_before':transformed.index(left)});transformed=transformed.replace(left,right,1)
 check('driver:whole_forward_tail',transformed==after)
 for i,(left,right) in reversed(list(enumerate(recipes))):
  check('driver:unique_inverse:'+str(i),transformed.count(right)==1);transformed=transformed.replace(right,left,1)
 check('driver:whole_inverse_tail',transformed==before)
 return {'baseline':pin(before),'current':pin(after),'recipes':records,'exact_inverse':True,'qualification':'The newly authored validation head is separately reviewed; only the inherited execution tail has these nine recipes.'}

def review_data_guards(sources):
 prepare=sources['prepare_actual_paired.py'];binding=sources['frozen_input_binding.py'];archive=sources['archive_inventory.py'];outcomes=sources['save_job_outcomes.py']
 sequence(prepare,['binding.validate_payload(payload, expected_manifest)','binding.read_context(payload)','binding.validate_texts(payload, context)','binding.actual_copy_receipt(payload, context, selected)','binding.prepare_model(payload','binding.pin(raw)["sha256"] == expected_control','output.mkdir(parents=True','for name, expected in manifest["files"].items()','with (output / "control.json").open("xb")','binding.members(output) == set(control["files"])'],'preparer:hash_before_control_install')
 check('preparer:actual_copy_equality','generated["evidence/OLD57_COPY_RECEIPT.json"] == binding.dumps(actual_copy)' in prepare)
 check('preparer:copied_readback_symlink_guard','binding.file_pin(destination) == expected' in prepare and 'not any(p.is_symlink() for p in [destination, *destination.parents])' in prepare)
 check('preparer:failure_preservation','"FAILED_DATA_ONLY_PREPARATION"' in prepare and '"new_acceptance": False' in prepare and 'path.open("xb")' in prepare)
 actual_copy,_=function(binding,'actual_copy_receipt')
 check('adapter:actual_hash_no_descriptor_fallback','observed = {name: file_pin(Path(root) / name) for name in selected}' in actual_copy and 'require(observed == selected' in actual_copy and 'return expected_copy_receipt(context, observed)' in actual_copy)
 check('adapter:component_order','key=lambda name: tuple(relative(name).parts)' in binding)
 check('adapter:strict_membership','members(root) == set(manifest["files"]) | {"payload_manifest.json"}' in binding)
 check('adapter:old_native_zero_no_admission','"old_compilations": 0, "old_replays": 0, "old_audits": 0' in binding and '"new_admission_by_copy_adapter": False' in binding)
 check('archive:all_actual_files_hashed','names = binding.members(root)' in archive and 'binding.file_pin(root / name) for name in sorted(names)' in archive)
 check('archive:partial_and_absent_not_acceptance','"preserved_partial_results": True' in archive and '"new_acceptance": False' in archive and 'A missing path states only current absence' in archive)
 check('archive:seed_excludes_old_bodies','if name.startswith("work/"):' in archive and '"selected_old_binary_read_by_seed": 0' in archive)
 check('archive:no_binary_console_provider','base64' not in archive and 'requests' not in archive and 'subprocess' not in archive)
 check('outcomes:no_secrets_snapshot','GH_TOKEN' not in outcomes and 'GITHUB_TOKEN' not in outcomes and 'dict(os.environ)' not in outcomes)

def review_workflow(inline,workflow_raw,manifest_raw,control_raw):
 workflow=workflow_raw.decode();template=inline['workflow.template.yml'].decode()
 rendered=template.replace('__PAYLOAD_MANIFEST_SHA256__',pin(manifest_raw)['sha256']).replace('__PREPARED_CONTROL_SHA256__',pin(control_raw)['sha256'])
 check('workflow:whole_render',rendered==workflow and '__PAYLOAD_' not in workflow and '__PREPARED_' not in workflow)
 check('workflow:branch_payload_paths',('branches: ['+BRANCH+']') in workflow and DIRECTORY+'/**' in workflow and WORKFLOW_PATH in workflow)
 check('workflow:read_only_permissions','permissions:\n  contents: read\n  actions: read\n' in workflow and 'contents: write' not in workflow)
 check('workflow:bash_pipefail','defaults:\n  run:\n    shell: bash\n' in workflow and workflow.count('run: |')==workflow.count('set -euo pipefail')==5)
 check('workflow:pinned_actions','actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683' in workflow and 'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02' in workflow and 'persist-credentials: false' in workflow)
 check('workflow:single_runtime_artifact',workflow.count('actions/artifacts/')==1 and 'actions/artifacts/17786433755/zip' in workflow)
 check('workflow:unchanged_narrow_runtime_setup','sudo mkdir -p /workspace/scratch/ffba608bf883\n          sudo chown "$USER" /workspace/scratch/ffba608bf883' in workflow and 'chown -R' not in workflow)
 check('workflow:one_native_one_preflight',workflow.count('/actual_paired_gate.py"')==2 and workflow.count('--prepare-only')==1 and '--output "$ACTUAL20_ORIGINAL/run"' in workflow)
 check('workflow:always_preservation',workflow.count('if: always()')==3 and 'include-hidden-files: true' in workflow and 'if-no-files-found: error' in workflow)
 check('workflow:one_zip_no_console_binary',workflow.count('uses: actions/upload-artifact@')==1 and 'base64' not in workflow and 'console_export' not in workflow)
 check('workflow:outer_budgets','timeout-minutes: 360' in workflow and 'timeout-minutes: 300' in workflow and 'cancel-in-progress: false' in workflow)
 sequence(workflow,['--seed --payload','prepare_actual_paired.py','--prepare-only','17786433755/zip','consumer_runtime_hydrate.py','--output "$ACTUAL20_ORIGINAL/run"','save_job_outcomes.py','Inventory all original files','actions/upload-artifact@'],'workflow:stage_preservation_order')

def exercise_data_guards(binding,payload,manifest,manifest_raw,context,rows,selected,validation,sandbox):
 start=len(checks)
 rejection('missing_original_binary',lambda:binding.actual_copy_receipt(payload,context,selected),'Required ordinary file absent')
 rejection('incomplete_production_membership',lambda:binding.validate_payload(payload,pin(manifest_raw)['sha256']),'Strict payload membership differs')
 rejection('wrong_manifest_hash',lambda:binding.validate_payload(payload,'0'*64),'Payload manifest differs')
 changed=copy.deepcopy(manifest);changed['files']['INDEPENDENT_REVIEW.json']=pin(b'{}\n')
 rejection('review_inside_strict_payload',lambda:binding.prepare_model(payload,changed,dumps(changed),context,rows,selected,validation),'Exact controller payload shape differs')
 changed=copy.deepcopy(manifest);changed['scope']['new_native_stages']=3
 rejection('reduced_scope',lambda:binding.prepare_model(payload,changed,dumps(changed),context,rows,selected,validation),'Manifest authority differs')
 changed=copy.deepcopy(context);changed['NEW20_FULL22_PLAN.json']['new_native_stages']=59
 rejection('reduced_root_plan',lambda:binding.validate_texts(payload,changed),'Exact frozen scope differs')
 changed=copy.deepcopy(context['ACCEPTED_OLD57_INPUTS.json'])
 no_trace=next(m for m in changed['old_order'] if changed['modules'][m]['selected_trace'] is None)
 changed['modules'][no_trace]['selected_trace']=core(changed['modules'][no_trace]['object'])
 rejection('sixth_selected_trace',lambda:binding.selected_files(changed),'Exactly 57 source/object pairs and five selected traces required')
 for bad in ['../escape','/absolute','a/../b','a//b','a\\b']:
  rejection('unsafe_path:'+bad,lambda bad=bad:binding.relative(bad),'Unsafe relative path')
 def mutate_file(name,raw,call,message,label):
  path=payload/name;original=path.read_bytes()
  try:
   path.write_bytes(raw);rejection(label,call,message)
  finally:path.write_bytes(original)
 audit_name=rows[0]['audit_path'];audit_raw=(payload/audit_name).read_bytes()
 mutate_file(audit_name,audit_raw+b'\n',lambda:binding.validate_texts(payload,context),'Exact text identity differs','changed_full_audit')
 old_source=next(n for n in selected if n.endswith('.lean'))
 mutate_file(old_source,(payload/old_source).read_bytes()+b'\n',lambda:binding.validate_texts(payload,context),'Exact text identity differs','changed_accepted_source')
 plan_name='provenance/NEW20_FULL22_PLAN.json'
 mutate_file(plan_name,(payload/plan_name).read_bytes()+b'\n',lambda:binding.read_context(payload),'Exact text identity differs','changed_root_plan_bytes')
 binary_name=next(n for n in selected if n.endswith('.olean'));fake=payload/binary_name
 fake.parent.mkdir(parents=True,exist_ok=True)
 try:
  fake.write_bytes(b'NEGATIVE_FIXTURE_NOT_A_LEAN_OBJECT\n')
  rejection('fake_binary_hash_single_member_probe',lambda:binding.actual_copy_receipt(payload,context,{binary_name:selected[binary_name]}),'Actual old copied bytes differ')
 finally:fake.unlink()
 target=sandbox/'plain-fixture';target.write_bytes(b'ordinary data only\n');link=sandbox/'symlink-fixture';link.symlink_to(target)
 rejection('symlink_file',lambda:binding.file_pin(link),'Symlink rejected')
 link.unlink()
 sort_names=['probe/prepare.log','probe/prepare/item','probe/preflight.log','probe/preflight/item']
 python_path_order=[str(p) for p in sorted(Path(n) for n in sort_names)]
 check('ordering:real_Path_vs_adapter',list(binding.ordered_files({n:1 for n in sort_names}))==python_path_order and python_path_order!=sorted(sort_names),python_path_order)
 archive=load_module('actual20_independent_archive',payload/'archive_inventory.py')
 fixture=sandbox/'archive-partial-fixture'
 seeded=archive.seed(payload,fixture,pin(manifest_raw)['sha256'])
 check('archive_fixture:77_real_nonbinary_inputs',seeded['status']=='FROZEN_NONBINARY_INPUTS_PRESERVED' and len(seeded['files'])==77 and seeded['selected_old_binary_read_by_seed']==0 and seeded['native_processes']==0 and seeded['new_acceptance'] is False)
 first=rows[0];partial_name='run/work/'+first['module'].replace('.','/')+'.olean';partial=fixture/partial_name
 partial.parent.mkdir(parents=True,exist_ok=True);partial_raw=b'SYNTHETIC_PARTIAL_FAILURE_BYTES_NO_OBJECT_CREDIT\x00\xff';partial.write_bytes(partial_raw)
 evidence=fixture/('run/modules/00-'+first['module'].rsplit('.',1)[1]+'/evidence/compile.log');evidence.parent.mkdir(parents=True,exist_ok=True);evidence.write_bytes(b'SYNTHETIC_FAILURE_LOG\n')
 summary=archive.inventory(fixture);inventory=json.loads((fixture/'ORIGINAL_FILE_INVENTORY.json').read_bytes())
 check('archive_fixture:partial_bytes_retained',inventory['files'][partial_name]==pin(partial_raw) and partial.read_bytes()==partial_raw)
 check('archive_fixture:all_twenty_presence_sets',len(inventory['expected_new_module_paths'])==20 and all(len(r['paths'])==12 for r in inventory['expected_new_module_paths']))
 check('archive_fixture:failure_not_admitted',inventory['new_acceptance'] is False and inventory['native_processes']==inventory['provider_original_acquisitions']==0 and summary['new_acceptance'] is False)
 check('archive_fixture:unstarted_last_object_absent',inventory['expected_new_module_paths'][-1]['paths']['run/work/'+rows[-1]['module'].replace('.','/')+'.olean']=={'present':False,'pin':None})
 rejection('archive_second_inventory_refused',lambda:archive.inventory(fixture),'Original inventory already exists')
 check('fixtures:all62_real_bodies_still_absent',all(not (payload/n).exists() for n in selected if not n.endswith('.lean')))
 return {'checks':len(checks)-start,'rejection_cases':sum(r['name'].startswith('rejection:') for r in checks[start:]),'positive_actual_copy_test':False,'qualification':'All old62 binary/trace bodies remain absent. Fake and synthetic partial bytes are explicitly negative/archive-preservation fixtures and confer no accepted-object credit. No production preparer/gate main was invoked.'}

def review(proposal_path,input_dir,output_dir):
 p,origin,root_raw,context,inline=root_and_payload(proposal_path,input_dir)
 manifest_raw=p['manifest']['content'].encode();control_raw=p['expected_prepared_control']['content'].encode();workflow_raw=p['workflow']['content'].encode();manifest=json.loads(manifest_raw)
 check('manifest:schema_scope',manifest['schema']=='p196-actual20-strict-payload-v1' and manifest['canonical_commit']==CANONICAL and manifest['scope']==SCOPE)
 with tempfile.TemporaryDirectory(prefix='actual20-data-review-',dir=output_dir) as temp:
  sandbox=Path(temp);payload=sandbox/'incomplete-payload'
  for name,raw in inline.items():
   path=payload/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
  (payload/'payload_manifest.json').write_bytes(manifest_raw)
  selected,sources,graph,old_report,rows,full_types,direct_old,helper=old_and_new(p,origin,root_raw,context,inline,payload)
  api_rows=review_apis(context['CURRENT_ELEVEN_ACCEPTED_API_BINDINGS.json'],context['ACCEPTED_OLD57_INPUTS.json'],sources,direct_old)
  combined={**{n:pin(raw) for n,raw in inline.items()},**selected}
  check('manifest:196_exact_member_pins',manifest['files']==ordered(combined) and list(manifest['files'])==list(ordered(combined)) and len(combined)==196)
  files={**combined,'payload_manifest.json':pin(manifest_raw)};tree_sha,tree_records=git_tree(files)
  check('payload:197_whole_git_tree',tree_sha==p['payload_tree']=='2a610c5449157310354192a9e682878a51cbe67d' and len(files)==197)
  check('payload:31_exact_tree_records',sorted(tree_records,key=lambda x:x['path'])==sorted(p['payload_trees'],key=lambda x:x['path']) and len(tree_records)==31)
  for rec in tree_records: check('payload:tree:'+(rec['path'] or '/'),rec in p['payload_trees'],rec)
  control,generated,validation=independent_model(context,inline,manifest_raw,selected,rows)
  check('control:whole_independent_reconstruction',dumps(control)==control_raw and control==json.loads(control_raw),pin(dumps(control)))
  check('control:219_component_ordered_members',len(control['files'])==219 and list(control['files'])==list(ordered(control['files'])))
  for name,expected in control['files'].items(): check('control:member:'+name,json.loads(control_raw)['files'][name]==expected,expected)
  binding=load_module('frozen_input_binding',payload/'frozen_input_binding.py')
  actual_context=binding.read_context(payload);actual_rows,actual_selected,actual_validation=binding.validate_texts(payload,actual_context)
  check('model:production_source_descriptor_equal',actual_context==context and actual_rows==rows and actual_selected==ordered(selected) and actual_validation==validation)
  actual_control,actual_generated=binding.prepare_model(payload,manifest,manifest_raw,actual_context,actual_rows,actual_selected,actual_validation)
  check('model:production_pure_model_byte_equal',binding.dumps(actual_control)==control_raw and actual_generated==generated)
  semantic=review_python(inline);review_workflow(inline,workflow_raw,manifest_raw,control_raw)
  tests=exercise_data_guards(binding,payload,manifest,manifest_raw,context,rows,ordered(selected),validation,sandbox)
  check('review:helper_native_counter_zero',helper.NATIVE_PROCESSES==0)
  check('review:no_external_action_attempts',not denied_actions)
  construction=p['local_construction']
  check('author:binary_execution_qualification',construction['old_object_or_trace_bodies_read']==construction['old_object_or_trace_bodies_materialized']==construction['native_processes']==construction['provider_original_acquisitions']==construction['candidate_or_ref_actions']==0 and 'No local positive actual-copy receipt' in construction['descriptor_model_qualification'])
  check('author:counts_bound',construction['root_input_files_verified']==128 and construction['inline_files']==77 and construction['immutable_references']==119 and construction['payload_files_including_manifest']==197 and construction['expected_packet_files_excluding_control']==219 and construction['actual_old_source_bodies_used']==57)
 return make_report(p,origin,files,tree_records,control,generated,rows,full_types,old_report,api_rows,semantic,tests,graph)

def make_report(p,origin,files,tree_records,control,generated,rows,full_types,old_report,api_rows,semantic,tests,graph):
 findings=[
  'The exact5899711-byte proposal is the reviewed object. No source, control, manifest or workflow correction was made.',
  'All128 frozen Root input bodies and the separate BUNDLE_ORIGIN body were independently hashed, including57 accepted source texts and every new source/audit/metadata set.',
  'All77 inline payload bodies and119 immutable canonical references reconstruct the exact197-leaf payload tree and31 tree records.',
  'The complete source import graph has exactly20 new plus57 accepted old modules. Each new import is available before its target, and all77 nodes are reachable without a hidden project supplier.',
  'Eleven direct accepted supplier interfaces are bound to the actual current source bodies and Root API records. Original repair/type authority is reused rather than claiming a new proof of those suppliers.',
  'The twenty source and audit bodies are unchanged from the frozen Root inventory. All22 complete type examples are retained, with exact audit render order and exact axiom queries.',
  'The new scope is20 modules,22 full endpoints and60 proof stages. The57 accepted suppliers are copied with zero compilation, replay or audit stages.',
  'The selected old material is exactly57 source/object pairs plus five traces. Nonselection does not claim historical trace absence; the complete Root per-module provenance remains unchanged.',
  'The62 selected old binary/trace bodies are deliberately absent from this local review. The review verifies their existing canonical descriptors and tests rejection, not a positive copied-object result.',
  'The independently built219-file expected layout reproduces the whole1600181-byte control. UTF-8 serialization and actual Python path-component ordering are explicit.',
  'The production preparer must hash all119 actual selected files before generating its copy receipt or installing control.json. It has no descriptor-only fallback.',
  'Both the preparer and driver enforce strict membership, ordinary paths, exact raw manifest/control hashes and exact helper identities. Review metadata is required outside the payload.',
  'The current gate rederives the entire prepared control and compares raw bytes. It also compares the actual old-copy receipt and each generated evidence body.',
  'The inherited execution tail is reconstructed by exactly nine reversible substitutions. The validation head is separately reviewed, not mislabeled as an unchanged old driver.',
  'The exact686-byte native compile/replay/audit block,2118-byte run_stage and whole accepted source-policy/runtime helpers are unchanged.',
  'The actual commands preserve warningAsError, one Lean thread, affinity and8GiB/1200-second per-stage limits. The fixed compiler/checker runtime and receipts are unchanged.',
  'Each new object must be absent before its compile, then remain byte-identical during replay and full audit. Runtime and all input/dependency snapshots are checked again before appending a completed module.',
  'Only a completed three-stage new target enters the reusable prefix. Original old57 and earlier completed new modules are reused without rerunning them; a failed or unstarted target is excluded.',
  'Module receipts preserve full type examples, actual axioms, stage records, source/object hashes and exact current source authority. Root admission remains a separate action.',
  'Preparation, hosted-branch and no-old-native guards precede proof execution. Local review does not invoke either production main, even in prepare-only mode.',
  'The workflow has pinned actions, read-only contents/actions permissions, explicit bash/pipefail, no persisted checkout credentials and the established narrow runtime directory setup.',
  'Only the established runtime artifact is downloaded by this future workflow. There is no provider proof-original acquisition or automatic acceptance/publication step.',
  'One uploaded original ZIP preserves actual source/control/stage/log/object bytes, including partial failures. There is no console binary exporter in this route.',
  'The archive inventory records all current ordinary files and explicit per-target presence. A synthetic partial-failure fixture verifies byte retention without treating those bytes as a valid object.',
  'Missing binaries, fake bytes, altered audits/sources, changed Root plan, reduced scope, an extra selected trace, unsafe paths, symlinks and review-file membership are rejected by data-only checks.',
  'The outer300-minute native-step and360-minute job budgets are scheduling limits, not an extension of the1200-second per-stage caps. Partial completion must still be judged from genuine original evidence.',
  'The Root source and accepted-input inventories are the immutable authority for existing mathematical reviews and original supplier custody. No provider original or old binary was reacquired for this review.',
  'This is an independent inactive-controller verdict. Actual candidate trees, hosted preparation, native outcomes and final acceptance remain Root-owned and are not claimed here.'
 ]
 return {'schema':'p196-independent-actual20-controller-review-v1','status':'PASS_INACTIVE_CONTROLLER_DATA_REVIEW_NATIVE_PENDING','reviewer':'/root/verification_route','controller_author':'/root/support_witness_lean','delegation':{'owner':'/root','scope':'Independent concrete Actual20/full22 controller review','activation_and_original_intake':'Root only'},
  'proposal':PROPOSAL_PIN,'repository':p['repository'],'required_primary_parent':p['required_primary_parent'],'branch':BRANCH,'directory':DIRECTORY,'workflow_path':WORKFLOW_PATH,'scope':SCOPE,
  'payload':{'leaves':197,'tree':p['payload_tree'],'tree_records':tree_records,'files':files,'inline_bodies':77,'canonical_references':119,'old_binary_bodies_read':0},
  'root_input_origin':ORIGIN_PIN,'root_input_inventory':origin['files'],'root_document_pins':DOCUMENT_PINS,
  'source_and_endpoint_table':[{k:v for k,v in r.items() if k not in {'type_examples','audit_header'}} for r in rows],
  'complete_full_endpoint_types':full_types,'accepted_old57':old_report,'current_eleven_accepted_api_bindings':api_rows,'literal_project_import_graph':graph,
  'prepared_control':pin(dumps(control)),'prepared_files':control['files'],'prepared_generated_evidence':{n:pin(raw) for n,raw in generated.items()},'manifest':core(p['manifest']),'workflow':core(p['workflow']),
  'python_and_execution_semantics':semantic,'data_rejection_and_archive_tests':tests,'checks':len(checks),'checks_passed':sum(x['passed'] for x in checks),'results':checks,'findings_count':len(findings),'findings':findings,
  'correction_required':False,'native_acceptance':False,'execution':{'actual_python_data_execution':True,'production_preparer_main':0,'production_gate_main':0,'proof_compiler_checker_replay':0,'old_binary_reads':0,'positive_actual_copy_fixture':False,'provider_original_acquisitions':0,'network_actions':0,'ref_candidate_actions':0},'executed_program':pin(Path(__file__).read_bytes())}

def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--proposal',type=Path,required=True);parser.add_argument('--inputs',type=Path,required=True);parser.add_argument('--output',type=Path,required=True)
 args=parser.parse_args();args.output.mkdir(parents=True,exist_ok=True)
 try: report=review(args.proposal,args.inputs,args.output)
 except Exception as error:
  failure={'schema':'p196-independent-reviewer-harness-failure-v1','error':str(error),'exception':type(error).__name__,'checks_completed':len(checks),'checks':checks,'program':pin(Path(__file__).read_bytes()),'source_or_payload_changed':False,'native':0,'provider_original_acquisitions':0}
  raw=dumps(failure);name='REVIEWER_FAILURE_'+hashlib.sha256(raw).hexdigest()[:12]+'.json';(args.output/name).write_bytes(raw)
  print(json.dumps({'status':'REVIEWER_CHECK_STOPPED','error':str(error),'history':name,'checks':len(checks)}));raise
 report_raw=dumps(report);report_path=args.output/'independent_controller_review.json';report_path.write_bytes(report_raw)
 repro={'schema':'p196-independent-actual20-controller-reproduction-v1','status':'PASS_DATA_ONLY','program':pin(Path(__file__).read_bytes()),'report':pin(report_raw),'proposal':PROPOSAL_PIN,
        'genuine_proposal_transfer':'7b2ab1ad569e39f19dcc2b7cdb599816c6a064d7','root_origin':ORIGIN_PIN,'root_inputs':report['root_input_inventory'],
        'command':['python3','independent_controller_review.py','--proposal','CONTROLLER_PROPOSAL.json','--inputs','root_actual20_frozen_inputs','--output','replayed'],
        'local_original_proposal':'/workspace/scratch/ab208c869d0b/p196-controller-review/ActualPaired20/frozen/CONTROLLER_PROPOSAL.json',
        'local_original_root_inputs':'/workspace/scratch/ab208c869d0b/root_actual20_frozen_inputs',
        'qualification':'Use the128 pinned text inputs plus BUNDLE_ORIGIN and frozen proposal. All119 canonical object/source/trace descriptors are retained; the62 binary/trace bodies are deliberately not read or required for this DATA-only reviewer. The production preparer will require them. Compare the entire deterministic report bytes.',
        'native':0,'provider_original_acquisitions':0,'ref_actions':0}
 (args.output/'REPRODUCTION.json').write_bytes(dumps(repro))
 print(json.dumps({'status':report['status'],'checks':report['checks'],'findings':report['findings_count'],'report':pin(report_raw),'program':report['executed_program'],'reproduction':pin(dumps(repro))}))

if __name__=='__main__': main()

