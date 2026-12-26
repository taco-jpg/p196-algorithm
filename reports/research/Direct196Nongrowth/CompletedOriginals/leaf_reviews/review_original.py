#!/usr/bin/env python3
"""Independent preserved-original evidence review. Only data functions execute."""
import argparse,ast,hashlib,json,re,sys
from pathlib import Path,PurePosixPath
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(v):return {k:v[k] for k in ['bytes','sha256','git_blob']}
def short(v):return {k:v[k] for k in ['bytes','sha256']}
def dumps(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only review blocks '+event)
def review(raw):
 x=json.loads(raw);case=x['case'];cfg=x['config'];files=x['original_files'];blobs=x['text_blobs'];common=x['common'];checks=[]
 def ok(name,value,evidence=None):
  row={'name':name,'passed':bool(value)}
  if evidence is not None:row['evidence']=evidence
  checks.append(row)
  if not value:raise AssertionError(name)
 def body(v):return blobs[v['text_blob']]
 def text(path):return body(files[path])
 def js(path):return json.loads(text(path))
 def authority(name):return json.loads(body(x['authorities'][name]))
 for sha,s in blobs.items():ok('Whole frozen text '+sha,pin(s.encode())['git_blob']==sha)
 for name,v in files.items():
  ok('Safe complete actual original '+name,not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts and '\\' not in name and v['whole_body_actually_read'] is True)
  if 'text_blob' in v:ok('Exact original text '+name,pin(text(name).encode())==core(v))
 for group in [x['authorities'],common,x['dependency_origin_files'],x['prior_attempt_files']]:
  for name,v in group.items():
   ok('Actual whole read '+name,v['whole_body_actually_read'] is True)
   if 'text_blob' in v:ok('Exact authority or copy text '+name,pin(body(v).encode())==core(v))
 act=js('ACTIVATION.json');res=js('RESULT.json');meta=js('ENDPOINTS.json');reuse=js('evidence/dependency-reuse.json');rv=authority('source_review');packet=authority('source_packet');name=act['module'];rel=name.replace('.','/');source=text('work/'+rel+'.lean');audit=text('ImportedAudit.lean');sp=core(files['work/'+rel+'.lean']);ap=core(files['ImportedAudit.lean']);op=core(files['work/'+rel+'.olean']);mp=core(files['ENDPOINTS.json'])
 source_owner={'first_departure':'a5c42e1bdca99c3c9372250eca7fea6b96115bec','three_advance':'b99086c9871ea7c6c5d6d5102ac6c77f638bb258','complete':'60bf89aa4186fa660ee12273962195ce6ba16b3f','three_four_nine':'e61676afcc740d279213cdf9372cf16eb00a5921'}[case]
 counts={'first_departure':(2,5,24),'three_advance':(3,3,20),'complete':(3,10,34),'three_four_nine':(3,4,22)}[case]
 ok('Exact distinct original and source identity',act['source_commit']==res['source_commit']==source_owner and act['output']==x['original_directory'] and res['activation_blob']==files['ACTIVATION.json']['git_blob'] and act['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL')
 ok('One new original scope with zero old native',act['scope']['new_modules']==1 and act['scope']['full_endpoints']==counts[0] and act['scope']['old_modules']==counts[1] and act['scope']['max_native']==3 and act['scope']['old_native']==0 and len(files)==counts[2])
 ok('Actual source audit metadata match activation',core(act['source'])==sp and core(act['audit'])==ap and core(act['endpoints'])==mp)
 ok('Original result current source audit bindings',res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'] and res['full_endpoints']==counts[0] and res['native_processes']==3 and res['old_native']==0 and res['github_run'] is None and res['acceptance_credit']==0)
 ok('Existing independent source authority exact',x['authorities']['source_review']['git_blob']==cfg['review_blob'] and rv['module']==name and rv['source']==sp and rv['audit']==ap)
 review_checks=rv.get('check_count',rv.get('checks_passed'));review_findings=rv.get('finding_count',rv.get('findings_count'))
 success_key='pass' if case=='first_departure' else 'passed'
 ok('Reuse complete independent source verdict',review_checks==len(rv['checks'])==cfg['source_review_checks'] and review_findings==cfg['source_review_findings'] and all(v[success_key] is True for v in rv['checks']))
 ok('Exact independently reviewed complete source packet',core(x['authorities']['source_packet'])==core(rv['packet']))
 pf=packet['files']
 for field,actual in [('source',sp),('audit',ap)]:
  ok('Packet current '+field+' identity',packet[field]==actual if field in packet else any(core(v)==actual for v in pf.values()))
  matches=[v for v in pf.values() if core(v)==actual];ok('Packet literal '+field+' body',len(matches)==1 and pin(matches[0]['content'].encode())==actual and matches[0]['content']==(source if field=='source' else audit))
 matched_meta=[v for v in pf.values() if core(v)==mp];ok('Exact original endpoint metadata packet',len(matched_meta)==1 and matched_meta[0]['content']==text('ENDPOINTS.json'))
 if case=='first_departure':
  ok('Complete original2 endpoint metadata equals source review',meta==rv['complete_public_endpoints'])
  endpoint_rows=[{'name':name+'.'+v['name'],'argument_count':v['arguments'],'argument_names':v['argument_names'],'source_type':v['source_type'],'full_type':v['full_type']} for v in meta]
  for v in endpoint_rows:ok('Literal expanded intended type '+v['name'],v['full_type'] in audit and v['argument_count']==len(v['argument_names']))
 elif case=='complete':
  ok('Complete original3 audit examples equal source review',meta['type_examples']==[v['complete_literal_audit'] for v in rv['endpoints']] and meta['endpoints']==[v['endpoint'] for v in rv['endpoints']])
  endpoint_rows=[{'name':v['endpoint'],'argument_count':v['argument_count'],'source_type':v['complete_public_header'],'audit_example':v['complete_literal_audit']} for v in rv['endpoints']]
  ok('Full audit regenerated exactly from unchanged metadata',audit==meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+v+'\n' for v in meta['endpoints']))
  ok('Historical metadata source slot preserved explicitly',meta['source_sha256']==rv['original_source']['sha256'] and meta['source_sha256']!=sp['sha256'] and rv['source_authority_binding']['current_source']==sp and rv['source_authority_binding']['historical_metadata_source']==rv['original_source'])
 else:
  mrows=meta['endpoints'];rrows=rv['complete_public_types'];endpoint_rows=[]
  ok('Three exact endpoint identities',len(mrows)==len(rrows)==3 and [v['fully_qualified_name'] for v in mrows]==[v['name'] for v in rrows])
  for m,v in zip(mrows,rrows):
   ok('Full type and application literal '+v['name'],m['complete_audit_example']==v['audit_example'] and m['expanded_type'].strip()==v['complete_expanded_type'].strip() and m['argument_count']==v['argument_count']==len(m['argument_names']) and v['audit_example'] in audit)
   endpoint_rows.append({'name':v['name'],'argument_count':v['argument_count'],'argument_names':m['argument_names'],'source_type':v['complete_source_type'],'full_type':v['complete_expanded_type'],'audit_example':v['audit_example']})
 expected_names=[v['name'] for v in endpoint_rows];expected_queries=[v['name'] for v in meta] if case=='first_departure' else expected_names
 ok('All full endpoint examples and exact axiom queries present',len(endpoint_rows)==counts[0] and len(re.findall(r'^example(?:\s|:|$)',audit,re.M))==counts[0] and re.findall(r'^#print axioms (\S+)',audit,re.M)==expected_queries and (case!='first_departure' or 'open '+name+'\n' in audit))
 for v in endpoint_rows:
  ok('Original public theorem still declared '+v['name'],re.search(r'\btheorem\s+'+re.escape(v['name'].split('.')[-1])+r'\b',source) is not None)
 ok('Source and audit strict implicit discipline retained','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit)
 ok('Source actual resource options retained','set_option maxHeartbeats 4000000' in source)
 helper=body(common['helper']);runtime_control=json.loads(body(common['runtime_control']));receipt=json.loads(body(common['runtime_receipt']));manifest=json.loads(body(common['runtime_manifest']));restoration=json.loads(body(common['runtime_restoration']));rt=runtime_control['runtime']
 ok('Exact accepted original stage helper retained',common['helper']['bytes']==29007 and common['helper']['sha256']==act['stage_helper_sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6')
 ok('Exact actual restored accepted runtime binaries',common['compiler']['sha256']==rt['lean_sha256']==receipt['lean_sha256']==manifest['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and common['checker']['sha256']==rt['checker_sha256']==receipt['checker_sha256']==manifest['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
 ok('Actual runtime provenance and manifest bytes exact',common['runtime_receipt']['sha256']==rt['export_receipt_sha256'] and common['runtime_manifest']['sha256']==rt['manifest_sha256']==receipt['manifest_sha256'] and receipt['status']=='PASS_TOOL_EXPORT' and runtime_control['toolchain']==receipt['toolchain']==manifest['toolchain']=='leanprover/lean4:v4.19.0' and runtime_control['checker_commit']==receipt['checker_commit']==manifest['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
 ok('Existing restoration is successful with no rebuild',restoration['status']=='PASS_ALL_RUNTIME_BYTES' and restoration['lean_sha256']==common['compiler']['sha256'] and restoration['checker_sha256']==common['checker']['sha256'] and restoration['runtime_rebuilds']==0 and restoration['proof_processes']==0)
 if case!='first_departure':ok('Original bound local driver pin',core(common['driver'])==core(act['driver']))
 else:ok('FirstDeparture held driver binds original activation SHA',files['ACTIVATION.json']['sha256'] in body(common['driver']))
 driver=body(common['driver']);stage_lists=[n.value for n in ast.walk(ast.parse(driver)) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets)]
 ok('Held original driver explicit local mode and stage order',"'--execute-local'" in driver and len(stage_lists)==1 and isinstance(stage_lists[0],ast.List) and [n.elts[0].value for n in stage_lists[0].elts]==['compile','replay','audit'] and 'h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)' in driver)
 ok('Actual dependency receipt no old native',reuse['old_native']==0 and len(reuse['files'])==2*counts[1]+1 and set(reuse['files'])==set(x['dependency_origin_files']))
 if case!='first_departure':
  planned={v['path']:v for v in act['dependencies']};ok('Exact original dependency path set',set(planned)==set(reuse['files']))
 else:
  planned={}
  for suffix,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:planned['P196/Foundations/LychrelDigitSums'+suffix]={'sha256':act['foundation'][key]}
  for suffix,key in [('.lean','source'),('.olean','object')]:planned['P196/Direct196Nongrowth/OneLowTwoBackBoundary'+suffix]=act['boundary'][key]
  for d in act['additional_dependencies']:
   for suffix,key in [('.lean','source'),('.olean','object')]:planned['P196/Direct196Nongrowth/'+d['name']+suffix]=d[key]
  ok('FirstDeparture complete five-original import plan',set(planned)==set(reuse['files']))
 for path,v in reuse['files'].items():
  current=files['work/'+path];origin=x['dependency_origin_files'][path]
  ok('Actual full old source/object/trace copy '+path,core(current)==core(origin) and short(current)==short(v) and current['sha256']==planned[path]['sha256'],core(current))
  ok('Actual old copy origin and destination '+path,origin['local_path']==v['source'] and current['local_path']==v['destination'])
  if case!='first_departure':ok('Original activation dependency identity '+path,short(current)==short(planned[path]) and v['source']==planned[path]['original_local_path'])
 old_names=sorted(p[:-5].replace('/','.') for p in reuse['files'] if p.endswith('.lean'));ok('Copied old modules have exact source-object pairing',len(old_names)==counts[1] and all(n.replace('.','/')+'.olean' in reuse['files'] for n in old_names))
 edges={}
 for n in sorted(old_names+[name]):edges[n]=[v for v in re.findall(r'^import\s+(\S+)\s*$',text('work/'+n.replace('.','/')+'.lean'),re.M) if v.startswith('P196.')]
 todo=[name];closure=set()
 while todo:
  n=todo.pop()
  if n in closure:continue
  ok('Every actual semantic import copied or current '+n,n in edges);closure.add(n);todo.extend(edges[n])
 restoration_only=sorted(set(old_names)-closure)
 ok('Exact staged work module object set',set(p for p in files if p.startswith('work/') and p.endswith('.olean'))=={'work/'+n.replace('.','/')+'.olean' for n in old_names+[name]})
 compiler=common['compiler']['local_path'];checker=common['checker']['local_path'];work=x['original_directory']+'/work';expected={'compile':[compiler,'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[checker,name],'audit':[compiler,'-DwarningAsError=true','-j1',x['original_directory']+'/ImportedAudit.lean']};stage_rows=[]
 recorded=res['stages'];ok('Exactly three original receipts retained',len(recorded)==3 and {v['stage'] for v in recorded}=={'compile','replay','audit'} and {p for p in files if re.fullmatch(r'evidence/(compile|replay|audit)\.json',p)}=={'evidence/'+v+'.json' for v in expected})
 for stage in ['compile','replay','audit']:
  sr=js('evidence/'+stage+'.json');rp=core(files['evidence/'+stage+'.json']);lp=core(files['evidence/'+stage+'.log']);log=text('evidence/'+stage+'.log')
  ok('Original result and standalone stage agree '+stage,[v for v in recorded if v['stage']==stage]==[sr])
  ok('Actual strict original command '+stage,sr['command']==expected[stage],sr['command'])
  ok('Original stage exit zero and resources unchanged '+stage,sr['exit_code']==0 and sr['status']=='PASS' and 0<sr['seconds']<1200 and sr['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200} and sr['LEAN_NUM_THREADS']=='1' and sr['cwd']==sr['LEAN_PATH']==work)
  ok('Original stage binds exact source audit log and copied dependencies '+stage,sr['source_sha256']==sp['sha256'] and sr['audit_source_sha256']==ap['sha256'] and sr['log_sha256']==lp['sha256'] and sr['dependency_reuse_sha256']==files['evidence/dependency-reuse.json']['sha256'])
  ok('Whole original object exact across all stages '+stage,sr['object_bytes']==op['bytes'] and sr['object_sha256']==op['sha256'] and (stage=='compile' or sr['input_object_sha256']==op['sha256']))
  ok('Actual native log has no error or untrusted axiom '+stage,not re.search(r'\berror:|sorryAx|INTERNAL PANIC|deterministic timeout|maximum recursion',log))
  stage_rows.append({'stage':stage,'receipt':rp,'log':lp,'original_record':sr})
 syntax=ast.parse(helper);selected=[]
 for node in syntax.body:
  if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in {'ALLOWED','AXIOMS'}:selected.append(node)
  elif isinstance(node,ast.FunctionDef) and node.name in {'require','parse_axioms'}:selected.append(node)
 ok('Only four pure parser definitions selected',len(selected)==4)
 ns={'re':re};exec(compile(ast.Module(body=selected,type_ignores=[]),'<exact-original-pure-axiom-parser>','exec'),ns)
 parsed=ns['parse_axioms'](text('evidence/audit.log'),expected_names)
 ok('Same original helper accepts all fully qualified axiom queries',len(parsed)==counts[0] and set(parsed)==set(expected_names) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in parsed.values()),parsed)
 for v in endpoint_rows:v['axioms']=parsed[v['name']]
 interpretation=None
 if case=='three_four_nine':
  original_error=None
  try:ns['parse_axioms'](text('evidence/audit.log'),act['endpoint_names'])
  except ValueError as error:original_error=repr(error)
  ok('Original short expected names reproduce only pure parser failure',res['status']=='FAILED' and res['axioms'] is None and original_error==res['error']=="ValueError('Missing, duplicate, or unexpected imported endpoint audit')" and act['endpoint_names']==[v['name'] for v in meta['endpoints']])
  ir=x['root_name_interpretation'];interpretation=json.loads(body(ir));ok('Exact immutable Root endpoint-name interpretation',pin(body(ir).encode())==core(ir) and ir['git_blob'].startswith('e8e73788') and interpretation['status']=='ACTUAL_THREE_NATIVE_STAGES_PASS_PURE_METADATA_NAME_CORRECTION')
  ok('Interpretation binds unchanged original source audit object result metadata',interpretation['source_commit']==source_owner and interpretation['source']==sp and interpretation['audit']==ap and interpretation['object']==op and interpretation['original_result']==core(files['RESULT.json']) and interpretation['original_activation']==core(files['ACTIVATION.json']) and interpretation['metadata']==mp)
  ok('Root uses exactly original metadata full names and same audit output',interpretation['corrected_expected_names']==expected_names==[v['fully_qualified_name'] for v in meta['endpoints']] and interpretation['original_unqualified_names']==act['endpoint_names'] and interpretation['axioms']==parsed and interpretation['original_stages']==recorded)
  ok('Pure interpretation has zero native and no byte edits',interpretation['native_processes_this_interpretation']==0 and interpretation['original_native_processes']==3 and interpretation['source_audit_object_changes']==0)
 else:ok('Original terminal result is all-three-stage pass',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['axioms']==parsed and act['endpoint_names']==expected_names)
 prior_failure=None
 if case=='three_advance':
  pfail=x['prior_attempt_files'];oldres=json.loads(body(pfail['RESULT.json']));oldcompile=json.loads(body(pfail['evidence/compile.json']));oldlog=body(pfail['evidence/compile.log'])
  ok('Original first failed ThreeAdvance attempt preserved',oldres['status']=='FAILED' and oldres['native_processes']==1 and oldres['old_native']==0 and oldres['acceptance_credit']==0 and oldres['activation_blob']==act['prior_failure']['activation'] and len(oldres['stages'])==1 and oldres['stages'][0]==oldcompile and oldcompile['exit_code']==1)
  ok('Original four-error log bound without replay',pfail['evidence/compile.log']['sha256']==act['prior_failure']['compile_log_sha256']==oldcompile['log_sha256'] and oldlog.count('error:')==4 and 'evidence/replay.json' not in pfail and 'evidence/audit.json' not in pfail and 'work/'+rel+'.olean' not in pfail)
  ok('V2 full audit is the exact original full audit',core(pfail['ImportedAudit.lean'])==ap and oldres['audit_sha256']==ap['sha256'])
  prior_failure={'original_result':oldres,'original_compile':oldcompile,'raw_log':oldlog,'files':{k:core(v) for k,v in pfail.items()},'source_review':rv['original_failure']}
 if case=='complete':
  prior_failure={}
  for fn,role in [('compile.json','compile_receipt'),('compile.log','compile_log')]:
   v=pf['original_failure/evidence/'+fn];ok('Exact prior failed Complete '+fn,pin(v['content'].encode())==core(v)==rv['original_failure'][role]);prior_failure[fn]={'pin':core(v),'content':v['content']}
  v=pf['original_failure/result.json'];ok('Exact failed original sixth result retained',pin(v['content'].encode())==core(v)==rv['original_failure']['result']);prior_failure['result.json']={'pin':core(v),'content':v['content']}
  oldr=json.loads(v['content']);ok('Prior sixth no success or object credit',oldr['status']=='FAILED' and oldr['completed_records']==[] and oldr['native_processes_total']==16)
  prefix=authority('research_cache/six_r1_prefix5_review/REVIEW.json');ok('Original five copied suppliers match completed independent prefix review',prefix['check_count']==2042 and prefix['scope']['completed_original_modules']==5 and all(v['passed'] for v in prefix['checks']))
  for dep in prefix['modules']:
   for suffix,key in [('.lean','source'),('.olean','object')]:ok('Actual copied original prefix supplier '+dep['module']+suffix,core(files['work/'+dep['module'].replace('.','/')+suffix])==dep[key])
 ok('Collector limits and actual binary reads honest',x['collector']['actual_original_objects_and_old_origins_read_whole'] is True and x['collector']['actual_runtime_binaries_read_whole'] is True and all(x['collector'][k]==0 for k in ['new_native_processes','old_native_processes','provider_original_acquisitions','ref_actions','binary_publications']))
 findings=[
  'This independent original review binds one existing local attempt; final Root admission is separate and this review grants no acceptance credit.',
  'Every original local file was read whole, including the new object. Every copied old source/object/trace origin and destination was read and hashed independently.',
  'The full source specification and mathematical review are reused by exact raw identity; no theorem is re-proved and no native stage is repeated.',
  'All complete public endpoint types, literal expanded imported audits and exact original axiom queries agree with the independent source authority.',
  'The original compile, same-object checker replay and full imported audit all have exit code0 with the same whole object hash and byte count.',
  'The exact compiler command retains warningAsError=true and -j1. The local replay uses the checker and module without the hosted -v flag.',
  'Every original receipt binds the exact source,audit,log and dependency-copy receipt, LEAN_PATH,one thread and8GiB/1200s CPU/1200s wall limits.',
  'Source-local autoImplicit=false is preserved; it is not separately asserted to appear in argv. The audit resource-option text is preserved exactly as reviewed.',
  'The accepted Runtime36 compiler/checker binaries and original runtime receipt/manifest were actually read whole and match the unchanged accepted provenance.',
  'Only the original helper pure parse_axioms and its require/constants execute in this data review. Its native run_stage or complete module is never imported or called.',
  'All original dependency snapshots and their historical pending-admission prose are preserved. Later original evidence and final Root admissions do not rewrite those old records.',
  'The complete old-copy scope is distinguished from the transitive semantic import closure. Any restoration-only copied module is listed explicitly.',
  'The original result and activation are preserved byte-for-byte, including local github_run=null and acceptance_credit=0.',
  'Standard axiom subsets are checked exactly; Classical.choice is not required when the audited theorem uses only propext andQuot.sound.',
  'All object Git identities in this independent report are computed from actual local original bytes. No object publication,provider original acquisition or ref action occurs here.'
 ]
 if case=='first_departure':findings.extend([
  'FirstDeparture has two full endpoints at18 and20 arguments; three refers to its native stages, not endpoint count.',
  'Its original RESULT serializes stages alphabetically as audit,compile,replay. The retained driver executes compile,replay,audit; each standalone record and same-object binding is exact.',
  'The original FirstDeparture driver does not carry a driver self-pin in ACTIVATION. Its held body binds the exact activation SHA; no stronger historical self-pin is claimed.',
  'The copied Eight andOdd originals were pending independent admission in the original activation. Their completed393-check original review is retained as a distinct later authority.'
 ])
 elif case=='three_advance':findings.extend([
  'The actual V1 compile-only failure retains all four errors, no object/replay/audit and zero acceptance; V2 original success does not overwrite it.',
  'The current V2 source is bound to the genuine347+22 source review, with all three full audits unchanged from V1.'
 ])
 elif case=='complete':findings.extend([
  'The source repair current63ade identity is bound by activation and112+12 delta review; ENDPOINTS intentionally retains its historical5bb977 source field.',
  'The failed sixth hosted original log,receipt and result remain exact; the separately executed repaired local attempt alone supplies this new success.',
  'All original five successful supplier objects match the separate2042-check prefix review. Final Root admission of suppliers remains a separate operation.',
  'The copied ZeroNineBoundary supplier is restoration-only for this target; staged old10 does not falsely imply ten semantic direct imports.'
 ])
 else:findings.extend([
  'All three actual ThreeFourNine native stages passed. The original FAILED result is preserved because the later pure parser was given short endpoint names.',
  'Replaying the same unchanged parser on those original short names reproduces the exact original ValueError, without native execution.',
  'Using only the already-frozen metadata fully_qualified_name values parses the SAME original audit log successfully; no source,audit,object,log or native record changes.',
  'The separate genuine Root name interpretation e8e73788 binds every original identity and records native_processes_this_interpretation=0.'
 ])
 return {'schema':'p196-independent-local-leaf-original-review-v1','case':case,'status':'PASS_ORIGINAL_EVIDENCE_WITH_PURE_NAME_INTERPRETATION_ROOT_ADMISSION_REQUIRED' if interpretation else 'PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_AUDIT_ROOT_ADMISSION_REQUIRED','reviewer':'verification_route','input':pin(raw),'source_owner_commit':source_owner,'source_authority':core(x['authorities']['source_review']),'source_authority_checks':review_checks,'source_authority_findings':review_findings,'source_packet':core(x['authorities']['source_packet']),'module':name,'source':sp,'audit':ap,'metadata':mp,'object':op,'original_activation':{'pin':core(files['ACTIVATION.json']),'value':act},'original_result':{'pin':core(files['RESULT.json']),'value':res},'original_directory':x['original_directory'],'original_files':{k:core(v) for k,v in files.items()},'complete_public_endpoints':endpoint_rows,'stages':stage_rows,'axioms':parsed,'old_copy_receipt':{'pin':core(files['evidence/dependency-reuse.json']),'value':reuse},'old_origin_whole_read_pins':{k:core(v) for k,v in x['dependency_origin_files'].items()},'scope':{'new_modules':1,'full_endpoints':counts[0],'original_native_stages':3,'copied_old_modules':counts[1],'copied_old_files':len(reuse['files']),'old_native_stages':0,'staged_closure':counts[1]+1,'semantic_closure':len(closure),'semantic_old_modules':sorted(closure-{name}),'restoration_only_modules':restoration_only},'literal_import_edges':edges,'runtime':{'pins':{k:core(common[k]) for k in ['compiler','checker','runtime_receipt','runtime_manifest','runtime_restoration','runtime_control','helper','driver']},'accepted_runtime':rt,'toolchain':runtime_control['toolchain'],'checker_commit':runtime_control['checker_commit']},'prior_failure':prior_failure,'root_name_interpretation':{'pin':core(x['root_name_interpretation']),'value':interpretation} if interpretation else None,'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'execution':{'python_data_only':True,'new_native_processes':0,'old_native_processes':0,'provider_original_acquisitions':0,'binary_publications':0,'ref_actions':0,'root_final_admission_required':True}}
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--input',required=True);parser.add_argument('--output',required=True);a=parser.parse_args();sys.addaudithook(guard);raw=Path(a.input).read_bytes();result=review(raw);out=dumps(result);Path(a.output).write_bytes(out);print(json.dumps({'case':result['case'],'status':result['status'],'checks':result['check_count'],'findings':result['finding_count'],'report':pin(out)},sort_keys=True))
if __name__=='__main__':main()
