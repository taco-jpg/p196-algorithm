from pathlib import Path
import json,hashlib,base64,re,ast,sys
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def review(I,raw):
 checks=[]
 def ck(name,ok,evidence=None):
  if not ok:raise AssertionError(name+' '+repr(evidence))
  checks.append({'name':name,'passed':True,'evidence':evidence})
 def eq(name,a,b):ck(name,a==b,{'actual':a,'expected':b})
 def p3(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
 eq('Complete input',pin(raw),{'bytes':1489374,'sha256':'8ea99bd846de6b5c72d73c27b0dc810147a676f08ac69e2cd1f8f1939f0d8f8b','git_blob':'6a8d23f79cfd5b358fccbfb9add50872d243adff'})
 F=I['files'];C=I['contexts'];D=I['original_directory'];W=D+'/work'
 M='P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom';rel=M.replace('.','/')
 for path,v in F.items():
  ck('Safe original path '+path,not path.startswith('/') and '..' not in path.split('/'))
  if 'content' in v:eq('Whole original text '+path,pin(v['content']),p3(v))
  elif 'base64' in v:eq('Whole original object '+path,pin(base64.b64decode(v['base64'],validate=True)),p3(v))
  else:ck('Recorded local binary read '+path,v.get('binary') is True and v.get('whole_local_body_read') is True)
 for key,v in C.items():eq('Whole context '+key,pin(v['content']),p3(v))
 eq('Complete original inventory',len(F),18)
 a=json.loads(F['ACTIVATION.json']['content']);r=json.loads(F['RESULT.json']['content']);meta=json.loads(F['ENDPOINTS.json']['content'])
 s=F['work/'+rel+'.lean']['content'];audit=F['ImportedAudit.lean']['content'];obj=F['work/'+rel+'.olean']
 sr=json.loads(C['source_review']['content']);mr=next(x for x in sr['modules'] if x['module']==M)
 packet=json.loads(C['source_packet']['content']);prior=json.loads(C['growing17_root_admission']['content'])
 ctrl=json.loads(C['runtime_control']['content']);receipt=json.loads(C['runtime_receipt']['content']);reuse=json.loads(F['evidence/dependency-reuse.json']['content'])
 eq('Independent source-review authority',C['source_review']['git_blob'],'73ee9a24ce669447c0d35c33840c16fe9877e0df')
 eq('Completed source review',[sr['status'],sr['passed'],sr['findings_count']],['PASS_SOURCE_API_MATHEMATICS',315,23])
 eq('Original source exactly reviewed',pin(s),mr['source']);eq('Original audit exactly reviewed',pin(audit),mr['audit'])
 eq('Original raw metadata exactly reviewed',p3(F['ENDPOINTS.json']),mr['metadata'])
 eq('Current corrected source identity',pin(s)['git_blob'],'6f9d24955ae99dfd1bd344a0efd4ce74a10a1f57')
 eq('Literal audit identity',pin(audit)['git_blob'],'cdc106be25e558dbfd56f8a10816b28605bb7897')
 eq('Activation identity',F['ACTIVATION.json']['git_blob'],'73963e32fb354464a8ba30b5ced609a7d8cf74c9')
 eq('Authorized fresh local original',a['status'],'AUTHORIZED_SINGLE_LOCAL_ORIGINAL')
 eq('Activation module',a['module'],M);eq('Published source owner',a['source_commit'],'2e1ac1c7c05611526209d021a2a519afbc022f93')
 eq('Fresh output',a['output'],D)
 eq('Exact native scope',a['scope'],{'new_modules':1,'full_endpoints':2,'max_native':3,'old_modules':2,'old_native':0,'closure':3})
 for key,value in [('source',pin(s)),('audit',pin(audit)),('endpoints',p3(F['ENDPOINTS.json'])),('source_packet',p3(C['source_packet']))]:eq('Activation bound '+key,p3(a[key]),value)
 eq('Activation review pointer',a['review'],C['source_review']['git_blob'])
 eq('Portable source descriptor',packet['source'],pin(s));eq('Portable audit descriptor',packet['audit'],pin(audit))
 eq('Portable complete scope',[packet['full_endpoint_count'],packet['argument_counts']],[2,[14,13]])
 names=[e['fully_qualified_name'] for e in meta['endpoints']]
 eq('Full names',names,[M+'.growing_eleven_seventeen_zero_predecessor',M+'.growing_seventeen_zero_retained_prefix_room'])
 eq('Full arities',[e['argument_count'] for e in meta['endpoints']],[14,13])
 eq('Activation full name order',a['endpoint_names'],names)
 for ep,rp in zip(meta['endpoints'],mr['endpoints']):
  n=ep['name'];eq('Full reviewed public header '+n,ep['complete_public_header'],rp['complete_public_header'])
  ck('Complete declaration present '+n,ep['complete_public_header']+' := by' in s)
  eq('Complete imported example '+n,ep['complete_literal_audit'],rp['complete_literal_audit'])
  eq('Single complete example '+n,audit.count(ep['complete_literal_audit']),1)
  eq('Single qualified axiom query '+n,audit.count('#print axioms '+ep['fully_qualified_name']+'\n'),1)
 eq('Exactly two full examples',len(re.findall(r'^example\b',audit,re.M)),2)
 eq('Audit imports only current module',re.findall(r'^import\s+([^\n]+)',audit,re.M),[M])
 eq('Source literal import',re.findall(r'^import\s+([^\n]+)',s,re.M),['P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor'])
 ck('No admission command',not re.search(r'\b(sorry|admit|native_decide)\b|^axiom\s|^unsafe\s',s,re.M))
 eq('Original result status',r['status'],'PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION')
 eq('Original identity',[r['module'],r['source_commit'],r['activation_blob']],[M,a['source_commit'],F['ACTIVATION.json']['git_blob']])
 eq('Original input pins',[r['source_sha256'],r['audit_sha256']],[pin(s)['sha256'],pin(audit)['sha256']])
 eq('Original process scope',[r['native_processes'],r['old_native'],r['full_endpoints']],[3,0,2])
 eq('No preexisting acceptance credit',r['acceptance_credit'],0);eq('No fabricated GitHub identity',r['github_run'],None);eq('No original error',r['error'],None)
 eq('Actual object full identity',p3(obj),{'bytes':628200,'sha256':'c949fc864e962236011eb199bdbe38a2a125e1124a3215aa739c410d2744600f','git_blob':'f01cda3bf64361c8746226501110b2b4ecce3fd1'})
 eq('Original stage order',[x['stage'] for x in r['stages']],['compile','replay','audit'])
 limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200}
 cmds={'compile':[a['compiler'],'-DwarningAsError=true','-j1','-o',W+'/'+rel+'.olean',W+'/'+rel+'.lean'],'replay':[a['checker'],M],'audit':[a['compiler'],'-DwarningAsError=true','-j1',D+'/ImportedAudit.lean']}
 for stage,row in zip(['compile','replay','audit'],r['stages']):
  saved=json.loads(F['evidence/'+stage+'.json']['content']);log=F['evidence/'+stage+'.log']['content']
  eq(stage+' actual saved receipt',saved,row);eq(stage+' success',[row['status'],row['exit_code']],['PASS',0])
  eq(stage+' exact invocation',row['command'],cmds[stage]);eq(stage+' unchanged caps',row['limits'],limits)
  eq(stage+' thread/path/cwd',[row['LEAN_NUM_THREADS'],row['LEAN_PATH'],row['cwd']],['1',W,W])
  eq(stage+' source SHA',row['source_sha256'],pin(s)['sha256']);eq(stage+' audit SHA',row['audit_source_sha256'],pin(audit)['sha256'])
  eq(stage+' copy receipt SHA',row['dependency_reuse_sha256'],F['evidence/dependency-reuse.json']['sha256'])
  eq(stage+' exact raw log',row['log_sha256'],pin(log)['sha256'])
  eq(stage+' same actual object',[row['object_bytes'],row['object_sha256']],[obj['bytes'],obj['sha256']])
  if stage!='compile':eq(stage+' same input object',row['input_object_sha256'],obj['sha256'])
  ck(stage+' bounded duration',0<=row['seconds']<1200,row['seconds'])
 eq('Official successful replay empty log',F['evidence/replay.log']['content'],'')
 parsed={}
 for stage in ['compile','audit']:
  log=F['evidence/'+stage+'.log']['content'];matches=list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S))
  eq(stage+' complete result count',len(matches),2)
  eq(stage+' no extra diagnostics',re.sub(r"'([^']+)' depends on axioms: \[([^\]]*)\]",'',log,flags=re.S).strip(),'')
  mp={m.group(1):[x.strip() for x in m.group(2).split(',') if x.strip()] for m in matches}
  eq(stage+' full endpoint keys',list(mp),names)
  for n in names:eq(stage+' standard axioms '+n,mp[n],['propext','Classical.choice','Quot.sound'])
  parsed[stage]=mp
 eq('Parsed audit equals original result',r['axioms'],parsed['audit']);eq('Both exact axiom maps',parsed['compile'],parsed['audit'])
 eq('Copy-only old native count',reuse['old_native'],0);eq('Exactly five old copied files',len(a['dependencies']),5)
 eq('Activation/receipt exact paths',sorted(reuse['files']),sorted(x['path'] for x in a['dependencies']))
 eq('Exactly two copied old modules',sum(x['path'].endswith('.olean') for x in a['dependencies']),2)
 eq('Complete actual copy observations',len(I['copy_observations']),5)
 obs={x['path']:x for x in I['copy_observations']}
 for d in a['dependencies']:
  path=d['path'];v=F['work/'+path];rp=reuse['files'][path];o=obs[path]
  eq('Installed dependency '+path,p3(v),p3(d));eq('Copy receipt '+path,[rp['bytes'],rp['sha256']],[d['bytes'],d['sha256']])
  eq('Copy original location '+path,rp['source'],d['original_local_path']);eq('Copy destination '+path,rp['destination'],W+'/'+path)
  eq('Whole origin pin '+path,o['origin_pin'],p3(d));eq('Whole destination pin '+path,o['destination_pin'],p3(d))
  ck('Both actual local bodies read '+path,o['both_whole_local_bodies_read'] is True)
 oldM='P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor';oldRel=oldM.replace('.','/')
 eq('Genuine prior Root admission',C['growing17_root_admission']['git_blob'],'5c09a8568f4118f79d39400732e667e5f93070d0')
 eq('Prior Growing17 status',prior['status'],'ADMITTED');eq('Prior Growing17 module',prior['module'],oldM)
 eq('Exact admitted R2 source',F['work/'+oldRel+'.lean']['sha256'],prior['original_result']['source_sha256'])
 for st in prior['original_result']['stages']:eq('Exact admitted old object '+st['stage'],F['work/'+oldRel+'.olean']['sha256'],st['object_sha256'])
 for suf,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:eq('Exact Foundation accepted '+suf,F['work/P196/Foundations/LychrelDigitSums'+suf]['sha256'],ctrl['dependencies']['P196.Foundations.LychrelDigitSums'][key])
 eq('Exact inherited import closure',re.findall(r'^import\s+([^\n]+)',F['work/'+oldRel+'.lean']['content'],re.M),['P196.Foundations.LychrelDigitSums'])
 eq('Immutable original driver',C['driver']['git_blob'],'c67f92f0f24640dec5431268f8af2211831bee20')
 eq('Immutable stage helper',C['stage_helper']['git_blob'],'1168180f307e7f4dd05e81a8a07198923e75fbac')
 eq('Activation helper guard',a['stage_helper_sha256'],C['stage_helper']['sha256'])
 eq('Pinned runtime control',C['runtime_control']['git_blob'],'7fc407c66850c87e064884a8818a0335fde26683')
 eq('Pinned runtime receipt',C['runtime_receipt']['git_blob'],'13592f0885bd0afe5524be26c412609a3f6720bc')
 for key in ['compiler','checker','runtime_manifest']:
  v=I['runtime_observations'][key];ck('Whole runtime local read '+key,v['whole_local_body_read'])
  field={'compiler':'lean_sha256','checker':'checker_sha256','runtime_manifest':'manifest_sha256'}[key]
  eq('Tool/manifest receipt binding '+key,v['sha256'],receipt[field]);eq('Tool/manifest control binding '+key,v['sha256'],ctrl['runtime'][field])
 eq('Exact runtime receipt SHA',C['runtime_receipt']['sha256'],ctrl['runtime']['export_receipt_sha256'])
 eq('Official checker commit',receipt['checker_commit'],'e11f65c651edd58d68ba260015d2bfde5102cd7f');eq('Exact toolchain',receipt['toolchain'],'leanprover/lean4:v4.19.0')
 driver=C['driver']['content'];ast.parse(driver)
 for name,frag in [
 ('Explicit local activation',"p.add_argument('--execute-local',action='store_true',required=True)"),
 ('Fresh original directory',"assert not output.exists()"),
 ('Exact runtime caps',"h.LIMITS==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)"),
 ('Only fixed stage loop',"for stage,command in stages:h.run_stage(stage,command,work,args,env,source,obj,audit,snapshots)"),
 ('Immutable final snapshots',"h.check_snapshots(snapshots);h.validate_runtime(args,control)"),
 ('Complete endpoint axiom parser',"axioms=h.parse_axioms((output/'evidence/audit.log').read_text(),names)"),
 ('Original result preservation',"h.save(output/'RESULT.json',result)")]:ck(name,frag in driver)
 eq('Runtime validated before and after',driver.count('h.validate_runtime(args,control)'),2)
 eq('Reviewer executed no native',I['collection_scope']['native_executions'],0);eq('No provider acquisition',I['collection_scope']['provider_original_acquisitions'],0);eq('No ref mutation',I['collection_scope']['ref_mutations'],0)
 findings=[
 'Exactly one new module completed compile, official same-object replay, and both complete imported endpoint audits. Final Root admission remains separate.',
 'The exact corrected6f9d source, cdc106 audit, full14/13 headers, and current metadata match the independent315+23 source review.',
 'The full628200-byte original object is included as base64 and independently rehashed; no binary is reconstructed or fabricated.',
 'All three receipts bind the same source, audit, dependency-reuse receipt, and target object. Replay and audit use that same input object.',
 'Compile and audit logs parse completely to both fully qualified endpoints and the standard propext/Classical.choice/Quot.sound axiom set.',
 'The empty replay log is retained exactly; success comes from the official replay receipt with exit0, not from empty text alone.',
 'Only accepted Foundation and Growing17 R2 files are copied. All five actual origin/destination file bodies were read and match immutable descriptors.',
 'Growing17 reuse is bound to the genuine5c09 Root admission and its exact R2 original object; earlier failed repairs are not reused.',
 'Foundation source, object, and selected trace match the existing accepted runtime-control descriptors.',
 'The exact immutable driver/helper and genuine runtime control/receipt are preserved. Actual compiler/checker/manifest hashes match them.',
 'Every original stage retains8GiB,1200 CPU seconds,1200 wall seconds, and one Lean thread.',
 'The explicit local activation retains a genuine published source owner and fresh output; it does not fabricate a GitHub run identity.',
 'Read-only collection examined existing local originals only. The reviewer did not execute any native stage, fetch provider originals, or mutate refs.',
 'This proposed admission is limited to the full2 core. The actual16 consumer requires its own subsequent original and independent review.',
 'A whole-stdout collection transport was truncated by the tool cap; three bounded local text reads reconstructed the complete pinned input exactly, without altering any evidence.'
 ]
 return {'schema':'p196-prefix-room-core-independent-original-review-v1','status':'PASS_PROPOSED_SCOPED_ORIGINAL_ADMISSION','reviewer':'support_witness_lean','passed':len(checks),'failed':0,'findings_count':len(findings),'checks':checks,'findings':[{'id':j+1,'text':x} for j,x in enumerate(findings)],'module':M,'source_commit':a['source_commit'],'activation':p3(F['ACTIVATION.json']),'result':p3(F['RESULT.json']),'source':pin(s),'audit':pin(audit),'metadata':p3(F['ENDPOINTS.json']),'object':dict(p3(obj),original_local_path=W+'/'+rel+'.olean',whole_original_local_read=True,git_identity_is_computed_not_a_publication_claim=True),'scope':a['scope'],'full_endpoint_table':meta['endpoints'],'original_stage_table':r['stages'],'axioms':parsed['audit'],'dependencies':a['dependencies'],'copy_observations':I['copy_observations'],'source_review':p3(C['source_review']),'source_review_reproduction':p3(C['source_review_reproduction']),'growing17_admission':p3(C['growing17_root_admission']),'runtime_observations':I['runtime_observations'],'original_inventory':{p:p3(v) for p,v in F.items()},'qualification':'Independent existing-original review proposes core full2 admission only. Root owns final acceptance. Actual16 is excluded.','execution':{'reviewer_native':0,'provider_original_acquisitions':0,'ref_mutations':0,'read_existing_local_original':True,'complete_target_object_checked':True,'accepted_dependency_bodies_locally_hashed':True}}
if __name__=='__main__':
 D=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent
 raw=(D/'INPUTS.json').read_text();result=review(json.loads(raw),raw);out=json.dumps(result,indent=2,ensure_ascii=False)+'\n'
 (D/'REVIEW.json').write_text(out);print(json.dumps({'status':result['status'],'passed':result['passed'],'findings':result['findings_count'],'report':pin(out),'object':result['object']}))
