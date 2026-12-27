#!/usr/bin/env python3
"""Independent DATA-only review of the exact U12 R3-to-R4 compiler repair."""
import difflib,hashlib,json,re,sys
from pathlib import Path
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected'
SP='work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTwelveImmediateSelected.lean'
NAMES=['physical_after_twelve_covered_point','physical_twelve_alias_selected_exit']
REVIEWER_HISTORY=json.loads("{\"schema\":\"p196-twelve-r4-reviewer-harness-history-v1\",\"v0\":{\"bytes\":16494,\"sha256\":\"099029acbaba4319a7c33242ca65aa02095f244ad27b4653e3945d35fdbfc7e3\",\"git_blob\":\"9058dd50257e66020851ff97f378e4fc18a787ce\"},\"actual_execution\":{\"exit_code\":1,\"failed_assertion\":\"Actual attempted metadata exact\",\"report_written\":false},\"finding\":\"The current local R3 original ENDPOINTS document must be checked against its own exact activation and current source. The historical supplied metadata is retained as separate source-review context.\",\"source_mutation\":false,\"native_executions\":0,\"resolution\":\"The actual R3 original metadata differs from the historical R2 file only in status and the current source pin. The checker now verifies that exact two-field projection and the actual activation-bound current metadata; all endpoint/type/audit fields stay equal.\"}")
EXPECTED={
 'packet':(26743,'a31c2337c7ca6c4df3b5009b281bbf0e2117102e66b792f488d142afe19ed957','740cb78dca2d9e0e434f3efa215c05135cc0fa71'),
 'old':(13683,'1a3c0aa0ac29ce9549622fae0c0b080fe7c1eb3dc74bb7ef1e171ffe241c5c40','97a04d6ad0bd4d07db9262a484ff7bfe640344a6'),
 'new':(13673,'3dc60d863610dd967ebc363ca369587d3a9338973a968068d3c19781fcff53a1','dff23fc31b1e34d423a3513909b320459fd6ae2a'),
 'audit':(4840,'43af1fe3fc39c52d15dd1d9eef6e35733962697edb144459c44e98af85976d3b','1e43b12a5715e1aa201eb0e046539c15429a08d7')}
EDITS=[{'before':'(hub : 0=(x+eta)/10)','after':'(_hub : 0=(x+eta)/10)'},{'before':'    rw [hENine,hELowQ]\n    decide\n','after':'    rw [hENine,hELowQ]\n'}]
def pin(value):
 raw=value.encode() if isinstance(value,str) else value
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def header(source,name):
 start=source.index('theorem '+name+'\n')+len('theorem '+name+'\n')
 return source[start:source.index(' := by\n',start)].strip()
def binders(text):
 names=[];i=0
 while i<len(text):
  while i<len(text) and text[i].isspace():i+=1
  if i==len(text) or text[i] not in '({[':break
  opening=text[i];closing={'(':')','{':'}','[':']'}[opening];start=i+1;depth=1;i+=1
  while depth:
   if text[i]==opening:depth+=1
   elif text[i]==closing:depth-=1
   i+=1
  names+=text[start:i-1].split(':',1)[0].split()
 return names
def declarations(source):
 ms=list(re.finditer(r'^(?:(private) )?(def|theorem) ([A-Za-z0-9_]+)\b',source,re.M));out={}
 for i,m in enumerate(ms):
  end=ms[i+1].start() if i+1<len(ms) else source.index('\n#print axioms',m.start())
  out[m.group(3)]=dict(private=bool(m.group(1)),kind=m.group(2),body=source[m.start():end])
 return out
def review(I,input_raw,program_raw):
 checks=[]
 def C(ok,name,evidence=None):
  if not ok:raise AssertionError(name)
  row=dict(name=name,passed=True)
  if evidence is not None:row['evidence']=evidence
  checks.append(row)
 def identity(body,expected,name):
  got=pin(body)
  for key in ('bytes','sha256','git_blob'):C(got[key]==expected[key],name+' '+key,got[key])
  return got
 for key in ('packet','baseline_source','metadata','source_policy'):identity(I[key]['content'],I[key],key+' input')
 for key,row in I['reviews'].items():identity(row['content'],row,'review '+key)
 P=json.loads(I['packet']['content']);old=I['baseline_source']['content'];new=P['source_text'];audit=P['audit_text']
 for key,body in [('packet',I['packet']['content']),('old',old),('new',new),('audit',audit)]:
  identity(body,dict(zip(('bytes','sha256','git_blob'),EXPECTED[key])),'Exact '+key)
 C(P['baseline_source']==pin(old),'Packet baseline source')
 C(P['source']=={k:pin(new)[k] for k in ('bytes','sha256')},'Packet repaired source descriptor')
 C(P['audit']==pin(audit),'Packet audit descriptor')
 C(P['edits']==EDITS,'Exactly the two requested edits')
 C(P['native_processes']==0 and P['status']=='SOURCE_ONLY_PENDING_DELTA_REVIEW_AND_NATIVE','No repaired native claim')
 forward=old
 for i,e in enumerate(EDITS):
  C(forward.count(e['before'])==1,'Unique forward edit '+str(i+1));forward=forward.replace(e['before'],e['after'],1)
 C(forward==new,'Whole-source forward transformation exact')
 reverse=new
 for i,e in reversed(list(enumerate(EDITS))):
  C(reverse.count(e['after'])==1,'Unique inverse edit '+str(i+1));reverse=reverse.replace(e['after'],e['before'],1)
 C(reverse==old,'Whole-source inverse returns reviewed R3 exactly')
 C(len(new.encode())-len(old.encode())==-10,'Exact net minus10 bytes')
 C(len(re.findall(r'\bhub\b',old))==1 and not re.search(r'\bhub\b',new),'Unused private binder has no body references')
 C(len(re.findall(r'\b_hub\b',new))==1,'One underscore binder introduced')
 C(old.splitlines()[74].strip().startswith('(hub : 0=(x+eta)/10)'),'Actual original line75')
 C(old.splitlines()[279]=='    decide','Actual original line280')
 C(new.splitlines()[74].strip().startswith('(_hub : 0=(x+eta)/10)'),'Same private premise slot')
 before='  have hENext : carry e (q+1)=1 := by\n    change (e q+carry e q)/10=1\n    rw [hENine,hELowQ]\n    decide\n'
 after=before.replace('    decide\n','')
 C(old.count(before)==1 and new.count(after)==1,'hENext statement/change/rewrites unchanged')
 C(new.count('    decide\n')==old.count('    decide\n')-1,'Only one trailing decide removed')
 od=declarations(old);nd=declarations(new)
 C(list(od)==list(nd),'Declaration inventory/order unchanged')
 C([k for k,v in nd.items() if v['kind']=='theorem' and not v['private']]==NAMES,'Exactly the same two public endpoints')
 for name,row in od.items():
  C(row['kind']==nd[name]['kind'] and row['private']==nd[name]['private'],'Visibility unchanged '+name)
  if name not in ('bounded_after_twelve_covered','physical_twelve_alias_selected_exit'):C(row['body']==nd[name]['body'],'Complete untouched declaration '+name)
 C(od['bounded_after_twelve_covered']['body'].replace(EDITS[0]['before'],EDITS[0]['after'],1)==nd['bounded_after_twelve_covered']['body'],'Private proof and hypothesis type unchanged')
 C(od['physical_twelve_alias_selected_exit']['body'].replace(EDITS[1]['before'],EDITS[1]['after'],1)==nd['physical_twelve_alias_selected_exit']['body'],'Only redundant public-proof tactic changed')
 opts=['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']
 C(re.findall(r'^set_option .+$',old,re.M)==re.findall(r'^set_option .+$',new,re.M)==opts,'Every elaboration/strict source option unchanged')
 C('set_option linter.unusedVariables false' not in new,'No linter suppression')
 C(I['source_policy']['git_blob']=='e5be91155c1263d12742047dee17bfc1a831b411','Exact existing lexical policy')
 policy={};exec(compile(I['source_policy']['content'],'pinned_lean_source.py','exec'),policy)
 for name,body,imports in [('old',old,['P196.Foundations.LychrelDigitSums']),('new',new,['P196.Foundations.LychrelDigitSums']),('audit',audit,[MODULE])]:
  clean=policy['strip'](body)
  C(policy['imports'](body)==imports,'Exact imports '+name)
  C(not list(policy['banned_matches'](clean)),'No proof holes/custom axioms '+name)
  C(not list(policy['meta_matches'](clean)),'No unsafe/meta/native bypass '+name)
 meta=json.loads(I['metadata']['content']);table=[]
 C(meta['module']==MODULE and meta['full_endpoint_count']==2,'Exact full2 metadata')
 for i,(name,count) in enumerate(zip(NAMES,(15,25))):
  h=header(new,name);e=meta['endpoints'][i];args=binders(h)
  C(header(old,name)==h,'Complete public statement unchanged '+name)
  C(h==e['source_type'],'Public statement equals retained metadata '+name)
  C(args==e['argument_names'] and len(args)==e['argument_count']==count,'Independent full argument parse '+name)
  C(e['audit_example'] in audit,'Complete expanded audit example '+name)
  C(e['fully_qualified_name']==MODULE+'.'+name,'Exact namespace '+name)
  table.append(dict(name=name,fully_qualified_name=MODULE+'.'+name,argument_count=count,argument_names=args,complete_public_type=h,complete_expanded_audit_example=e['audit_example']))
 C(re.findall(r'^#print axioms (.+)$',audit,re.M)==[MODULE+'.'+x for x in NAMES],'Exact imported full2 axiom suffix')
 C(re.findall(r'^#print axioms (.+)$',old,re.M)==re.findall(r'^#print axioms (.+)$',new,re.M)==NAMES,'Source axiom queries unchanged')
 C(re.findall(r'^namespace .+$',old,re.M)==re.findall(r'^namespace .+$',new,re.M)==['namespace '+MODULE],'Namespace unchanged')
 reviews={k:json.loads(v['content']) for k,v in I['reviews'].items()}
 for key,count,findings in [('r3',115,11),('r2',54,10),('full',168,19)]:
  r=reviews[key]
  C(r['check_count']==len(r['checks'])==count and r['finding_count']==findings,'Exact prior review count '+key)
  C(all(x.get('pass',x.get('passed')) is True for x in r['checks']),'All prior checks pass '+key)
  C(not r.get('source_correction_required',False),'No unresolved prior correction '+key)
 C(I['reviews']['r3']['git_blob']==P['baseline_source_review']=='ed607e8a6306a940d0a0dc2cdaf85b12549a5c76','Exact R3 independent source review')
 C(reviews['r3']['source']==pin(old) and reviews['r3']['audit']==pin(audit),'R3 review binds actual failed source/audit')
 C(reviews['r3']['baseline_review']==pin(I['reviews']['r2']['content']),'R3 to R2 chain exact')
 C(reviews['r2']['baseline_review']==pin(I['reviews']['full']['content']),'R2 to original full-source chain exact')
 C(meta['source']==reviews['r2']['source'],'Historical metadata source binding explicit')
 R=P['root_baseline_reproduction']
 C(R['status']=='PASS_COMPLETE_REPORT_BYTE_IDENTICAL' and R['checks']==203 and R['findings']==20 and R['native_processes']==0,'Retained Root combined203+20 DATA replay')
 C(R['report']['git_blob']=='d46de42bfb8412f3da16d031c0f39bab2c624edd' and R['inputs']['twelveReview']['git_blob']==I['reviews']['r2']['git_blob'],'Combined replay exact authority')
 O=I['actual_original'];F=O['files']
 for name,row in F.items():identity(row['content'],row,'Actual original '+name)
 C(len(F)==8,'All eight original text members retained')
 C(F[SP]['content']==old,'Actual attempted source equals reviewed R3')
 C(F['ImportedAudit.lean']['content']==audit,'Actual attempted audit exact')
 actual_meta=json.loads(F['ENDPOINTS.json']['content'])
 C(actual_meta==dict(meta,source=pin(old),status='SOURCE_REVIEW_PASSED_NATIVE_PENDING'),'Actual R3 metadata differs only by current source and status')
 C(actual_meta['endpoints']==meta['endpoints'] and actual_meta['audit']==meta['audit'],'Original full public metadata and audit unchanged')
 for key,path in [('result_raw','RESULT.json'),('compile_receipt_raw','evidence/compile.json'),('compile_log','evidence/compile.log')]:C(P['original_r3'][key]==F[path]['content'],'Packet equals freshly read original '+key)
 result=json.loads(F['RESULT.json']['content']);receipt=json.loads(F['evidence/compile.json']['content']);activation=json.loads(F['ACTIVATION.json']['content'])
 C(result['status']=='FAILED' and result['native_processes']==1 and result['old_native']==0 and result['acceptance_credit']==0,'One failed new native/no old work/no admission')
 C(result['module']==MODULE and result['source_commit']=='1590c1af06d713774d57e52164fce79ed88a6739','Actual original source owner/module')
 C(result['source_sha256']==pin(old)['sha256'] and result['audit_sha256']==pin(audit)['sha256'],'Actual original source/audit hashes')
 C(result['stages']==[receipt] and result['axioms'] is None and result['full_endpoints']==2,'Original stopped at compile')
 C(receipt['stage']=='compile' and receipt['status']=='FAIL' and receipt['exit_code']==1,'Exact original compile exit1')
 C(receipt['seconds']==10.2329070650012,'Exact original duration')
 C(receipt['limits']==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200) and receipt['LEAN_NUM_THREADS']=='1','Original resource caps unchanged')
 C(receipt['command'][1:4]==['-DwarningAsError=true','-j1','-o'],'Original strict compiler flags')
 C(receipt['command'][-1]==O['original_directory']+'/'+SP,'Actual source path bound')
 C(receipt['log_sha256']==pin(F['evidence/compile.log']['content'])['sha256'],'Whole original log hash')
 C(receipt['dependency_reuse_sha256']==pin(F['evidence/dependency-reuse.json']['content'])['sha256'],'Original dependency reuse binding')
 C(result['activation_blob']==pin(F['ACTIVATION.json']['content'])['git_blob']=='8781a5891ecba9333dad2572a72ca66d74225e69','Actual activation identity')
 C(activation['source']['git_blob']==pin(old)['git_blob'] and activation['audit']['git_blob']==pin(audit)['git_blob'],'Activation exact source/audit')
 C(activation['review']==I['reviews']['r3']['git_blob'],'Original activation reviewed source')
 C({k:activation['endpoints'][k] for k in ('bytes','sha256','git_blob')}==pin(F['ENDPOINTS.json']['content']),'Original current metadata bound by its actual activation')
 C(activation['scope']==dict(new_modules=1,full_endpoints=2,max_native=3,old_modules=1,old_native=0,closure=2),'Original full2 scope')
 C(activation['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20' and activation['stage_helper_sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6','Unchanged driver/helper identity')
 for name,absent in O['absent'].items():C(absent is True,'Original absent output '+name)
 C(len(O['absent'])==6,'Exact absent target object/trace and later stages')
 log=F['evidence/compile.log']['content']
 errors=re.findall(r'^'+re.escape(O['original_directory']+'/'+SP)+r':(\d+):(\d+): error: (.+)$',log,re.M)
 C(errors==[('75','5','unused variable '+chr(96)+'hub'+chr(96)),('280','4','no goals to be solved')],'Exactly the two observed diagnostics')
 C(len(re.findall(r': error:',log))==2,'No omitted compiler errors')
 C('sorryAx' in log and result['axioms'] is None,'Failed-source sorryAx retained without admission')
 C(not any(k.startswith('object_') for k in receipt),'Original receipt claims no target object')
 C(O['old_foundation_binary_read'] is False and I['actions']['binary_reads']==0,'No overstated binary read')
 C(I['actions']==dict(native_executions=0,provider_original_acquisitions=0,ref_actions=0,binary_reads=0,unchanged_mathematics_rereview=False),'Narrow DATA-only review scope')
 findings=[
  'The complete actual R3 compile log has exactly the unused private hub diagnostic and the no-goals-after-rw diagnostic.',
  'The two exact edits and their inverse reproduce the whole R4/R3 source; net source delta is minus10 bytes.',
  'The private hypothesis keeps its type and argument position; its old binder name has no proof-body occurrence.',
  'hENext retains its statement, change expression and two rewrites. The old compiler diagnostic confirms that the following decide is redundant.',
  'Both complete public statements, independently parsed15/25 arguments, all current hypotheses and selected-exit conclusions are unchanged.',
  'The full4840-byte imported audit, expanded examples, namespaces and both axiom queries are unchanged.',
  'Foundation-only imports, all source options, strict warningAsError and the old8GiB/1200CPU/1200wall/one-thread profile remain exact; no linter suppression appears.',
  'The115+11 R3 approval is linked to R2 delta54+10 and the original full-source168+19 review; Root combined203+20 DATA reproduction remains historical evidence.',
  'R3 attempt2 has one failed compile, no target object/replay/imported audit and no acceptance. Its failed-source sorryAx output is retained and not admitted.',
  'Old Foundation bytes are represented by the unchanged reuse receipt; this narrow review makes no new independent binary-read claim.',
  'R4 remains source-only pending a fresh Root-owned original compile, same-object replay and full2 audit.'
 ]
 return dict(schema='p196-independent-twelve-r4-compiler-delta-review-v1',status='PASS_SOURCE_DELTA_PUBLIC_API_STATIC_ONLY',reviewer='direct196_frontier',source_author='Root',packet=pin(I['packet']['content']),program=pin(program_raw),inputs=pin(input_raw),module=MODULE,source=pin(new),baseline_source=pin(old),audit=pin(audit),full_endpoint_count=2,argument_counts=[15,25],check_count=len(checks),checks=checks,finding_count=len(findings),findings=findings,full_endpoint_table=table,complete_literal_audit=audit,exact_edits=EDITS,exact_unified_diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='R3.lean',tofile='R4.lean')),prior_source_review_chain={k:pin(v['content']) for k,v in I['reviews'].items()},original_failure=dict(source_owner=result['source_commit'],activation=pin(F['ACTIVATION.json']['content']),source=pin(old),compile_receipt=pin(F['evidence/compile.json']['content']),compile_log=pin(log),result=pin(F['RESULT.json']['content']),diagnostics=errors,native_processes=1,old_native=0,acceptance_credit=0,absent_outputs=O['absent']),historical_metadata=pin(I['metadata']['content']),actual_original_metadata=pin(F['ENDPOINTS.json']['content']),reviewer_harness_history=REVIEWER_HISTORY,source_correction_required=False,execution=dict(engine='Python DATA checker',native_executions=0,provider_original_acquisitions=0,ref_actions=0,binary_reads=0,mathematics_unchanged=True),native_status='R4_PENDING_FRESH_ORIGINAL',acceptance_credit=0)
if __name__=='__main__':
 if len(sys.argv)!=3:raise SystemExit('Usage: python3 check_r4.py INPUTS.json REVIEW.json')
 raw=Path(sys.argv[1]).read_bytes(); report=review(json.loads(raw),raw,Path(__file__).read_bytes())
 out=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode()
 with Path(sys.argv[2]).open('xb') as f:f.write(out)
 print(json.dumps(dict(status=report['status'],checks=report['check_count'],findings=report['finding_count'],report=pin(out))))
