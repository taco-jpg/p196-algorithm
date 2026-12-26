from pathlib import Path
import contextlib,io,json,re,hashlib,runpy
P=Path(__file__).resolve().parent
checks=[]
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(label,test,evidence=None):
 checks.append({'label':label,'pass':bool(test),'evidence':evidence})
 if not test:raise AssertionError(label)
def eq(label,a,b):check(label,a==b,{'actual':pin(a) if isinstance(a,str) else a,'expected':pin(b) if isinstance(b,str) else b})
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end)\b)',tail)
 return(tail[:end.start()] if end else tail).rstrip('\n')+'\n\n'
def balanced(s):
 stack=[];pairs={')':'(',']':'[','}':'{'}
 for ch in s:
  if ch in '([{':stack.append(ch)
  if ch in ')]}':
   if not stack or stack.pop()!=pairs[ch]:return False
 return not stack

generated=['OneLowTwoBackSevenAdvance.lean.txt','ImportedAudit.lean.txt','CONSTRUCTION.json','ENDPOINTS.json','POINT_ADAPTERS.json','PublicPoint.lean.inc','PublicSmall.lean.inc','PublicSelected.lean.inc']
before={n:read(n) for n in generated}
with contextlib.redirect_stdout(io.StringIO()):tools=runpy.run_path(str(P/'build_source.py'))
for n,raw in before.items():eq('exact regenerated '+n,read(n),raw)
s=read('OneLowTwoBackSevenAdvance.lean.txt');old=read('history/original_OneLowTwoBackSevenAdvance.lean.txt');audit=read('ImportedAudit.lean.txt')
m=json.loads(read('ENDPOINTS.json'));om=json.loads(read('history/original_ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'));repair=json.loads(read('SOURCE_REPAIR.json'))
for label,raw,sha in [('current source',s,'999bc3f771cdf52a3ab2b6f799063abfb8c5a40899b3a6cba9bddfeaa861834f'),('original source',old,'a463f148c851368aa749b9594f5678c0f292e06bad7c651026f6119651aff1d9'),('unchanged audit',audit,'bd91161e21098e1bdcdf38f4e3712aca30c69d6ea6fb36f22a79aeb571cde699'),('original log',read('history/attempt1_compile.log'),'557a410238aff10207dee4e703fe65b2ba0a66bdb6815e02da4cfd9188b5ce61')]:eq(label+' exact SHA256',pin(raw)['sha256'],sha)
eq('whole full4 audit byte exact',audit,read('history/original_ImportedAudit.lean.txt'))
eq('metadata source pin',m['source'],pin(s));eq('metadata audit pin',m['audit'],pin(audit))
eq('public endpoint records exact',m['endpoints'],om['endpoints'])
eq('full4 endpoint count',m['full_endpoint_count'],4)
eq('public argument counts',[e['argument_count'] for e in m['endpoints']],[15,14,26,32])
eq('public names',re.findall(r'(?m)^theorem (\w+)\b',s),re.findall(r'(?m)^theorem (\w+)\b',old))
eq('sole literal import',re.findall(r'(?m)^import .+$',s),re.findall(r'(?m)^import .+$',old))
eq('namespace exact',re.findall(r'(?m)^namespace .+$',s),re.findall(r'(?m)^namespace .+$',old))
eq('all source options exact',re.findall(r'(?m)^set_option .+$',s),re.findall(r'(?m)^set_option .+$',old))
eq('source maximum heartbeats unchanged',re.findall(r'(?m)^set_option maxHeartbeats .+$',s),['set_option maxHeartbeats 4000000'])
eq('definitions exact',tools['definitions'](s),tools['definitions'](old))
for n in re.findall(r'(?m)^(?:private )?theorem (\w+)\b',old):
 original=decl(old,n);current=decl(s,n)
 if n=='actual_low_zero_one_zero_back_one_one_small':
  eq(n+' complete public header',current.split(':= by',1)[0],original.split(':= by',1)[0])
 else:eq(n+' whole prior body exact',current,original)
for e in m['endpoints']:
 actual=decl(s,e['name']).split(e['name'],1)[1].split(':= by',1)[0].rstrip()
 eq(e['name']+' full source type',actual,e['source_type'])
 eq(e['name']+' exact binder list',tools['binders'](tools['split_type'](actual)[0]),e['argument_names'])
 check(e['name']+' complete example in audit',e['complete_audit_example'] in audit)
for label,raw in [('source',s),('audit',audit)]:
 check(label+' balanced',balanced(raw));check(label+' terminal LF',raw.endswith('\n'))
 check(label+' no holes/custom axioms',not re.search(r'\b(?:sorry|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',raw))
check('no added computation command',not re.search(r'(?m)^#(?:eval|reduce|synth|check)',s))
eq('new private helper names',sorted(set(re.findall(r'(?m)^private theorem (\w+)\b',s))-set(re.findall(r'(?m)^private theorem (\w+)\b',old))),['upper_eleven_back_one_pair','upper_eleven_small_scalar'])
eq('repair whole source edit count',len(repair['exact_full_source_edits']),2)
x=old
for i,e in enumerate(repair['exact_full_source_edits']):
 eq('forward unique '+str(i),x.count(e['old']),1);x=x.replace(e['old'],e['new'],1)
eq('full source forward',x,s)
for i,e in enumerate(reversed(repair['exact_full_source_edits'])):
 eq('inverse unique '+str(i),x.count(e['new']),1);x=x.replace(e['new'],e['old'],1)
eq('full source inverse',x,old)
eq('old arithmetic tail exact',read('history/OriginalArithmeticTail.lean.inc'),decl(old,'actual_low_zero_one_zero_back_one_one_small')[decl(old,'actual_low_zero_one_zero_back_one_one_small').index('  have hUNine :'):])
point=decl(s,'actual_low_zero_one_zero_back_one_one_small')
check('physical equations prefix retained',point.startswith(decl(old,'actual_low_zero_one_zero_back_one_one_small').split('  have hUNine :',1)[0]))
check('physical point uses exact Nat helper arguments','exact upper_eleven_small_scalar (u i) (T i) (R i) (Q i)\n    eta theta phi hUpper hEta hTheta hPhi hUB hTBq hTF hRF hQF' in point)
eq('public point arithmetic only unchanged index helper',point.count('omega'),1)
check('public arithmetic tail removed','have hLeft : u i%10' not in point and 'have hTLe : T i' not in point)
pair=decl(s,'upper_eleven_back_one_pair');scalar=decl(s,'upper_eleven_small_scalar')
for label,raw in [('pair helper',pair),('scalar helper',scalar)]:
 check(label+' Nat-only context','Nat → Nat' not in raw and 'carry ' not in raw and 'nextColumns' not in raw and 'Admissible' not in raw)
 check(label+' no enumeration tactics',not re.search(r'\b(?:interval_cases|fin_cases|simp_all)\b',raw))
eq('pair helper four scalar variables',pair.split('(x y eta theta : Nat)',1)[0],'private theorem upper_eleven_back_one_pair\n    ')
check('pair has actual upper eleven','(hUpper : x≤11)' in pair)
check('pair has both actual inward bounds','(hEta : eta≤1) (hTheta : theta≤1)' in pair)
check('pair has both reflected quotient-one equations','(hXB : 1=(x+eta)/10) (hYB : 1=(y+theta)/10)' in pair)
check('pair has exact T emission','(hY : y=x%10+(x+eta)%10)' in pair)
check('pair preserves lower-ten split','have hTen : 10≤x := by omega' in pair)
check('pair preserves upper-twelve bound','have hUpper12 : x+eta≤12 := by omega' in pair)
check('pair preserves both exact remainder equalities','have hLeft : x%10=x-10 := by omega' in pair and 'have hRight : (x+eta)%10=x+eta-10 := by omega' in pair)
check('pair preserves contradictory T upper3','have hYLe : y≤3 := by' in pair)
check('pair returns both digits and inward bits','x=9 ∧ y=9 ∧ eta=1 ∧ theta=1' in pair)
check('scalar keeps R/Q exact incoming lows','(hZ : z=(y+1)%10+(y+theta)%10)' in scalar and '(hQ : q=(z+0)%10+(z+phi)%10)' in scalar)
check('scalar uses explicit modulo bound','Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hPhi (by decide : (1:Nat)<10))' in scalar)
check('scalar has no arithmetic tactic','omega' not in scalar)
check('scalar ignores unused eta equality explicitly','⟨hXNine,hYNine,_,hThetaOne⟩' in scalar)
# These are the six concrete subcases already appearing in the original proof argument,
# not a new carry-table search or a realizability check.
for x in (10,11):
 for eta in (0,1):
  label='existing upper-wrap '+str((x,eta))
  eq(label+' left remainder',x%10,x-10);eq(label+' right remainder',(x+eta)%10,x+eta-10)
  check(label+' emission at most3',x%10+(x+eta)%10<=3)
  check(label+' contradicts any reflected theta<=1',x%10+(x+eta)%10+1<10)
for phi in (0,1):
 eq('nine case '+str(phi)+' R',(9+1)%10+(9+1)%10,0)
 eq('nine case '+str(phi)+' Q',(0+0)%10+(0+phi)%10,phi)
 check('nine case '+str(phi)+' Q<=1',phi<=1)
a=json.loads(read('POINT_ADAPTERS.json'));oa=json.loads(read('history/original_POINT_ADAPTERS.json'))
eq('first point adapter unchanged',a[0],oa[0]);eq('second adapter original unchanged',a[1]['original'],oa[1]['original'])
eq('second adapter first13 edits unchanged',a[1]['edits'][:13],oa[1]['edits'])
eq('second adapter exactly one additional proof edit',len(a[1]['edits']),14)
eq('second adapter repaired body exact',a[1]['current'],point)
x=a[1]['original']
for i,(before_edit,after_edit) in enumerate(a[1]['edits']):
 eq('adapter forward unique '+str(i),x.count(before_edit),1);x=x.replace(before_edit,after_edit,1)
eq('adapter complete current body',x,point)
eq('seven inherited literal helpers',len(c['copied_helpers']),7)
for n,body in c['copied_helpers'].items():eq('unchanged literal helper '+n,body,decl(old,n));eq('current literal helper '+n,body,decl(s,n))
log=read('history/attempt1_compile.log');receipt=json.loads(read('history/attempt1_compile.json'));result=json.loads(read('history/attempt1_RESULT.json'))
eq('recorded original log pin',receipt['log_sha256'],pin(log)['sha256'])
eq('recorded original source pin',receipt['source_sha256'],pin(old)['sha256'])
eq('recorded original audit pin',receipt['audit_source_sha256'],pin(audit)['sha256'])
eq('exact three observed timeout lines',[int(x) for x in re.findall(r'\.lean:(\d+):\d+: error: \(deterministic\) timeout',log)],[409,411,359])
check('actual downstream unknown identifier retained',"unknown identifier 'actual_low_zero_one_zero_back_one_one_small'" in log)
eq('original stage only compile',[x['stage'] for x in result['stages']],['compile'])
eq('original native process count',result['native_processes'],1)
eq('original no acceptance credit',result['acceptance_credit'],0)
eq('original failed exit',receipt['exit_code'],1)
eq('original old native0',result['old_native'],0)
eq('original caps retained',receipt['limits'],{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200})
eq('original single thread',receipt['LEAN_NUM_THREADS'],'1')
check('original strict flags retained','-DwarningAsError=true' in receipt['command'] and '-j1' in receipt['command'])
eq('repair scope is no resource increase',repair['resource_increase'],False)
eq('repair no native result',repair['native_repair_status'],'NOT_RUN')
eq('recorded original review count',json.loads(read('history/original_AUTHOR_CHECKS.json'))['checks_passed'],317)
for n in ['Definitions.lean.inc','PrivateScalar.lean.inc','PublicPoint.lean.inc','PublicPhysical.lean.inc','PublicSelected.lean.inc']:
 if n=='PrivateScalar.lean.inc':eq('unchanged '+n,read(n),read('history/original_'+n))
for n,e in [('make_points.py',"edits.append((read('history/OriginalArithmeticTail.lean.inc'),read('SmallPointCall.lean.inc')))\n"),('build_source.py',"'PrivateSmallScalar.lean.inc',")]:
 new_builder=read(n);old_builder=read('history/original_'+n)
 eq(n+' single narrow builder delta',new_builder.count(e),1)
 eq(n+' exact inverse',new_builder.replace(e,'',1),old_builder)
findings=[
 'The actual first original source failed to compile; no object/replay/audit/acceptance is claimed.',
 'The log records three deterministic heartbeat diagnostics in the small point plus a downstream unavailable declaration.',
 'The original failed source and full log/receipt/result are retained exactly.',
 'The repair does not claim a machine fault or demonstrated repaired speed before native execution.',
 'All four complete public types and all15/14/26/32 binders are unchanged.',
 'The complete full4 audit is byte-identical.',
 'All other original declarations, predicates, imports, namespace and options remain exact.',
 'The numerical subargument now has four Nat variables rather than nested row expressions.',
 'The original non-nine interval still forces T<=3 against reflected T-back1.',
 'The numerical wrapper derives R0 and Q<=1 from the same actual inward carry phi.',
 'The public point supplies only already-derived actual equalities and bounds to the scalar helper.',
 'Two exact full-source edits reconstruct and invert the complete source.',
 'Builder fragments, endpoint metadata and point-adapter history reproduce the corrected source exactly.',
 'No carry census, new actual history, new selected-index premise or stronger theorem is added.',
 'The source remains pending independent repair review and fresh Root-owned native verification.'
]
report={'schema':'p196-seven-advance-r1-author-v1','status':'PASS_SOURCE_REPAIR_DATA_ONLY_NATIVE_PENDING','source':pin(s),'audit':pin(audit),'original_source':pin(old),'checks_passed':len(checks),'findings_count':len(findings),'checks':checks,'findings':findings,'new_assignment_search':False,'new_native':0,'provider_original':0,'ref_main':0}
(P/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(s),'audit':pin(audit),'report':pin(read('AUTHOR_CHECKS.json'))}))
