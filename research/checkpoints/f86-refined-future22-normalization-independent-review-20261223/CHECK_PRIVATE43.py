import pathlib,json,hashlib,re
here=pathlib.Path(__file__).resolve().parent
author=pathlib.Path('/workspace/scratch/cap-refined-future22-normalization-0001/packet')
out=here/'packet';out.mkdir(parents=True,exist_ok=True)
def fp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
names=['ACTUAL_FAILED_RUN.json','ACTUAL_FAILED_compile.log','EXACT_PROOF_DELTA.json','FULL_AUDIT_UNCHANGED.lean.txt','FULL_SOURCE_BEFORE.lean.txt','FULL_SOURCE_REPAIRED.lean.txt','ORIGINAL_DECLARATION.lean.txt','PUBLIC_TYPES_UNCHANGED.json','REPAIRED_DECLARATION.lean.txt','UNCHANGED_HEADER.lean.txt']
F={n:(author/n).read_bytes() for n in names}
for n,b in F.items():
 p=out/'candidate'/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
S={n:b.decode() for n,b in F.items()};D=json.loads(S['EXACT_PROOF_DELTA.json']);T=json.loads(S['PUBLIC_TYPES_UNCHANGED.json']);R=json.loads(S['ACTUAL_FAILED_RUN.json'])
checks=[]
def ck(n,b):
 checks.append(dict(name=n,passed=bool(b)));assert b,n
a=S['ORIGINAL_DECLARATION.lean.txt'];b=S['REPAIRED_DECLARATION.lean.txt'];x=S['FULL_SOURCE_BEFORE.lean.txt'];y=S['FULL_SOURCE_REPAIRED.lean.txt'];header=S['UNCHANGED_HEADER.lean.txt']
for k,n in [('baseline_source','FULL_SOURCE_BEFORE.lean.txt'),('current_source','FULL_SOURCE_REPAIRED.lean.txt'),('before_declaration','ORIGINAL_DECLARATION.lean.txt'),('after_declaration','REPAIRED_DECLARATION.lean.txt'),('header','UNCHANGED_HEADER.lean.txt')]:ck('whole binding '+k,fp(F[n])==D[k])
ck('exact requested declaration',len(F['REPAIRED_DECLARATION.lean.txt'])==4701 and fp(F['REPAIRED_DECLARATION.lean.txt'])['sha256']=='6fdc2838d65b9c7a2b93ec0af423b2071fd080af7aa4e49f4bcd22fdec3bbda8')
ck('588-byte header unchanged',len(header.encode())==588 and a.startswith(header) and b.startswith(header) and a.split(' := by')[0]==b.split(' := by')[0])
ck('four operations only',len(D['operations'])==4)
v=a
for op in D['operations']:
 ck('unique before '+op['id'],v.count(op['before'])==1);v=v.replace(op['before'],op['after'],1)
ck('four forward operations exact',v==b)
for op in reversed(D['operations']):
 ck('unique after '+op['id'],v.count(op['after'])==1);v=v.replace(op['after'],op['before'],1)
ck('four inverse operations exact',v==a)
ck('old and new unique full spans',x.count(a)==y.count(b)==1)
ck('whole forward substitution exact',x.replace(a,b,1)==y)
ck('whole inverse exact',y.replace(b,a,1)==x)
ck('entire prefix imports exact',x.split(a)[0]==y.split(b)[0])
ck('entire suffix public proof exact',x.split(a)[1]==y.split(b)[1])
pat=r'^(?:(?:private|protected)\s+)?(?:theorem|def|lemma)\s+(\w+)';dx=list(re.finditer(pat,x,re.M));dy=list(re.finditer(pat,y,re.M))
ck('all declaration names unchanged',[m.group(1) for m in dx]==[m.group(1) for m in dy]);other=0
for i,(mx,my) in enumerate(zip(dx,dy)):
 if mx.group(1)=='eleven_twelve_future22_exclusions':continue
 ex=dx[i+1].start() if i+1<len(dx) else len(x);ey=dy[i+1].start() if i+1<len(dy) else len(y)
 ck('whole other declaration '+mx.group(1),x[mx.start():ex]==y[my.start():ey]);other+=1
ck('full source public type retained',T['full_type'] in x and T['full_type'] in y)
ck('expanded audit type retained',T['full_literal_type'] in S['FULL_AUDIT_UNCHANGED.lean.txt'])
ck('original 17/14/five no new premises',[T[k] for k in ['original_binders','original_premises','original_conclusion_implications','new_public_premises']]==[17,14,5,0])
ck('failed actual full source exact',fp(F['FULL_SOURCE_BEFORE.lean.txt'])==R['source'])
ck('failed actual full audit exact',fp(F['FULL_AUDIT_UNCHANGED.lean.txt'])==R['audit'])
ck('failed exact f2ec authority',R['candidate']==D['baseline_commit']=='f2ecf5f4ab32c9ea3988bad69bec11d33c1c1b85')
ck('failed current run remains failed',R['status']=='FAILED_COMPILE' and len(R['stages'])==1 and R['stages'][0]['returncode']!=0)
closed=pathlib.Path('/workspace/scratch/root64-refined-three-scalars-full121/closed_failure')
ck('closed full source exact',F['FULL_SOURCE_BEFORE.lean.txt']==(closed/'FULL_SOURCE_FAILED.lean.txt').read_bytes())
ck('closed complete saved log exact',F['ACTUAL_FAILED_compile.log']==(closed/'ORIGINAL_STDOUT_STDERR.log').read_bytes())
for n in [':1590:4: error: omega',':1603:6: error: type mismatch',':1654:8: error: tactic']:ck('observed failure retained '+n,n in S['ACTUAL_FAILED_compile.log'])
ck('no forbidden proof additions',not any(z in b for z in ['sorry','admit','axiom ','unsafe','native_decide']))
ck('same actual B and C aliases','  let B := nextColumns q L\n  let C := nextColumns B (L + 1)\n' in a and '  let B := nextColumns q L\n  let C := nextColumns B (L + 1)\n' in b)
ck('definitional hypotheses explicitly aligned','  change Admissible (L + 1) C at hC\n  change carry B 20 = 1 at bl20\n  change carry C 20 = 1 at cl20\n' in b)
ck('20+1 typed reflected normalization','(q 20 + carry q (L - 21)) / 10 := by\n      simpa only [Nat.reduceAdd] using row_high q L 20' in b)
ck('row_ng20 index and low normalization','simpa only [bl20, Nat.reduceAdd] using\n        row_ng B (L + 1) 20' in b)
ck('all ed21 zero additions normalized','simp only [cl21, Nat.add_zero, ch22, Nat.reduceAdd] at he' in b)
call='  exact eleven_twelve_future22_scalar';ck('exact final caller arguments preserved',a[a.index(call):]==b[b.index(call):])
report=dict(schema=1,status='PASS_BOUNDED_PRIVATE43_SOURCE_NORMALIZATION_REVIEW',passed=len(checks),failed=0,checks=checks,declarations=len(dx),unchanged_other_declarations=other,new_Lean_processes=0,historical_suites_rerun=0,current_full_consumer_compiled=False)
(out/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n');(out/'CHECK_PRIVATE43.py').write_bytes(pathlib.Path(__file__).read_bytes())
(here/'LOCAL_REVIEW_PREPARATION.json').write_text(json.dumps(dict(status='PASS_LOCAL_AWAITING_IMMUTABLE_AUTHOR_BINDING',checks=len(checks),source=fp(F['FULL_SOURCE_REPAIRED.lean.txt']),declaration=fp(F['REPAIRED_DECLARATION.lean.txt']),header=fp(F['UNCHANGED_HEADER.lean.txt']),unchanged_other_declarations=other),indent=2)+'\n')
print(json.dumps(dict(checks=len(checks),failed=0,declarations=len(dx),unchanged_other_declarations=other,report=fp((out/'INDEPENDENT_DATA_REPORT.json').read_bytes()))))
