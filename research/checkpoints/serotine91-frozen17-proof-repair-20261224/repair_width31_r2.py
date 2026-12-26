from pathlib import Path
import hashlib,json,re,difflib
B=Path(__file__).resolve().parent;short='ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne'
P=B/'work/P196/Direct196Nongrowth'/f'{short}.lean'
old=P.read_text();sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert sha(old)=='304cdf78167e38faa4283fc307ebc9045c11dcebad90eba77e0dd30373ee7fee'
new=old
a='''      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        omega'''
b='''      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        omega'''
assert new.count(a)==8;new=new.replace(a,b)
a='''        change carry u (L-15)=0 at hEta
        rw [hIndex] at hEta
        omega'''
b='''        change carry u (L-15)=0 at hEta
        change carry u 15=1 at hUL
        rw [hIndex] at hEta
        omega'''
assert new.count(a)==1;new=new.replace(a,b)
a='''    let Z := nextColumns S (L+1)
  change carry S (L+1) = 0 at hcS
  change carry Z (L+1) = 0 at hcZ
    let W := nextColumns Z (L+1)'''
b='''    let Z := nextColumns S (L+1)
    change carry S (L+1) = 0 at hcS
    change carry Z (L+1) = 0 at hcZ
    let W := nextColumns Z (L+1)'''
assert new.count(a)==1;new=new.replace(a,b)
headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem .*? := by',s)
assert headers(old)==headers(new)
assert not re.search(r'\b(sorry|admit|axiom)\b',new)
D=B/'repairs'/f'{short}R2';D.mkdir(exist_ok=False)
orig=(B/'repairs'/f'{short}R1'/'original.lean.txt').read_text()
for name,s in [('original.lean.txt',orig),('r1.lean.txt',old),('repaired.lean.txt',new)]: (D/name).write_text(s)
for name,a,b in [('SOURCE.diff',orig,new),('R1_TO_R2.diff',old,new)]: (D/name).write_text(''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='before',tofile='after')))
r={'module':'P196.Direct196Nongrowth.'+short,'status':'SOURCE_REPAIR_PENDING_NATIVE_DIAGNOSTIC','original_sha256':sha(orig),'r1_sha256':sha(old),'source_sha256':sha(new),'source_bytes':len(new.encode()),'public_and_private_headers_identical':True,'audit_unchanged':True,'edits':['Eight existing Q14=9 hypotheses explicitly normalized to the retained local Q alias.','One existing carry u15=1 hypothesis normalized before comparing identical reflected indices.','Two existing S/Z clock changes restored to their actual nested proof indentation.'],'prior_failure':'16-ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne-304cdf78-compile.log'}
(D/'REPAIR.json').write_text(json.dumps(r,indent=2)+'\n');P.write_text(new);print(json.dumps(r,indent=2))
