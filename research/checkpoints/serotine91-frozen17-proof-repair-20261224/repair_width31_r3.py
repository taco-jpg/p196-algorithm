from pathlib import Path
import hashlib,json,re,difflib
B=Path(__file__).resolve().parent;short='ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne'
P=B/'work/P196/Direct196Nongrowth'/f'{short}.lean';old=P.read_text()
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert sha(old)=='66f63ce9133286e618751dbd12d9d08512263b11eba7d31b6bff806679301430'
helper='''private theorem width_thirty_center_eleven_excluded
    (q : Nat → Nat) (L : Nat) (hL : L=30) (hq : Admissible L q)
    (hcQ : carry q L=1)
    (hcS : carry (nextColumns q L) (L+1)=0)
    (hcZ : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hQ14 : q 14=11) (hQL15 : carry q 15=1)
    (hSL15 : carry (nextColumns q L) 15=0)
    (hZL15 : carry (nextColumns (nextColumns q L) (L+1)) 15=0)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) 15≤9) :
    False := by
  subst L
  exact thirty_center_eleven_excluded q hq hcQ hcS hcZ hQ14
    hQL15 hSL15 hZL15 hSmall


'''
needle='theorem actual196_five_four_nine_width_thirty_one'
assert old.count(needle)==1
new=old.replace(needle,helper+needle)
a='''    subst L
    exfalso
    exact thirty_center_eleven_excluded Q hQAdm hcQ hcS hcZ hQ14
      hQL15 hSL15 hZL15 (hSmall 15 (by decide))'''
b='''    exfalso
    exact width_thirty_center_eleven_excluded Q L hL30 hQAdm hcQ hcS hcZ hQ14
      hQL15 hSL15 hZL15 (hSmall 15 (by omega))'''
assert new.count(a)==1;new=new.replace(a,b)
headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem .*? := by',s)
before=headers(old);after=headers(new)
assert before==[x for x in after if not x.startswith('private theorem width_thirty_center_eleven_excluded')]
assert not re.search(r'\b(sorry|admit|axiom)\b',new)
D=B/'repairs'/f'{short}R3';D.mkdir(exist_ok=False)
original=(B/'repairs'/f'{short}R1'/'original.lean.txt').read_text()
for name,s in [('original.lean.txt',original),('r2.lean.txt',old),('repaired.lean.txt',new)]: (D/name).write_text(s)
for name,a,b in [('SOURCE.diff',original,new),('R2_TO_R3.diff',old,new)]: (D/name).write_text(''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='before',tofile='after')))
r={'module':'P196.Direct196Nongrowth.'+short,'status':'SOURCE_REPAIR_PENDING_NATIVE_DIAGNOSTIC','original_sha256':sha(original),'r2_sha256':sha(old),'source_sha256':sha(new),'source_bytes':len(new.encode()),'all_old_public_and_private_headers_identical':True,'audit_unchanged':True,'added_private_helpers':1,'edits':['Move the width-equality substitution into a small private adapter, preserving the supplied q as an independent function and avoiding rewriting the entire actual-history context.'],'failure_cause':'Both R2 full and bounded attempts exited-9 with empty logs; cause remains unlocalized. This is a proof-context reduction, not a diagnosed kill cause.'}
(D/'REPAIR.json').write_text(json.dumps(r,indent=2)+'\n');P.write_text(new);print(json.dumps(r,indent=2))
