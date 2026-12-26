from pathlib import Path
import hashlib,json,re,difflib
B=Path(__file__).resolve().parent
short='ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne'
P=B/'work/P196/Direct196Nongrowth'/f'{short}.lean'
old=P.read_text(); sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert sha(old)=='d9f41c844a7630617339594f827bf74fd9d8e5c993b25898d4dc0cfa125681c7'
helpers='''private theorem near_width_exit_index (L j : Nat)
    (hj : 14≤j) (hhalf : 2*j+1≤L) (hwidth : ¬31≤L) : j=14 := by
  omega

private theorem nine_not_exit (q : Nat)
    (hexit : q=10 ∨ q=11 ∨ q=14) (hnine : q=9) : False := by
  omega

private theorem near_width_is_thirty (L : Nat)
    (hlower : 29≤L) (hupper : ¬31≤L) (hne : L≠29) : L=30 := by
  omega

private theorem width_twenty_nine_back_index (L : Nat) (hL : L=29) :
    L-15=14 := by
  omega

private theorem width_thirty_back_index (L : Nat) (hL : L=30) :
    L-15=15 := by
  omega

private theorem zero_one_collision (n : Nat) (hzero : n=0) (hone : n=1) :
    False := by
  omega

private theorem width_thirty_positions (L : Nat) (hL : L=30) :
    14<L ∧ 14<L+1 ∧ 15<L+1 := by
  omega


'''
needle='theorem actual196_five_four_nine_width_thirty_one'
assert old.count(needle)==1
new=old.replace(needle,helpers+needle)
a='  · have hjFourteen : j=14 := by omega'
b='  · have hjFourteen : j=14 := near_width_exit_index L j hj14 hjHalf hL31'
assert new.count(a)==1;new=new.replace(a,b)
a='''        change Q 14=9 at hQ
        omega'''
b='''        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)'''
assert new.count(a)==8;new=new.replace(a,b)
a='''    have hL30 : L=30 := by
      by_cases hEq29 : L=29
      · have hIndex : L-15=14 := by omega
        rw [hIndex] at hExitTheta
        omega
      · omega'''
b='''    have hL30 : L=30 := by
      apply near_width_is_thirty L hL29 hL31
      intro hEq29
      have hIndex : L-15=14 := width_twenty_nine_back_index L hEq29
      rw [hIndex] at hExitTheta
      exact zero_one_collision (carry T 14) hExitTheta hTL14'''
assert new.count(a)==1;new=new.replace(a,b)
a='      have hIndex : L-15=15 := by omega'
b='      have hIndex : L-15=15 := width_thirty_back_index L hL30'
assert new.count(a)==1;new=new.replace(a,b)
a='''        rw [hIndex,hRL] at hQ
        omega'''
b='''        rw [hIndex,hRL] at hQ
        exact hQ'''
assert new.count(a)==1;new=new.replace(a,b)
a='''        rw [hIndex] at hEta
        omega'''
b='''        rw [hIndex] at hEta
        exact False.elim (zero_one_collision (carry u 15) hEta hUL)'''
assert new.count(a)==1;new=new.replace(a,b)
a='''    have hMirror14 := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
      Q L 14 hQAdm (by decide) (by omega) hcQ hcS hcZ
      hQ13 hQL14 hQB13 hSL14 hSB14 hZL14 hZB14 (hSmall 14 (by omega))'''
b='''    have hPositions := width_thirty_positions L hL30
    have hMirror14 := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
      Q L 14 hQAdm (by decide) hPositions.1 hcQ hcS hcZ
      hQ13 hQL14 hQB13 hSL14 hSB14 hZL14 hZB14 (hSmall 14 hPositions.2.1)'''
assert new.count(a)==1;new=new.replace(a,b)
a='      hQL15 hSL15 hZL15 (hSmall 15 (by omega))'
b='      hQL15 hSL15 hZL15 (hSmall 15 hPositions.2.2)'
assert new.count(a)==1;new=new.replace(a,b)
public=new[new.index(needle):]
assert not re.search(r'\bomega\b',public)
headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem .*? := by',s)
before=headers(old);after=headers(new)
added=headers(helpers)
assert len(added)==7
assert before==[x for x in after if x not in added]
assert not re.search(r'\b(sorry|admit|axiom)\b',new)
D=B/'repairs'/f'{short}R4';D.mkdir(exist_ok=False)
original=(B/'repairs'/f'{short}R1'/'original.lean.txt').read_text()
for name,s in [('original.lean.txt',original),('r3.lean.txt',old),('repaired.lean.txt',new)]:
 (D/name).write_text(s)
for name,a,b in [('SOURCE.diff',original,new),('R3_TO_R4.diff',old,new)]:
 (D/name).write_text(''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='before',tofile='after')))
r={'module':'P196.Direct196Nongrowth.'+short,'status':'SOURCE_REPAIR_PENDING_NATIVE_DIAGNOSTIC','original_sha256':sha(original),'r3_sha256':sha(old),'source_sha256':sha(new),'source_bytes':len(new.encode()),'all_old_public_and_private_headers_identical':True,'audit_unchanged':True,'added_private_helpers':7,'edits':['Move every arithmetic automation invocation in the actual proof into small private Nat lemmas with explicit necessary premises.','Replace eight excluded-nine branches and one conflicting-cut branch by exact applications of False eliminations.','Retain all row-profile branches, widths, actual assumptions and the complete public conclusion.'],'failure_cause':'Earlier signal9 and marked-v2 timeout remain unlocalized; this is a proof-context reduction, not a diagnosed resource cause.'}
(D/'REPAIR.json').write_text(json.dumps(r,indent=2)+'\n')
P.write_text(new)
print(json.dumps(r,indent=2))
