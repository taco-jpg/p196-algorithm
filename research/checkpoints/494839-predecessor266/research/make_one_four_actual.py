from pathlib import Path
import hashlib,json
ROOT=Path('root_pending/checkpoint266')
S=ROOT/'source/P196/W20ScalarT240'
old=Path('semantic_pending/phase17_six_zero_future/coalesced/source/P196/W20ScalarT240/Terminal17SixZeroFutureActual.lean').read_text()
assert hashlib.sha256(old.encode()).hexdigest()=='b730ebfeba21cd40739ef2f9acbdb4829cf7eb0532a0f1bb34f85a8eb4fa84bc'
helpers=old[:old.index('def ActualSixZeroProfile')]
profile=old[old.index('def ActualCoalescedProfile'):old.index('theorem caps_phase17_coalesced_future')]
core=old[old.index('theorem caps_phase17_coalesced_future'):old.index('theorem caps_phase17_1076_zero_future')]
text=helpers+profile+core
text=text.replace('import P196.W20ScalarT240.Terminal17SixZeroFutureAlgebra','import P196.W20ScalarT240.Terminal17OneFourFutureAlgebra\nimport P196.W20ScalarT240.Terminal17ThreeFutureActual\nimport P196.W20ScalarT240.Terminal17SixZeroFutureActual')
text=text.replace('namespace W20ScalarT240.Terminal17SixZeroFuture','namespace W20ScalarT240.Terminal17OneFourFuture')
text=text.replace('ActualCoalescedProfile','ActualOneFourProfile')
text=text.replace('if r=6 then 12 else 17','if r=1 then 3 else 8').replace('if r=6 then 9 else 14','if r=1 then 9 else 14')
text=text.replace('caps_phase17_coalesced_future','caps_phase17_one_four_future').replace('caps_phase17_coalesced_head25','caps_phase17_one_four_head25')
oldcases='''    (hcases :
      (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
      (r=8 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1)) :'''
assert text.count(oldcases)==2
text=text.replace(oldcases,'    (hcases : r=1 ∨ r=4) :')
anchor='''  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw'''
inlets='''  have requiredCut :
      (r=1 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) ∨
      (r=4 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) := by
    have prior := Terminal17ThreeFuture.caps_phase17_seven_third_profile
      width rows hc base hb hw r hentry
    unfold SevenProfile at prior
    rcases hcases with hr | hr
    · exact Or.inl ⟨hr,by omega⟩
    · exact Or.inr ⟨hr,by omega⟩
'''
assert text.count(anchor)==1
text=text.replace(anchor,inlets+anchor)
text=text.replace('have entry : (R.val=6 ∧ a.val=0) ∨ (R.val=8 ∧ a.val=1) := by','have entry : (R.val=1 ∧ a.val=1) ∨ (R.val=4 ∧ a.val=0) := by')
text=text.replace('rcases hcases with ⟨hr,ha⟩ | ⟨hr,ha⟩','rcases requiredCut with ⟨hr,ha⟩ | ⟨hr,ha⟩')
text=text.replace('have result := coalesced_future R','have result := one_four_future R')
text+='''theorem caps_phase17_seven_head25_six_residual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r])
    (h25 : headDigit (rows.getD (base+25) [])=6) :
    (r=2 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
    (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) ∨
    (r=9 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) := by
  have sp := Terminal17ThreeFuture.caps_phase17_seven_third_profile
    width rows hc base hb hw r hentry
  rcases sp with ⟨hr,hc0⟩ | ⟨hr,hc1⟩
  · rcases hr with h2 | h4 | h6 | h9
    · exact Or.inl ⟨h2,hc0⟩
    · have clash := caps_phase17_one_four_head25 width rows hc base hb hw r hentry (Or.inr h4)
      omega
    · subst r
      have clash := Terminal17SixZeroFuture.caps_phase17_1076_zero_head25
        width rows hc base hb hw hentry hc0
      omega
    · exact Or.inr (Or.inr ⟨h9,hc0⟩)
  · rcases hr with h1 | h6 | h8
    · have clash := caps_phase17_one_four_head25 width rows hc base hb hw r hentry (Or.inl h1)
      omega
    · exact Or.inr (Or.inl ⟨h6,hc1⟩)
    · subst r
      have clash := Terminal17SixZeroFuture.caps_phase17_1078_one_head25
        width rows hc base hb hw hentry hc1
      omega

#print axioms caps_phase17_one_four_future
#print axioms caps_phase17_one_four_head25
#print axioms caps_phase17_seven_head25_six_residual
end W20ScalarT240.Terminal17OneFourFuture
'''
p=S/'Terminal17OneFourFutureActual.lean'
assert not p.exists()
p.write_text(text)
b=p.read_bytes()
print(json.dumps({'name':p.name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}))

