from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root101-six-fourteen-fifteen-native-v1/stage/sources/P196/Direct196Overflow/BSixFourteenFourteenReturn.lean')
parent=OLD.read_text()
old=parent.split('def ThreeSevenSevenEarlierAt',1)[1].split('\ntheorem previous_three_seven_seven',1)[0]
oldrhs=old.split(':=',1)[1].strip()
prefix,body=oldrhs.split('    Canonical (orbit 196 (t-1)) r R',1)
body='Canonical (orbit 196 (t-1)) r R'+body
rhs=prefix+'    ('+body+') ∧\n    columnSum r R 3=6+9*f ∧ l=f ∧ 7≤R ∧ 8≤n ∧\n    (R=7 → f=0 ∧ c=j) ∧ (R=8 → c=f)'
opening='''import P196.Direct196Overflow.BSixFourteenFourteenReturn

/-! SOURCE_ONLY_UNCOMPILED. Refine the complete accepted SAME377 history
at current fourth9. The older fourth is6+9*f and its low carry equals f.
The complete original selected body, including every witness and cut,
remains literal. Width5/6 of the older row is impossible; physical width7/8
corners are retained. No whole3779 exclusion or P196 resolution is claimed.
-/
namespace Direct196Overflow.BThreeSevenSevenNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_three)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem selected_nine_scalar
    (E j f l c : Nat) (bound : E≤18) (jbit : j<2)
    (fbit : f<2) (cbit : c<2)
    (forward : l=SevenColumn.carry E j)
    (reverse : SevenColumn.carry E c=f)
    (emission : 9=(E+j)%10+(3+9*j+f)%10) :
    E=6+9*f ∧ l=f := by
  change l=(E+j)/10 at forward
  change (E+c)/10=f at reverse
  omega

'''
definition='def ThreeSevenSevenNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n  '+rhs+'\n\n'
proofs='''theorem refine_three_seven_seven_nine
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d)
    (fourth : columnSum d n 3=9) :
    ThreeSevenSevenNineEarlierAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history
  have kept := body
  rcases body with ⟨_canR,adR,roomR,_clockR,width,_next,_map,_one,
    abit,jbit,fbit,_lbit,cbit,source,_low1,_far1,_low2,_far2,low3,_far3,
    low4,far4,_back,forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,
    _tail,_five,six⟩
  have bound := adR.2.2.1 3 (by omega)
  have out : 9=(columnSum r R 3+j)%10+(3+9*j+f)%10 := by
    rw [fourth] at emission
    exact emission
  obtain ⟨olderFourth,lowEq⟩ := selected_nine_scalar
    (columnSum r R 3) j f l c (by omega) jbit fbit cbit forward reverse out
  have wideR : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · rcases (show R=5 ∨ R=6 by omega) with R5 | R6
      · have q1 : columnSum r R 1=4+9*a :=
          congrArg (fun xs : List Nat => xs.getD 1 0) source
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,q1,olderFourth] at reflected
        omega
      · have q2 : columnSum r R 2=3+9*j :=
          congrArg (fun xs : List Nat => xs.getD 2 0) source
        have reflected := adR.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,q2,olderFourth] at reflected
        have fj := six R6
        omega
  have seven : R=7 → f=0 ∧ c=j := by
    intro R7
    have center := adR.2.2.2.2 3 (by omega) (by omega)
    rw [olderFourth] at center
    have reflectedCarry := far4
    rw [show R-4=3 by omega,low3] at reflectedCarry
    exact ⟨by omega,reflectedCarry.symm⟩
  have eight : R=8 → c=f := by
    intro R8
    have reflectedCarry := far4
    rw [show R-4=4 by omega,low4] at reflectedCarry
    exact reflectedCarry.symm.trans lowEq
  exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,
    olderFourth,lowEq,wideR,by omega,seven,eight⟩

theorem previous_three_seven_seven_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :
    ThreeSevenSevenNineEarlierAt t n d := by
  have h0 : columnSum d n 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have h3 : columnSum d n 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[3,7,7] := by
    rw [prefix_three,h0,h1,h2]
  exact refine_three_seven_seven_nine t n d
    (BSixFourteenFourteenReturn.previous_three_seven_seven t n d room can head3) h3

'''
names=['refine_three_seven_seven_nine','previous_three_seven_seven_nine','ThreeSevenSevenNineEarlierAt']
prints=''.join('#print axioms Direct196Overflow.BThreeSevenSevenNineReturn.'+n+'\n' for n in names)
source=opening+definition+proofs+prints+'end Direct196Overflow.BThreeSevenSevenNineReturn\n'
(P/'BThreeSevenSevenNineReturn.lean').write_text(source)
audit=opening.split('/-!',1)[0].replace('BSixFourteenFourteenReturn','BThreeSevenSevenNineReturn')+'namespace Direct196Overflow.BThreeSevenSevenNineReturn\n'+opening.split('namespace Direct196Overflow.BThreeSevenSevenNineReturn\n',1)[1].split('private theorem',1)[0]
types={}
for n in names[:2]:
 header='theorem '+n+proofs.split('theorem '+n,1)[1].split(' := by',1)[0]
 types[n]=header
 args='t n d history fourth' if n.startswith('refine') else 't n d room can head'
 audit+=header.replace('theorem '+n,'example',1)+' :=\n  '+n+' '+args+'\n\n'
audit+='#check (ThreeSevenSevenNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)\n\nexample (t n : Nat) (d : Nat → Nat) :\n    ThreeSevenSevenNineEarlierAt t n d = (\n  '+rhs+') := rfl\n\n'+prints+'end Direct196Overflow.BThreeSevenSevenNineReturn\n'
(P/'BThreeSevenSevenNineReturn.full2.audit.lean').write_text(audit)
(P/'reference_parent.lean').write_text(parent)
(P/'public_types_and_inverse.json').write_text(json.dumps(dict(theorems=types,original_rhs=oldrhs,original_selected_body=body,new_rhs=rhs,qualification='The original selected body is literal inside an added conjunction.'),indent=2,ensure_ascii=False)+'\n')
def pin(p):
 b=p.read_bytes();return dict(path=p.name,bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert body in source and not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source)
print(json.dumps([pin(P/n) for n in ['BThreeSevenSevenNineReturn.lean','BThreeSevenSevenNineReturn.full2.audit.lean']],indent=2))
