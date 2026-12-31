import CompactDonorThirdSeam4856
import CompactDonorBOneActualWindow
import Lean.PrivateName

/-! Actual next-Link restrictions following the zero first-target high at50.
The supplied profiles remain unchanged. The local49..53 consequence does
not need either value of the second-target high at48. -/
namespace Rec0Rotation.CompactDonorZeroFiftyNextLink
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorThirdSeam4856
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "zeroFiftyNextPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "zeroFiftyNextLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem local_next_tail
    (r52 s49 s50 s51 s52 : Port)
    (w49 w50 w51 w52 w53 z53 : Nat)
    (rl52 : r52.lo=1)
    (rd52 : r52.delay+r52.hi+5=z53)
    (zl53 : 9≤z53) (zu53 : z53≤15)
    (h49 : Step 1 ⟨0,1,0⟩ w49 w50 s49)
    (h50 : Step 2 ⟨0,0,9⟩ w50 w51 s50)
    (h51 : Step 3 ⟨1,1,0⟩ w51 w52 s51)
    (h52 : Step 0 r52 w52 w53 s52)
    (v49 : s49.hi≤1) (v50 : s50.hi≤1)
    (v51 : s51.hi≤1) (v52 : s52.hi≤1) :
    9≤w49 ∧ w49≤14 ∧ w49≠10 ∧
    2≤w50 ∧ w50≤9 ∧ w50≠5 ∧
    w50+10*s49.lo+10=2*w49+s49.hi ∧
    w51=w50+9 ∧
    w52+6=z53+9*r52.hi ∧
    2*w50+s51.hi+5=z53+9*r52.hi ∧
    s50.lo=0 ∧ s50.delay=w50+s50.hi ∧
    s51=⟨1,s51.hi,0⟩ ∧ s52.lo=r52.hi ∧
    w53+1=s52.delay+s52.hi+r52.delay ∧
    (s49.lo=0 ↔ w49=9) ∧
    (r52.hi=0 → 11≤w49 ∧ w49≤12 ∧ 2≤w50 ∧ w50≤4) ∧
    (r52.hi=1 → (w49=9 ∨ 13≤w49) ∧ 6≤w50 ∧ w50≤9) := by
  have rhi := h52.1.2.1
  have rdelay := h52.1.2.2.1
  have high49 : (w49+s49.hi)/10=1 := h49.2.2.2.2.1
  have high50 : (w50+s50.hi)/10=0 := h50.2.2.2.2.1
  have high51 : (w51+s51.hi)/10=1 := h51.2.2.2.2.1
  have high52 : (w52+s52.hi)/10=r52.hi := h52.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h49 h50 h51 h52
  have lo49 : 9≤w49 := by omega
  have up50 : w50≤9 := by omega
  have eq49 : w50+10*s49.lo+10=2*w49+s49.hi := by omega
  have low49_bound : s49.lo≤1 := by omega
  have up49 : w49≤14 := by
    rcases (show s49.lo=0 ∨ s49.lo=1 by omega) with hlo | hlo <;> omega
  have low50 : s50.lo=0 := by omega
  have delay50 : s50.delay=w50+s50.hi := by omega
  have eq51 : w51=w50+9 := by omega
  have low51 : s51.lo=1 := by omega
  have delay51 : s51.delay=0 := by omega
  have eq52 : w52+1=2*w50+s51.hi := by omega
  have positive52 : 3≤r52.delay := by omega
  have low52 : s52.lo=r52.hi := by omega
  have join52 : w52+6=z53+9*r52.hi := by omega
  have join50 : 2*w50+s51.hi+5=z53+9*r52.hi := by omega
  have join53 : w53+1=s52.delay+s52.hi+r52.delay := by omega
  have lo50 : 2≤w50 := by omega
  have gap50 : w50≠5 := by omega
  have gap49 : w49≠10 := by omega
  have port51 : s51=⟨1,s51.hi,0⟩ :=
    zeroFiftyNextPortEq s51 1 s51.hi 0 low51 rfl delay51
  have bit49 : s49.lo=0 ↔ w49=9 := by
    constructor <;> intro h <;> omega
  have low_branch : r52.hi=0 →
      11≤w49 ∧ w49≤12 ∧ 2≤w50 ∧ w50≤4 := by
    intro hz
    have upper : w50≤4 := by omega
    exact ⟨by omega,by omega,lo50,upper⟩
  have high_branch : r52.hi=1 →
      (w49=9 ∨ 13≤w49) ∧ 6≤w50 ∧ w50≤9 := by
    intro ho
    have lower : 6≤w50 := by omega
    exact ⟨by omega,lower,up50⟩
  exact ⟨lo49,up49,gap49,lo50,up50,gap50,eq49,eq51,join52,join50,
    low50,delay50,port51,low52,join53,bit49,low_branch,high_branch⟩

/-- Fields of the actual next column w and its supplied target s.
The previous actual high at52 determines the two separated ranges. -/
structure NextReadout (r s : Profile) (z w : Column) (j : Epoch) : Prop where
  coefficient49Lower : 9≤w (at80 j 49)
  coefficient49Upper : w (at80 j 49)≤14
  coefficient49NotTen : w (at80 j 49)≠10
  coefficient50Lower : 2≤w (at80 j 50)
  coefficient50Upper : w (at80 j 50)≤9
  coefficient50NotFive : w (at80 j 50)≠5
  coefficient49Balance :
    w (at80 j 50)+10*(s (at80 j 49)).lo+10=
      2*w (at80 j 49)+(s (at80 j 49)).hi
  coefficient51 : w (at80 j 51)=w (at80 j 50)+9
  coefficient52 :
    w (at80 j 52)+6=z (at80 j 53)+9*(r (at80 j 52)).hi
  coefficient50Balance :
    2*w (at80 j 50)+(s (at80 j 51)).hi+5=
      z (at80 j 53)+9*(r (at80 j 52)).hi
  targetLow50 : (s (at80 j 50)).lo=0
  targetDelay50 : (s (at80 j 50)).delay=w (at80 j 50)+(s (at80 j 50)).hi
  target51 : s (at80 j 51)=⟨1,(s (at80 j 51)).hi,0⟩
  targetLow52 : (s (at80 j 52)).lo=(r (at80 j 52)).hi
  coefficient53Balance :
    w (at80 j 53)+1=(s (at80 j 52)).delay+(s (at80 j 52)).hi+
      (r (at80 j 52)).delay
  targetLow49 : (s (at80 j 49)).lo=0 ↔ w (at80 j 49)=9
  low52Branch : (r (at80 j 52)).hi=0 →
    11≤w (at80 j 49) ∧ w (at80 j 49)≤12 ∧
    2≤w (at80 j 50) ∧ w (at80 j 50)≤4
  high52Branch : (r (at80 j 52)).hi=1 →
    (w (at80 j 49)=9 ∨ 13≤w (at80 j 49)) ∧
    6≤w (at80 j 50) ∧ w (at80 j 50)≤9

/-- One further actual Link gives the separated tail ranges. Final target
validity is explicit; no second-target high at48 is selected. -/
theorem zero_fifty_next_link
    (p q r s : Profile) (z w : Column) (j : Epoch)
    (hread : ZeroFiftyReadout p q r z j)
    (hnext : Link r w s) (hs : ∀ i : Time, Valid i.val (s i)) :
    NextReadout r s z w j := by
  have phase49 : ((49 : Fin 80).val%4)=1 := by
    change (49 : Nat)%4=1
    decide +kernel
  have phase50 : ((50 : Fin 80).val%4)=2 := by
    change (50 : Nat)%4=2
    decide +kernel
  have phase51 : ((51 : Fin 80).val%4)=3 := by
    change (51 : Nat)%4=3
    decide +kernel
  have phase52 : ((52 : Fin 80).val%4)=0 := by
    change (52 : Nat)%4=0
    decide +kernel
  have g49 : Step 1 ⟨0,1,0⟩ (w (at80 j 49))
      (w (at80 j 50)) (s (at80 j 49)) := by
    simpa only [phase49,hread.third49] using
      (zeroFiftyNextLinkAt _ _ _ hnext j (49 : Fin 80) (50 : Fin 80)
        (by change (49 : Nat)+1=50; omega))
  have g50 : Step 2 ⟨0,0,9⟩ (w (at80 j 50))
      (w (at80 j 51)) (s (at80 j 50)) := by
    simpa only [phase50,hread.third50] using
      (zeroFiftyNextLinkAt _ _ _ hnext j (50 : Fin 80) (51 : Fin 80)
        (by change (50 : Nat)+1=51; omega))
  have g51 : Step 3 ⟨1,1,0⟩ (w (at80 j 51))
      (w (at80 j 52)) (s (at80 j 51)) := by
    simpa only [phase51,hread.third51] using
      (zeroFiftyNextLinkAt _ _ _ hnext j (51 : Fin 80) (52 : Fin 80)
        (by change (51 : Nat)+1=52; omega))
  have g52 : Step 0 (r (at80 j 52)) (w (at80 j 52))
      (w (at80 j 53)) (s (at80 j 52)) := by
    simpa only [phase52] using
      (zeroFiftyNextLinkAt _ _ _ hnext j (52 : Fin 80) (53 : Fin 80)
        (by change (52 : Nat)+1=53; omega))
  obtain ⟨l49,u49,n49,l50,u50,n50,e49,e51,e52,b50,
      sl50,sd50,s51,sl52,b53,sl49,hlo,hhi⟩ :=
    local_next_tail
      (rl52 := hread.thirdLow52) (rd52 := hread.thirdDelay52)
      (zl53 := hread.coefficient53Lower) (zu53 := hread.coefficient53Upper)
      (h49 := g49) (h50 := g50) (h51 := g51) (h52 := g52)
      (v49 := (hs (at80 j 49)).2.1) (v50 := (hs (at80 j 50)).2.1)
      (v51 := (hs (at80 j 51)).2.1) (v52 := (hs (at80 j 52)).2.1)
  exact {
    coefficient49Lower := l49
    coefficient49Upper := u49
    coefficient49NotTen := n49
    coefficient50Lower := l50
    coefficient50Upper := u50
    coefficient50NotFive := n50
    coefficient49Balance := e49
    coefficient51 := e51
    coefficient52 := e52
    coefficient50Balance := b50
    targetLow50 := sl50
    targetDelay50 := sd50
    target51 := s51
    targetLow52 := sl52
    coefficient53Balance := b53
    targetLow49 := sl49
    low52Branch := hlo
    high52Branch := hhi
  }

/-- The fifth actual Link supplies validity of s. All supplied profiles
and columns remain the same; B=1 and the actual p-high50=0 are explicit. -/
theorem b_one_five_links_zero_fifty
    (B : Branches) (p q r s t : Profile) (y z w v : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hfourth : Link r w s) (hfifth : Link s v t)
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    NextReadout r s z w j := by
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (hfourth i).1
  have hs : ∀ i : Time, Valid i.val (s i) := fun i => (hfifth i).1
  have hread := b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hzero
  exact zero_fifty_next_link p q r s z w j hread hfourth hs

#print axioms zero_fifty_next_link
#print axioms b_one_five_links_zero_fifty
end Rec0Rotation.CompactDonorZeroFiftyNextLink
