import P196.NeutralNineCap.EightBulkEighteenSeventhRefinement
import P196.NeutralNineCap.EightBulkTwelveCornerSeventhRefinement
import P196.NeutralNineCap.EightBulkTenCornerSeventhRefinement

/-! New eighth-column restrictions pulled back from exact pending
phase-eleven seventh-column exclusions. All coordinates and low carries
belong to the SAME positive 304*k return. Width at least eight keeps the
eighth cap coordinate interior, including at the minimum width.

The four (p,ell) branches below are conditional, not a complete return
cover. The sharper C12 endpoint explicitly assumes the actual sixth
phase-eleven low carry is one. No pending provider is called accepted,
and no remaining scalar assignment is asserted realizable.

SOURCE_ONLY_UNCOMPILED. No compatible successor input map is asserted.
-/
namespace NeutralNineCap.EightBulkEighteenEighthCarryRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkPhaseNineSeventhProfile
open NeutralNineCap.EightBulkEighteenSeventhRefinement
open NeutralNineCap.EightBulkTwelveCornerSeventhRefinement
open NeutralNineCap.EightBulkTenCornerSeventhRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Actual low carry entering the eighth-last phase-nine cap cell. -/
def eighthLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (R 0).length

/-- Actual low carry entering the eighth-last phase-ten cap cell. -/
def eighthLastLowAtTen (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (R 0).length

/-- Actual low carry entering the seventh-last phase-eleven cap cell. -/
def seventhLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length)

/-- Necessary C12 eighth-cell correlations when p=1 and ell=1.
The arguments a,b,c are actual entering low carries at eighth9,
eighth10 and seventh11 respectively. -/
def TwelveOneEighthProfile (q a b c : Nat) : Prop :=
  (q=9 ∧ a=1 ∧ (b=0 ∨ c=0)) ∨
  (q=13 ∧ a=1) ∨
  (q=14 ∧ (a=0 ∨ b=0 ∨ c=0)) ∨ q=18

/-- Necessary C12 eighth-cell correlations when p=6 and ell=0. -/
def TwelveSixEighthProfile (q a : Nat) : Prop :=
  (q=3 ∧ a=1) ∨ (q=4 ∧ a=0) ∨ q=8 ∨ (q=9 ∧ a=0)

/-- Unconditional C12 carry restrictions in the p=1,ell=1 branch;
the final implication keeps the additional actual s=1 premise. -/
def TwelveOneRestrictions (q a b c s : Nat) : Prop :=
  (q=13 → a=1) ∧
  (q=17 → a=0 ∧ c=0) ∧
  (q=12 → a=1 → c=0) ∧
  ((q=9 ∨ q=14) → a=1 → b=1 → c=0) ∧
  (s=1 → TwelveOneEighthProfile q a b c)

/-- Unconditional C12 carry restrictions in the p=6,ell=0 branch. -/
def TwelveSixRestrictions (q a c s : Nat) : Prop :=
  (q=3 → a=1) ∧
  (q=7 → a=0 ∧ c=0) ∧
  (q=2 → a=1 → c=0) ∧
  (s=1 → TwelveSixEighthProfile q a)

/-- Four conditional pullbacks, with no assertion that these exhaust
returns. The C10 restrictions do not assume sixthLow11=1. -/
def EighthCarryProfile (p ell q a b c s : Nat) : Prop :=
  q≤18 ∧ a≤1 ∧ b≤1 ∧ c≤1 ∧
  ((p=1 ∧ ell=1) → TwelveOneRestrictions q a b c s) ∧
  ((p=6 ∧ ell=0) → TwelveSixRestrictions q a c s) ∧
  ((p=0 ∧ ell=1) →
    (q=9 → b=1 ∨ c=1) ∧ (q=14 → a=0 ∨ b=1 ∨ c=1)) ∧
  ((p=5 ∧ ell=0) → (q=9 → c=1))

private structure EighthTransport
    (p ell q a b c v w m z s C : Nat) : Prop where
  q_bound : q≤18
  a_bound : a≤1
  b_bound : b≤1
  c_bound : c≤1
  m_bound : m≤1
  linear : v=2*p+ell+1
  low9 : ell=(q+a)/10
  step9 : w=(q+a)%10+q%10
  low10 : m=(w+b)/10
  step10 : z=(v+m)%10+(w+(v+1)/10)%10
  low11 : s=(z+c)/10
  imageC : C=7+(v+m)/10+(v+1)%10

private theorem one_pullback (q a b c w m z s : Nat)
    (hq : q≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (he : (q+a)/10=1) (hw : w=(q+a)%10+q%10)
    (hm : m=(w+b)/10)
    (hz : z=(4+m)%10+w%10) (hs : s=(z+c)/10)
    (hn : ¬TwelveCorner z c) :
    TwelveOneRestrictions q a b c s := by
  unfold TwelveCorner at hn
  unfold TwelveOneRestrictions TwelveOneEighthProfile
  omega

private theorem six_pullback (q a b c w m z s : Nat)
    (hq : q≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (he : (q+a)/10=0) (hw : w=(q+a)%10+q%10)
    (hm : m=(w+b)/10)
    (hz : z=(13+m)%10+(w+1)%10) (hs : s=(z+c)/10)
    (hn : ¬TwelveCorner z c) :
    TwelveSixRestrictions q a c s := by
  unfold TwelveCorner at hn
  unfold TwelveSixRestrictions TwelveSixEighthProfile
  omega

private theorem zero_pullback (q a b c w m z : Nat)
    (hq : q≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (he : (q+a)/10=1) (hw : w=(q+a)%10+q%10)
    (hm : m=(w+b)/10) (hz : z=(2+m)%10+w%10)
    (hn : ¬TenCorner z c) :
    (q=9 → b=1 ∨ c=1) ∧ (q=14 → a=0 ∨ b=1 ∨ c=1) := by
  unfold TenCorner at hn
  omega

private theorem five_pullback (q a b c w m z : Nat)
    (hq : q≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (he : (q+a)/10=0) (hw : w=(q+a)%10+q%10)
    (hm : m=(w+b)/10) (hz : z=(11+m)%10+(w+1)%10)
    (hn : ¬TenCorner z c) :
    q=9 → c=1 := by
  unfold TenCorner at hn
  omega

private theorem branch_values (p ell m v C : Nat) (hm : m≤1)
    (hv : v=2*p+ell+1)
    (hC : C=7+(v+m)/10+(v+1)%10) :
    ((p=1 ∧ ell=1) → v=4 ∧ C=12) ∧
    ((p=6 ∧ ell=0) → v=13 ∧ C=12) ∧
    ((p=0 ∧ ell=1) → v=2 ∧ C=10) ∧
    ((p=5 ∧ ell=0) → v=11 ∧ C=10) := by
  omega

private theorem transport_profile
    (p ell q a b c v w m z s C : Nat)
    (tr : EighthTransport p ell q a b c v w m z s C)
    (no12 : C=12 → ¬TwelveCorner z c)
    (no10 : C=10 → ¬TenCorner z c) :
    EighthCarryProfile p ell q a b c s := by
  have values := branch_values p ell m v C tr.m_bound tr.linear tr.imageC
  refine ⟨tr.q_bound,tr.a_bound,tr.b_bound,tr.c_bound,?_,?_,?_,?_⟩
  · intro branch
    have selected := values.1 branch
    have he : (q+a)/10=1 := tr.low9.symm.trans branch.2
    have hz : z=(4+m)%10+w%10 := by
      simpa only [selected.1,Nat.add_zero] using tr.step10
    exact one_pullback q a b c w m z s tr.q_bound tr.a_bound tr.b_bound
      tr.c_bound he tr.step9 tr.low10 hz tr.low11 (no12 selected.2)
  · intro branch
    have selected := values.2.1 branch
    have he : (q+a)/10=0 := tr.low9.symm.trans branch.2
    have hz : z=(13+m)%10+(w+1)%10 := by
      simpa only [selected.1] using tr.step10
    exact six_pullback q a b c w m z s tr.q_bound tr.a_bound tr.b_bound
      tr.c_bound he tr.step9 tr.low10 hz tr.low11 (no12 selected.2)
  · intro branch
    have selected := values.2.2.1 branch
    have he : (q+a)/10=1 := tr.low9.symm.trans branch.2
    have hz : z=(2+m)%10+w%10 := by
      simpa only [selected.1,Nat.add_zero] using tr.step10
    exact zero_pullback q a b c w m z tr.q_bound tr.a_bound tr.b_bound
      tr.c_bound he tr.step9 tr.low10 hz (no10 selected.2)
  · intro branch
    have selected := values.2.2.2 branch
    have he : (q+a)/10=0 := tr.low9.symm.trans branch.2
    have hz : z=(11+m)%10+(w+1)%10 := by
      simpa only [selected.1] using tr.step10
    exact five_pullback q a b c w m z tr.q_bound tr.a_bound tr.b_bound
      tr.c_bound he tr.step9 tr.low10 hz (no10 selected.2)

private theorem high_seventeen_or_eighteen (x t e : Nat)
    (hx : x=17 ∨ x=18) (ht : t≤1) (he : e=(x+t)/10) : e=1 := by
  omega

private theorem high_before_small (p e : Nat) (hp : p≤8)
    (he : e=(p+1)/10) : e=0 := by
  omega

private theorem eighth_index_lt (j i : Nat) (hi : i≤7) : j+i<8+j := by
  omega

private theorem eighth_cap_index (w i : Nat) (hw : 8≤w) (hi : i≤7) :
    w+i=8+(w-(8-i)) := by
  omega

private theorem actual_eighth_cap
    (k : Nat) (R : Nat → List Nat) (hw : 8≤(R 0).length)
    (u i : Nat) (hi : i≤7) :
    cell (fullRow k R u) ((R 0).length+i)=capCell k R u (8-i) := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : (R 0).length+i=(word u).length+((R 0).length-(8-i)) := by
    rw [hb]
    exact eighth_cap_index (R 0).length i hw hi
  change (word u++periodicRow (304*k) R u).getD ((R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(8-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(8-i))

private theorem actual_eighth_transport
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    EighthTransport
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 9 8) (eighthLastLowAtNine k R) (eighthLastLowAtTen k R)
      (seventhLastLowAtEleven k R) (capCell k R 10 7) (capCell k R 10 8)
      (seventhLastLowAtTen k R) (capCell k R 11 7)
      (sixthLastLowAtEleven k R) (capCell k R 11 6) ∧
    capCell k R 11 5=9 ∧ capCell k R 11 4=6 ∧ capCell k R 11 3=6 ∧
    capCell k R 11 2=2 ∧ capCell k R 11 1=5 := by
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤8) hw
  have early := returning_phase_nine_ten_eighteen_seventh_early_profile
    k R hk h hw7 ha hb hc hd hy hq
  rcases early with ⟨_e9,_t11,a106,_a105,a115,a114,a113,a112,a111,profile⟩
  rcases profile with ⟨p8,linear,next,Cimage,_quotient,_lower,_upper,_four,_zero⟩
  let Q := fun u => fullRow k R u
  let j := (R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+j := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb0,hr,j]
  have inside (u i : Nat) (hi : i≤7) : j+i<(Q u).length := by
    rw [hlen]
    exact eighth_index_lt j i hi
  have cap (u i : Nat) (hi : i≤7) :
      A u i=capCell k R u (8-i) := actual_eighth_cap k R hw u i hi
  have low_bound (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have high_bound (u i : Nat) : H u i≤1 := by
    have hhi : (rightFrameAt u).highIn≤1 :=
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
    exact existingSeventhHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn (j+i) hhi
  have low (u i : Nat) (hi : i≤7) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn
      (j+i) (inside u i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have high (u i : Nat) (hi : i≤7) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn
      (j+i) (inside u i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have low9one : L 9 1=seventhLastLowAtNine k R := by
    change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn ((R 0).length+1)=_
    unfold seventhLastLowAtNine
    rw [Nat.add_comm (R 0).length 1]
  have low10one : L 10 1=seventhLastLowAtTen k R := by
    change lowAt (fullRow k R 10) (rightFrameAt 10).lowIn ((R 0).length+1)=_
    unfold seventhLastLowAtTen
    rw [Nat.add_comm (R 0).length 1]
  have low11one : L 11 1=seventhLastLowAtEleven k R := by
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn ((R 0).length+1)=_
    unfold seventhLastLowAtEleven
    rw [Nat.add_comm (R 0).length 1]
  have low11two : L 11 2=sixthLastLowAtEleven k R := by
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn ((R 0).length+2)=_
    unfold sixthLastLowAtEleven
    rw [Nat.add_comm (R 0).length 2]
  have high9two : H 9 2=1 :=
    high_seventeen_or_eighteen (A 9 2) (H 9 3) (H 9 2)
      (Or.inr ((cap 9 2 (by decide)).trans hq))
      (high_bound 9 3) (high 9 2 (by decide))
  have high9one : H 9 1=0 :=
    high_before_small (A 9 1) (H 9 1)
      (by simpa only [cap 9 1 (by decide)] using p8)
      (by simpa only [high9two] using high 9 1 (by decide))
  have high10two : H 10 2=1 :=
    high_seventeen_or_eighteen (A 10 2) (H 10 3) (H 10 2)
      (Or.inl ((cap 10 2 (by decide)).trans a106))
      (high_bound 10 3) (high 10 2 (by decide))
  have high10one : H 10 1=(A 10 1+1)/10 := by
    simpa only [high10two] using high 10 1 (by decide)
  have odd9 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := by
    have crop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have parity : ¬9%2=0 := by decide
    have positive : 0<j := Nat.lt_of_lt_of_le (by decide : 0<8) hw
    have hh := right_cap_interior_step 9 (j+0) (Q 9) (Q 10) (hedge 9)
      (by simpa only [Nat.add_zero] using positive) (inside 9 0 (by decide))
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 10 0 (by decide))
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_zero]
      using hh
  have even10 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := by
    have crop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have parity : 10%2=0 := by decide
    have predecessor : j+1-1=j := Nat.add_sub_cancel j 1
    have hh := right_cap_interior_step 10 (j+1) (Q 10) (Q 11) (hedge 10)
      (Nat.succ_pos j) (inside 10 1 (by decide))
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 11 1 (by decide))
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,predecessor,
      Nat.add_zero] using hh
  have qbound : capCell k R 9 8≤18 := by
    have hh := existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j+0)
    change A 9 0≤18 at hh
    simpa only [cap 9 0 (by decide)] using hh
  refine ⟨?_,a115,a114,a113,a112,a111⟩
  refine ⟨qbound,low_bound 9 0,low_bound 10 0,?_,?_,linear,?_,?_,?_,?_,?_,?_⟩
  · simpa only [low11one] using low_bound 11 1
  · simpa only [low10one] using low_bound 10 1
  · simpa only [low9one,cap 9 0 (by decide)] using low 9 0 (by decide)
  · simpa only [cap 10 0 (by decide),cap 9 0 (by decide),high9one,
      Nat.add_zero] using odd9
  · simpa only [low10one,cap 10 0 (by decide)] using low 10 0 (by decide)
  · simpa only [cap 11 1 (by decide),cap 10 1 (by decide),
      cap 10 0 (by decide),low10one,high10one] using even10
  · simpa only [low11two,cap 11 1 (by decide),low11one] using low 11 1 (by decide)
  · simpa only [next] using Cimage

/-- New actual eighth-cell carry restrictions. Each seventh-cell branch
is an implication, so this statement supplies no global branch cover. -/
theorem returning_phase_nine_eighteen_eighth_carry_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    EighthCarryProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R) (capCell k R 9 8)
      (eighthLastLowAtNine k R) (eighthLastLowAtTen k R)
      (seventhLastLowAtEleven k R) (sixthLastLowAtEleven k R) := by
  have data := actual_eighth_transport k R hk h hw ha hb hc hd hy hq
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤8) hw
  have no12 : capCell k R 11 6=12 →
      ¬TwelveCorner (capCell k R 11 7) (seventhLastLowAtEleven k R) := by
    intro hC corner
    exact returning_phase_eleven_twelve_seventh_corner_impossible k R hk h hw7
      hC data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2.1 data.2.2.2.2.2 corner
  have no10 : capCell k R 11 6=10 →
      ¬TenCorner (capCell k R 11 7) (seventhLastLowAtEleven k R) := by
    intro hC corner
    exact returning_phase_eleven_ten_seventh_corner_impossible k R hk h hw7
      hC data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2.1 data.2.2.2.2.2 corner
  exact transport_profile _ _ _ _ _ _ _ _ _ _ _ _ data.1 no12 no10

/-- The stronger eighth-cell alternatives retain the actual sixthLow11=1
hypothesis explicitly. The pending providers do not discharge it here. -/
theorem returning_phase_nine_eighteen_c12_eighth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 8≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (hs : sixthLastLowAtEleven k R=1)
    (branch :
      (capCell k R 9 7=1 ∧ seventhLastLowAtNine k R=1) ∨
      (capCell k R 9 7=6 ∧ seventhLastLowAtNine k R=0)) :
    (capCell k R 9 7=1 ∧ seventhLastLowAtNine k R=1 ∧
      TwelveOneEighthProfile (capCell k R 9 8) (eighthLastLowAtNine k R)
        (eighthLastLowAtTen k R) (seventhLastLowAtEleven k R)) ∨
    (capCell k R 9 7=6 ∧ seventhLastLowAtNine k R=0 ∧
      TwelveSixEighthProfile (capCell k R 9 8) (eighthLastLowAtNine k R)) := by
  have profile := returning_phase_nine_eighteen_eighth_carry_restrictions
    k R hk h hw ha hb hc hd hy hq
  rcases profile with ⟨_q,_a,_b,_c,one,six,_zero,_five⟩
  rcases branch with h1 | h6
  · have selected := one h1
    exact Or.inl ⟨h1.1,h1.2,selected.2.2.2.2 hs⟩
  · have selected := six h6
    exact Or.inr ⟨h6.1,h6.2,selected.2.2.2 hs⟩

#print axioms returning_phase_nine_eighteen_eighth_carry_restrictions
#print axioms returning_phase_nine_eighteen_c12_eighth_profile

end NeutralNineCap.EightBulkEighteenEighthCarryRefinement
