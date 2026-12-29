import P196.NeutralNineCap.EightBulkTwelveCornerEighthPredecessor
import P196.NeutralNineCap.EightBulkEighteenSeventhRefinement

/-! New ninth-column correlations for four selected C12 eighth corners.
All coordinates are actual scans of one SAME positive304*k return.
The four corners are explicit hypotheses, not a new complete cover.
The seventh-low11=1 hypothesis is retained. No surviving case is
asserted realizable, and no whole-return contradiction is claimed.

SOURCE_ONLY_UNCOMPILED. Both direct imports remain prospective.
-/
namespace NeutralNineCap.EightBulkEighteenNinthCarryRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkTwelveCornerEighthPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Actual low entering the ninth-last cap coefficient. -/
def ninthLow (k : Nat) (R : Nat → List Nat) (u : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn ((R 0).length-1)

def SelectedEighthCorner (p q a : Nat) : Prop :=
  (p=1 ∧ q=13 ∧ a=1) ∨
  (p=1 ∧ q=18 ∧ a=0) ∨
  (p=6 ∧ q=3 ∧ a=1) ∨
  (p=6 ∧ q=8 ∧ a=0)

def OneThirteenNinthProfile (r d b : Nat) : Prop :=
  (r=12 ∧ b=0) ∨ (r=13 ∧ d=0 ∧ b=0) ∨
  (r=14 ∧ d=0) ∨ (r=16 ∧ d=1 ∧ b=1) ∨
  (r=17 ∧ b=1) ∨ (r=18 ∧ d=1 ∧ b=1)

def OneEighteenNinthProfile (r d b : Nat) : Prop :=
  (r=2 ∧ b=0) ∨ (r=3 ∧ d=0 ∧ b=0) ∨
  (r=6 ∧ d=1 ∧ b=1) ∨ (r=7 ∧ b=1) ∨
  (r=8 ∧ d=1 ∧ b=1)

def SixThreeNinthProfile (r d b : Nat) : Prop :=
  (r=9 ∧ d=1) ∨ (r=12 ∧ d=1 ∧ b=0) ∨
  (r=13 ∧ b=0) ∨ (r=14 ∧ d=1) ∨
  (r=17 ∧ b=1) ∨ (r=18 ∧ d=0 ∧ b=1)

def SixEightNinthProfile (r d b : Nat) : Prop :=
  (r=2 ∧ d=1 ∧ b=0) ∨ (r=3 ∧ b=0) ∨ (r=7 ∧ b=1) ∨
  (r=8 ∧ d=0 ∧ b=1) ∨ (r=9 ∧ d=0 ∧ b=1)

def SelectedNinthProfile (p q a r d b : Nat) : Prop :=
  (p=1 ∧ q=13 ∧ a=1 ∧ OneThirteenNinthProfile r d b) ∨
  (p=1 ∧ q=18 ∧ a=0 ∧ OneEighteenNinthProfile r d b) ∨
  (p=6 ∧ q=3 ∧ a=1 ∧ SixThreeNinthProfile r d b) ∨
  (p=6 ∧ q=8 ∧ a=0 ∧ SixEightNinthProfile r d b)

private structure NinthTransport
    (p q a r d n U b ell v w m z C t : Nat) : Prop where
  r_bound : r≤18
  d_bound : d≤1
  n_bound : n≤1
  a_bound : a≤1
  b_bound : b≤1
  m_bound : m≤1
  low_ninth : a=(r+d)/10
  low_eighth : ell=(q+a)/10
  odd_ninth : U=(r+d)%10+(r+q/10)%10
  odd_eighth : w=(q+a)%10+q%10
  low_ten_ninth : b=(U+n)/10
  low_ten_eighth : m=(w+b)/10
  linear : v=2*p+ell+1
  seventh_image : z=(v+m)%10+(w+(v+1)/10)%10
  sixth_image : C=7+(v+m)/10+(v+1)%10
  eighth_image : t=(w+b)%10+(U+(w+(v+1)/10)/10)%10

private theorem profile_values (t d h13 : Nat)
    (hp : ElevenEighthPredecessorProfile t d h13) :
    t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18 := by
  unfold ElevenEighthPredecessorProfile at hp
  omega

private theorem one_thirteen_pullback (r d n U b t : Nat)
    (hr : r≤18) (hd : d≤1) (hn : n≤1) (hb : b≤1)
    (ha : (r+d)/10=1)
    (hU : U=(r+d)%10+(r+1)%10)
    (hB : b=(U+n)/10)
    (ht : t=(7+b)%10+U%10)
    (good : t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18) :
    OneThirteenNinthProfile r d b := by
  unfold OneThirteenNinthProfile
  omega

private theorem one_eighteen_pullback (r d n U b t : Nat)
    (hr : r≤18) (hd : d≤1) (hn : n≤1) (hb : b≤1)
    (ha : (r+d)/10=0)
    (hU : U=(r+d)%10+(r+1)%10)
    (hB : b=(U+n)/10)
    (ht : t=(16+b)%10+(U+1)%10)
    (good : t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18) :
    OneEighteenNinthProfile r d b := by
  unfold OneEighteenNinthProfile
  omega

private theorem six_three_pullback (r d n U b t : Nat)
    (hr : r≤18) (hd : d≤1) (hn : n≤1) (hb : b≤1)
    (ha : (r+d)/10=1)
    (hU : U=(r+d)%10+r%10)
    (hB : b=(U+n)/10)
    (ht : t=(7+b)%10+U%10)
    (good : t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18) :
    SixThreeNinthProfile r d b := by
  unfold SixThreeNinthProfile
  omega

private theorem six_eight_pullback (r d n U b t : Nat)
    (hr : r≤18) (hd : d≤1) (hn : n≤1) (hb : b≤1)
    (ha : (r+d)/10=0)
    (hU : U=(r+d)%10+r%10)
    (hB : b=(U+n)/10)
    (ht : t=(16+b)%10+(U+1)%10)
    (good : t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18) :
    SixEightNinthProfile r d b := by
  unfold SixEightNinthProfile
  omega

private theorem selected_outputs (p q a ell v w m z C b : Nat)
    (hb : b≤1) (hm : m≤1)
    (branch : SelectedEighthCorner p q a)
    (he : ell=(q+a)/10) (hv : v=2*p+ell+1)
    (hw : w=(q+a)%10+q%10) (hM : m=(w+b)/10)
    (hz : z=(v+m)%10+(w+(v+1)/10)%10)
    (hC : C=7+(v+m)/10+(v+1)%10) : z=11 ∧ C=12 := by
  unfold SelectedEighthCorner at branch
  rcases branch with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

private theorem selected_pullback
    (p q a r d n U b ell v w m z C t : Nat)
    (tr : NinthTransport p q a r d n U b ell v w m z C t)
    (branch : SelectedEighthCorner p q a)
    (good : t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18) :
    SelectedNinthProfile p q a r d b := by
  have he := tr.low_eighth
  have hv := tr.linear
  have hw := tr.odd_eighth
  unfold SelectedEighthCorner at branch
  rcases branch with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have veq : v=4 := by omega
    have weq : w=7 := by omega
    have out := one_thirteen_pullback r d n U b t tr.r_bound tr.d_bound
      tr.n_bound tr.b_bound tr.low_ninth.symm
      (by simpa only [Nat.add_zero] using tr.odd_ninth) tr.low_ten_ninth
      (by simpa only [veq,weq,Nat.add_zero] using tr.eighth_image) good
    exact Or.inl ⟨rfl,rfl,rfl,out⟩
  · have veq : v=4 := by omega
    have weq : w=16 := by omega
    have out := one_eighteen_pullback r d n U b t tr.r_bound tr.d_bound
      tr.n_bound tr.b_bound tr.low_ninth.symm
      (by simpa only [Nat.add_zero] using tr.odd_ninth) tr.low_ten_ninth
      (by simpa only [veq,weq,Nat.add_zero] using tr.eighth_image) good
    exact Or.inr (Or.inl ⟨rfl,rfl,rfl,out⟩)
  · have veq : v=13 := by omega
    have weq : w=7 := by omega
    have out := six_three_pullback r d n U b t tr.r_bound tr.d_bound
      tr.n_bound tr.b_bound tr.low_ninth.symm
      (by simpa only [Nat.add_zero] using tr.odd_ninth) tr.low_ten_ninth
      (by simpa only [veq,weq,Nat.add_zero] using tr.eighth_image) good
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,out⟩))
  · have veq : v=13 := by omega
    have weq : w=16 := by omega
    have out := six_eight_pullback r d n U b t tr.r_bound tr.d_bound
      tr.n_bound tr.b_bound tr.low_ninth.symm
      (by simpa only [Nat.add_zero] using tr.odd_ninth) tr.low_ten_ninth
      (by simpa only [veq,weq,Nat.add_zero] using tr.eighth_image) good
    exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl,out⟩)))

private theorem ninth_length_index (w : Nat) (hw : 9≤w) :
    8+w=9+(w-1) := by
  omega

private theorem ninth_index_lt (j i : Nat) (hi : i≤8) : j+i<9+j := by
  omega

private theorem ninth_cap_index (w i : Nat) (hw : 9≤w) (hi : i≤8) :
    w-1+i=8+(w-(9-i)) := by
  omega

private theorem ninth_anchor_one (w : Nat) (hw : 9≤w) : w-1+1=w := by
  omega

private theorem ninth_anchor_two (w : Nat) (hw : 9≤w) : w-1+2=1+w := by
  omega

private theorem ninth_anchor_positive (w : Nat) (hw : 9≤w) : 0<w-1 := by
  omega

private theorem high_large (a l : Nat)
    (ha : a=17 ∨ a=18) (hl : l≤1) : (a+l)/10=1 := by
  omega

private theorem high_small (p : Nat) (hp : p≤8) : (p+1)/10=0 := by
  omega

private theorem actual_ninth_cap
    (k : Nat) (R : Nat → List Nat) (hw : 9≤(R 0).length)
    (u i : Nat) (hi : i≤8) :
    cell (fullRow k R u) ((R 0).length-1+i)=capCell k R u (9-i) := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : (R 0).length-1+i=(word u).length+((R 0).length-(9-i)) := by
    rw [hb]
    exact ninth_cap_index (R 0).length i hw hi
  change (word u++periodicRow (304*k) R u).getD ((R 0).length-1+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(9-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(9-i))

private theorem actual_ninth_transport
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 9≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    NinthTransport
      (capCell k R 9 7) (capCell k R 9 8) (eighthLow k R 9)
      (capCell k R 9 9) (ninthLow k R 9) (ninthLow k R 10)
      (capCell k R 10 9) (eighthLow k R 10) (seventhLow k R 9)
      (capCell k R 10 7) (capCell k R 10 8) (seventhLow k R 10)
      (capCell k R 11 7) (capCell k R 11 6) (capCell k R 11 8) ∧
    capCell k R 11 5=9 ∧ capCell k R 11 4=6 ∧ capCell k R 11 3=6 ∧
    capCell k R 11 2=2 ∧ capCell k R 11 1=5 := by
  have hw7 : 7≤(R 0).length := Nat.le_trans (by decide : 7≤9) hw
  have early :=
    NeutralNineCap.EightBulkEighteenSeventhRefinement.returning_phase_nine_ten_eighteen_seventh_early_profile
      k R hk h hw7 ha hb hc hd hy hq
  rcases early with ⟨_e9,_t11,a106,_a105,a115,a114,a113,a112,a111,profile⟩
  rcases profile with ⟨p8,linear,next,Cimage,_quotient,_lower,_upper,_four,_zero⟩
  let Q := fun u => fullRow k R u
  let j := (R 0).length-1
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=9+j := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      ninth_length_index (R 0).length hw
  have inside (u i : Nat) (hi : i≤8) : j+i<(Q u).length := by
    rw [hlen]
    exact ninth_index_lt j i hi
  have cap (u i : Nat) (hi : i≤8) :
      A u i=capCell k R u (9-i) := actual_ninth_cap k R hw u i hi
  have low_bound (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have high_bound (u i : Nat) : H u i≤1 := by
    have hi : (rightFrameAt u).highIn≤1 :=
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
    exact existingC12PredecessorHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn (j+i) hi
  have low (u i : Nat) (hi : i≤8) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn
      (j+i) (inside u i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have high (u i : Nat) (hi : i≤8) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn
      (j+i) (inside u i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have low_eighth (u : Nat) : L u 1=eighthLow k R u := by
    change lowAt (Q u) (rightFrameAt u).lowIn ((R 0).length-1+1)=_
    rw [ninth_anchor_one (R 0).length hw] <;> rfl
  have low_seventh (u : Nat) : L u 2=seventhLow k R u := by
    change lowAt (Q u) (rightFrameAt u).lowIn ((R 0).length-1+2)=_
    rw [ninth_anchor_two (R 0).length hw] <;> rfl
  have high9three : H 9 3=1 :=
    (high 9 3 (by decide)).trans
      (high_large _ _ (Or.inr ((cap 9 3 (by decide)).trans hq)) (high_bound 9 4))
  have high9two : H 9 2=0 :=
    (high 9 2 (by decide)).trans
      (by rw [high9three]
          exact high_small _ (by simpa only [cap 9 2 (by decide)] using p8))
  have high9one : H 9 1=A 9 1/10 := by
    simpa only [high9two,Nat.add_zero] using high 9 1 (by decide)
  have high10three : H 10 3=1 :=
    (high 10 3 (by decide)).trans
      (high_large _ _ (Or.inl ((cap 10 3 (by decide)).trans a106))
        (high_bound 10 4))
  have high10two : H 10 2=(A 10 2+1)/10 := by
    simpa only [high10three] using high 10 2 (by decide)
  have high10one : H 10 1=(A 10 1+(A 10 2+1)/10)/10 := by
    simpa only [high10two] using high 10 1 (by decide)
  have odd9 (i : Nat) (hi : i≤8) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have crop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have parity : ¬9%2=0 := by decide
    have positive : 0<j := ninth_anchor_positive (R 0).length hw
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10) (hedge 9)
      (Nat.lt_of_lt_of_le positive (Nat.le_add_right j i)) (inside 9 i hi)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 10 i hi)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_assoc]
      using hh
  have even10 (i : Nat) (hi : 1≤i) (hi8 : i≤8) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have crop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have parity : 10%2=0 := by decide
    have predecessor : j+i-1=j+(i-1) :=
      existingCarry06PredecessorIndex j i hi
    have positive : 0<j := ninth_anchor_positive (R 0).length hw
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11) (hedge 10)
      (Nat.lt_of_lt_of_le positive (Nat.le_add_right j i)) (inside 10 i hi8)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact inside 11 i hi8)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,predecessor]
      using hh
  have r_bound : capCell k R 9 9≤18 := by
    have hh := existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j+0)
    change A 9 0≤18 at hh
    simpa only [cap 9 0 (by decide)] using hh
  refine ⟨?_,a115,a114,a113,a112,a111⟩
  refine ⟨r_bound,low_bound 9 0,low_bound 10 0,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    linear,?_,?_,?_⟩
  · simpa only [low_eighth] using low_bound 9 1
  · simpa only [low_eighth] using low_bound 10 1
  · simpa only [low_seventh] using low_bound 10 2
  · simpa only [low_eighth,cap 9 0 (by decide)] using low 9 0 (by decide)
  · simpa only [low_seventh,low_eighth,cap 9 1 (by decide)]
      using low 9 1 (by decide)
  · simpa only [cap 10 0 (by decide),cap 9 0 (by decide),
      high9one,cap 9 1 (by decide)] using odd9 0 (by decide)
  · simpa only [cap 10 1 (by decide),cap 9 1 (by decide),low_eighth,
      high9two,Nat.add_zero] using odd9 1 (by decide)
  · simpa only [low_eighth,cap 10 0 (by decide)] using low 10 0 (by decide)
  · simpa only [low_seventh,low_eighth,cap 10 1 (by decide)]
      using low 10 1 (by decide)
  · simpa only [cap 11 2 (by decide),cap 10 2 (by decide),
      high10two,cap 10 1 (by decide),low_seventh]
      using even10 2 (by decide) (by decide)
  · simpa only [next] using Cimage
  · simpa only [cap 11 1 (by decide),cap 10 1 (by decide),
      high10one,cap 10 0 (by decide),cap 10 2 (by decide),low_eighth]
      using even10 1 (by decide) (by decide)

/-- Conditional pullback into the actual ninth phase-nine cell. The
selected eighth corners and actual seventhLow11=1 remain explicit. -/
theorem returning_phase_nine_eighteen_selected_ninth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 9≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (hcarry : seventhLow k R 11=1)
    (branch : SelectedEighthCorner
      (capCell k R 9 7) (capCell k R 9 8) (eighthLow k R 9)) :
    SelectedNinthProfile (capCell k R 9 7) (capCell k R 9 8)
      (eighthLow k R 9) (capCell k R 9 9) (ninthLow k R 9) (eighthLow k R 10) ∧
    ElevenEighthPredecessorProfile (capCell k R 11 8)
      (eighthLow k R 11) (seventhLow k R 13) := by
  have data := actual_ninth_transport k R hk h hw ha hb hc hd hy hq
  have tr := data.1
  have out := selected_outputs _ _ _ _ _ _ _ _ _ _
    tr.b_bound tr.m_bound branch tr.low_eighth tr.linear tr.odd_eighth
    tr.low_ten_eighth tr.seventh_image tr.sixth_image
  have hw8 : 8≤(R 0).length := Nat.le_trans (by decide : 8≤9) hw
  have late := returning_phase_eleven_twelve_seventh_eleven_eighth_profile
    k R hk h hw8 out.1 out.2 data.2.1 data.2.2.1 data.2.2.2.1
    data.2.2.2.2.1 data.2.2.2.2.2 hcarry
  exact ⟨selected_pullback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    tr branch (profile_values _ _ _ late),late⟩

#print axioms returning_phase_nine_eighteen_selected_ninth_profile

end NeutralNineCap.EightBulkEighteenNinthCarryRefinement
