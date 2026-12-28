import P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement

/-! A new left-neighbor restriction on the SAME complete positive 304*k return.
The last four phase-nine cap cells are assumed to be [6,10,10,6].
The old phase-nine relation supplies the entering bit of the fifth cell.
The old phase-eleven theorem supplies the correlated coefficient AND carry;
its carry projection alone is insufficient for the y=14 branch.

The new conclusion constrains the sixth cell and retains useful actual bits
in phases ten and eleven. No clock, equal-pair supplier, independent history,
or realization of any surviving alternative is assumed.

SOURCE ONLY. The repaired PhaseElevenTailRestriction, CarryRefinement,
and this consumer are not yet accepted in a compatible native context.
-/
namespace NeutralNineCap.EightBulkPhaseNineSixthProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/- Sixth03 reuses the exact compiled Carry08 arithmetic declarations.
The current consumer remains source-only; no runtime improvement is asserted. -/
macro "existingSixth03ReverseNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.carry06_late_reverse9))

macro "existingSixth03RowTen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.carry06_late_row10))

macro "existingSixth03RowEleven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.carry06_late_row11))

/-- The actual carry entering the sixth-last phase-nine cap cell.
For width at least six, 2+w=8+(w-6). -/
def sixthLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (2+(R 0).length)

/-- The actual carry entering the sixth-last phase-ten cap cell. -/
def sixthLastLowAtTen (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (2+(R 0).length)

/-- The actual carry entering the fifth-last phase-eleven cap cell. -/
def fifthLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (3+(R 0).length)

/-- Necessary correlated alternatives, not a list of realized histories.
Here y,c are the phase-nine fifth cell and its entering bit; q,e are
the sixth cell and its entering bit; f,t are the actual later bits above. -/
def UpperSixthProfile (y c q e f t : Nat) : Prop :=
  (y=10 →
    ((q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) ∧
    ((q=13 ∨ (q=18 ∧ e=0)) → t=1)) ∧
  (y=15 →
    ((q=3 ∧ e=1) ∨ q=8) ∧
    ((q=3 ∨ (q=8 ∧ e=0)) → t=1)) ∧
  (y=9 → c=1 →
    9≤q ∧ q≤14 ∧ (q=9 → e=1) ∧
    ((q=9 ∨ (q=14 ∧ e=1)) → f=0 ∧ t=1)) ∧
  (y=14 →
    9≤q ∧ q≤14 ∧ (q=9 → e=1) ∧ (q=14 → e=0) ∧
    (q=14 → f=0 ∧ t=1))

private theorem sixth03_selected_carries
    (y c : Nat)
    (oldRelation :
      (c=0 ∧ ((y≤9 ∧ y≠2 ∧ y≠4 ∧ y≠7) ∨ y=15)) ∨
      (c=1 ∧ ((y≤10 ∧ y≠2 ∧ y≠6 ∧ y≠8) ∨ y=14))) :
    (y=10 → c=1) ∧ (y=15 → c=0) ∧ (y=14 → c=1) := by
  refine ⟨?_,?_,?_⟩
  · intro hy
    rcases oldRelation with h0 | h1 <;> omega
  · intro hy
    rcases oldRelation with h0 | h1 <;> omega
  · intro hy
    rcases oldRelation with h0 | h1 <;> omega

private theorem sixth03_thirteen_carry (m : Nat) (_hm : m≤1) :
    (13+m)/10=1 := by
  omega

private theorem sixth03_ten_images
    (v f s Y t : Nat)
    (_hv : v≤18) (_hf : f≤1) (_hs : s≤1) (_ht : t≤1)
    (_hnext : s=(v+f)/10)
    (_hY : Y=(1+s)%10+v%10)
    (_hlate : (Y+t)/10=1) :
    v=8 ∨ v=9 ∨ v=17 ∨ v=18 := by
  by_cases small : v<10 <;> omega

private theorem sixth03_fifteen_images
    (v f s Y t : Nat)
    (_hv : v≤18) (_hf : f≤1) (_hs : s≤1) (_ht : t≤1)
    (_hnext : s=(v+f)/10)
    (_hY : Y=(10+s)%10+(v+1)%10)
    (_hlate : (Y+t)/10=1) :
    v=8 ∨ v=17 ∨ v=18 := by
  by_cases small : v<9
  · omega
  · by_cases boundary : v=9 <;> omega

private theorem ten_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+(q+1)%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(1+s)%10+v%10)
    (hlate : (Y+t)/10=1) :
    (((q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) ∧
      ((q=13 ∨ (q=18 ∧ e=0)) → t=1)) := by
  have images : v=8 ∨ v=9 ∨ v=17 ∨ v=18 :=
    sixth03_ten_images v f s Y t hv hf hs ht hnext hY hlate
  have lower : 10≤q := by
    apply Classical.byContradiction
    intro hn
    have fixed : q=9 ∧ e=1 ∧ v=0 := by omega
    omega
  have reverseQuotient : (q+1)/10=1 := by omega
  have linear : v+20=2*q+e+1 := by omega
  have values : (q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18 := by
    rcases images with h8 | h9 | h17 | h18 <;> omega
  refine ⟨values,?_⟩
  intro selected
  rcases selected with h13 | h18
  · have trace : e=1 ∧ v=8 ∧ s=0 ∧ Y=9 := by omega
    omega
  · have trace : v=17 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem fifteen_sixth_fiber
    (q e v f s Y t : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (hcarry : (q+e)/10=0)
    (himage : v=(q+e)%10+(q+1)%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(10+s)%10+(v+1)%10)
    (hlate : (Y+t)/10=1) :
    (((q=3 ∧ e=1) ∨ q=8) ∧
      ((q=3 ∨ (q=8 ∧ e=0)) → t=1)) := by
  have images : v=8 ∨ v=17 ∨ v=18 :=
    sixth03_fifteen_images v f s Y t hv hf hs ht hnext hY hlate
  have upper : q≤8 := by
    apply Classical.byContradiction
    intro hn
    have fixed : q=9 ∧ e=0 ∧ v=9 := by omega
    omega
  have reverseQuotient : (q+1)/10=0 := by omega
  have linear : v=2*q+e+1 := by omega
  have values : (q=3 ∧ e=1) ∨ q=8 := by
    rcases images with h8 | h17 | h18 <;> omega
  refine ⟨values,?_⟩
  intro selected
  rcases selected with h3 | h8
  · have trace : e=1 ∧ v=8 ∧ s=0 ∧ Y=9 := by omega
    omega
  · have trace : v=17 ∧ s=1 ∧ Y=9 := by omega
    omega

private theorem zero_prefix_sixth_fiber
    (q e v f h : Nat)
    (hq : q≤18) (he : e≤1) (hh : h≤1)
    (hcarry : (q+e)/10=1)
    (himage : v=(q+e)%10+(q+h)%10)
    (hzero : (v+f)/10=0) :
    9≤q ∧ q≤14 ∧ (q=9 → e=1) ∧ (h=1 → q=14 → e=0) := by
  have hv : v≤9 := by omega
  have lower : 9≤q := by omega
  have upper : q≤14 := by
    apply Classical.byContradiction
    intro hn
    have hq15 : 15≤q := by omega
    have reverseQuotient : (q+h)/10=1 := by omega
    have linear : v+20=2*q+e+h := by omega
    omega
  refine ⟨lower,upper,?_,?_⟩
  · intro hq9
    omega
  · intro hh1 hq14
    omega

private theorem zero_prefix_nine_image
    (v f Y t : Nat) (ht : t≤1)
    (hv : v=9) (hzero : (v+f)/10=0)
    (hY : Y=9+(v+1)%10) (hlate : (Y+t)/10=1) :
    f=0 ∧ t=1 := by
  omega

/-- This uses the correlated coefficient/carry supplier, not merely l=1.
For p=9 it forces the actual intermediate bit s=0. -/
private theorem upper_correlated_carry
    (a l s p : Nat) (hs : s≤1)
    (hp : p=1 ∨ p=9 ∨ p=10)
    (ha : a=4+(p+s)/10+(p+1)%10)
    (hcorr : (a=0 ∧ l=0) ∨ (a=2 ∧ l=0) ∨
      (a=4 ∧ l=1) ∨ (a=6 ∧ l=1)) :
    l=1 ∧ (p=9 → s=0) := by
  rcases hp with h1 | h9 | h10 <;>
    rcases hcorr with h0 | h2 | h4 | h6 <;> omega

private theorem profile_of_actual_edges
    (q y e c v p f s Y t a l m : Nat)
    (hq : q≤18) (he : e≤1) (hv : v≤18)
    (hf : f≤1) (hs : s≤1) (ht : t≤1)
    (low9 : c=(q+e)/10)
    (low95 : m=(y+c)/10)
    (oddq : v=(q+e)%10+(q+y/10)%10)
    (oddy : p=(y+c)%10+y%10)
    (low10 : s=(v+f)/10)
    (evenp : Y=(p+s)%10+(v+(p+1)/10)%10)
    (low11 : l=(Y+t)/10)
    (rowa : a=3+m+(p+s)/10+(p+1)%10)
    (oldRelation :
      (c=0 ∧ ((y≤9 ∧ y≠2 ∧ y≠4 ∧ y≠7) ∨ y=15)) ∨
      (c=1 ∧ ((y≤10 ∧ y≠2 ∧ y≠6 ∧ y≠8) ∨ y=14)))
    (correlated : m=1 →
      (a=0 ∧ l=0) ∨ (a=2 ∧ l=0) ∨ (a=4 ∧ l=1) ∨ (a=6 ∧ l=1)) :
    UpperSixthProfile y c q e f t := by
  have selectedCarries := sixth03_selected_carries y c oldRelation
  have c10 : y=10 → c=1 := selectedCarries.1
  have c15 : y=15 → c=0 := selectedCarries.2.1
  have c14 : y=14 → c=1 := selectedCarries.2.2
  unfold UpperSixthProfile
  refine ⟨?_,?_,?_,?_⟩
  · intro hy
    have hc : c=1 := c10 hy
    have hm : m=1 := by simpa only [hy,hc] using low95
    have hp : p=1 := by simpa only [hy,hc] using oddy
    have ha : a=4+(p+s)/10+(p+1)%10 := by simpa only [hm] using rowa
    have supplied := upper_correlated_carry a l s p hs (Or.inl hp) ha (correlated hm)
    have hcarry : (q+e)/10=1 := low9.symm.trans hc
    have himage : v=(q+e)%10+(q+1)%10 := by simpa [hy] using oddq
    have hY : Y=(1+s)%10+v%10 := by simpa [hp] using evenp
    have hlate : (Y+t)/10=1 := low11.symm.trans supplied.1
    exact ten_sixth_fiber q e v f s Y t hq he hv hf hs ht
      hcarry himage low10 hY hlate
  · intro hy
    have hc : c=0 := c15 hy
    have hm : m=1 := by simpa only [hy,hc] using low95
    have hp : p=10 := by simpa only [hy,hc] using oddy
    have ha : a=4+(p+s)/10+(p+1)%10 := by simpa only [hm] using rowa
    have supplied := upper_correlated_carry a l s p hs
      (Or.inr (Or.inr hp)) ha (correlated hm)
    have hcarry : (q+e)/10=0 := low9.symm.trans hc
    have himage : v=(q+e)%10+(q+1)%10 := by simpa [hy] using oddq
    have hY : Y=(10+s)%10+(v+1)%10 := by simpa [hp] using evenp
    have hlate : (Y+t)/10=1 := low11.symm.trans supplied.1
    exact fifteen_sixth_fiber q e v f s Y t hq he hv hf hs ht
      hcarry himage low10 hY hlate
  · intro hy hc
    have hm : m=1 := by simpa only [hy,hc] using low95
    have hp : p=9 := by simpa only [hy,hc] using oddy
    have ha : a=4+(p+s)/10+(p+1)%10 := by simpa only [hm] using rowa
    have supplied := upper_correlated_carry a l s p hs
      (Or.inr (Or.inl hp)) ha (correlated hm)
    have hs0 : s=0 := supplied.2 hp
    have hcarry : (q+e)/10=1 := low9.symm.trans hc
    have himage : v=(q+e)%10+(q+0)%10 := by simpa [hy] using oddq
    have hzero : (v+f)/10=0 := low10.symm.trans hs0
    have bounds := zero_prefix_sixth_fiber q e v f 0 hq he (by decide)
      hcarry himage hzero
    have hY : Y=9+(v+1)%10 := by simpa [hp,hs0] using evenp
    have hlate : (Y+t)/10=1 := low11.symm.trans supplied.1
    refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,?_⟩
    intro selected
    have hv9 : v=9 := by
      rcases selected with h9 | h14
      · have he1 : e=1 := bounds.2.2.1 h9
        simpa only [h9,he1] using himage
      · simpa only [h14.1,h14.2] using himage
    exact zero_prefix_nine_image v f Y t ht hv9 hzero hY hlate
  · intro hy
    have hc : c=1 := c14 hy
    have hm : m=1 := by simpa only [hy,hc] using low95
    have hp : p=9 := by simpa only [hy,hc] using oddy
    have ha : a=4+(p+s)/10+(p+1)%10 := by simpa only [hm] using rowa
    have supplied := upper_correlated_carry a l s p hs
      (Or.inr (Or.inl hp)) ha (correlated hm)
    have hs0 : s=0 := supplied.2 hp
    have hcarry : (q+e)/10=1 := low9.symm.trans hc
    have himage : v=(q+e)%10+(q+1)%10 := by simpa [hy] using oddq
    have hzero : (v+f)/10=0 := low10.symm.trans hs0
    have bounds := zero_prefix_sixth_fiber q e v f 1 hq he (by decide)
      hcarry himage hzero
    have hY : Y=9+(v+1)%10 := by simpa [hp,hs0] using evenp
    have hlate : (Y+t)/10=1 := low11.symm.trans supplied.1
    refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2 rfl,?_⟩
    intro hq14
    have he0 : e=0 := bounds.2.2.2 rfl hq14
    have hv9 : v=9 := by simpa only [hq14,he0] using himage
    exact zero_prefix_nine_image v f Y t ht hv9 hzero hY hlate

/-- The new sixth-cell profile holds on one and the same complete return.
All six values passed to UpperSixthProfile are actual cells or prefix carries.
The theorem needs width at least six; it makes no width-three/four claim. -/
theorem returning_phase_nine_upper_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    UpperSixthProfile
      (capCell k R 9 5) (fifthLastLowAtNine k R)
      (capCell k R 9 6) (sixthLastLowAtNine k R)
      (sixthLastLowAtTen k R) (fifthLastLowAtEleven k R) := by
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 2 (R 0).length 6 (by decide))
  have hcap (u i : Nat) (hi : i≤5) : A u i=capCell k R u (6-i) := by
    have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(6-i)) := by
      rw [hb0]
      exact existingCarry06CapIndex 2 (R 0).length 6 i (by decide) hw
        (Nat.le_trans hi (by decide : 5≤6))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(6-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(6-i))
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 6=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+6)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 6=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 6=1 := by rw [hhighEnd] <;> rfl
  have hodd9 (i : Nat) (hi : i≤5) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hparity : ¬9%2=0 := by decide
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_false,Nat.add_assoc]
      using hh
  have heven10 (i : Nat) (hi : 1≤i) (hi5 : i≤5) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hparity : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi5)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi5)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_true,hj] using hh
  have cap92 : A 9 2=capCell k R 9 4 := hcap 9 2 (by decide)
  have cap93 : A 9 3=capCell k R 9 3 := hcap 9 3 (by decide)
  have cap94 : A 9 4=capCell k R 9 2 := hcap 9 4 (by decide)
  have cap95 : A 9 5=capCell k R 9 1 := hcap 9 5 (by decide)
  have start : A 9 2=6 ∧ A 9 3=10 ∧ A 9 4=10 ∧ A 9 5=6 :=
    ⟨cap92.trans ha,cap93.trans hb,cap94.trans hc,cap95.trans hd⟩
  have l92 : L 9 2≤1 := hL 9 2
  have l93 : L 9 3≤1 := hL 9 3
  have l94 : L 9 4≤1 := hL 9 4
  have l95 : L 9 5≤1 := hL 9 5
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have lo93 : L 9 4=(A 9 3+L 9 3)/10 := hlow 9 3 (by decide)
  have lo94 : L 9 5=(A 9 4+L 9 4)/10 := hlow 9 4 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have hi94 : H 9 4=(A 9 4+H 9 5)/10 := hhigh 9 4 (by decide)
  have hi95 : H 9 5=(A 9 5+H 9 6)/10 := hhigh 9 5 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
    hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
    hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 :=
    hodd9 3 (by decide)
  have od94 : A 10 4=(A 9 4+L 9 4)%10+(A 9 4+H 9 5)%10 :=
    hodd9 4 (by decide)
  have od95 : A 10 5=(A 9 5+L 9 5)%10+(A 9 5+H 9 6)%10 :=
    hodd9 5 (by decide)
  have reverse9 : H 9 2=0 ∧ H 9 3=1 :=
    existingSixth03ReverseNine (A 9 2) (A 9 3) (A 9 4) (A 9 5)
      (H 9 6) (H 9 2) (H 9 3) (H 9 4) (H 9 5)
      start h9 hi92 hi93 hi94 hi95
  have reverse91 : H 9 1=A 9 1/10 := by
    simpa only [reverse9.1,Nat.add_zero] using hi91
  have row10 : A 10 2=13+L 9 2 ∧ A 10 3=1 ∧ A 10 4=1 ∧ A 10 5=13 :=
    existingSixth03RowTen (A 9 2) (A 9 3) (A 9 4) (A 9 5) (H 9 6)
      (L 9 2) (L 9 3) (L 9 4) (L 9 5)
      (H 9 2) (H 9 3) (H 9 4) (H 9 5)
      (A 10 2) (A 10 3) (A 10 4) (A 10 5)
      start h9 l92 l93 l94 lo92 lo93 lo94 hi92 hi93 hi94 hi95
      od92 od93 od94 od95
  have l102 : L 10 2≤1 := hL 10 2
  have l103 : L 10 3≤1 := hL 10 3
  have l104 : L 10 4≤1 := hL 10 4
  have l105 : L 10 5≤1 := hL 10 5
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have lo103 : L 10 4=(A 10 3+L 10 3)/10 := hlow 10 3 (by decide)
  have lo104 : L 10 5=(A 10 4+L 10 4)/10 := hlow 10 4 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have hi104 : H 10 4=(A 10 4+H 10 5)/10 := hhigh 10 4 (by decide)
  have hi105 : H 10 5=(A 10 5+H 10 6)/10 := hhigh 10 5 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
    heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 :=
    heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 :=
    heven10 3 (by decide) (by decide)
  have ev104 : A 11 4=(A 10 4+L 10 4)%10+(A 10 3+H 10 4)%10 :=
    heven10 4 (by decide) (by decide)
  have ev105 : A 11 5=(A 10 5+L 10 5)%10+(A 10 4+H 10 5)%10 :=
    heven10 5 (by decide) (by decide)
  have high105 : H 10 5=1 := by
    simpa only [row10.2.2.2,h10] using hi105
  have high104 : H 10 4=0 := by
    simpa only [row10.2.2.1,high105] using hi104
  have high103 : H 10 3=0 := by
    simpa only [row10.2.1,high104] using hi103
  have reverse10 : H 10 2=1 := by
    rw [hi102,row10.1,high103,Nat.add_zero]
    exact sixth03_thirteen_carry (L 9 2) l92
  have reverse101 : H 10 1=(A 10 1+1)/10 := by
    simpa only [reverse10] using hi101
  have row11Trace :
      A 11 2=3+L 9 2+L 10 2+(A 10 1+1)%10 ∧
      A 11 3=5+L 9 2 ∧ A 11 4=2 ∧ A 11 5=5 :=
    existingSixth03RowEleven (A 10 2) (L 9 2) (A 10 3) (A 10 4) (A 10 5)
      (H 10 6) (L 10 2) (L 10 3) (L 10 4) (L 10 5)
      (H 10 2) (H 10 3) (H 10 4) (H 10 5)
      (A 11 2) (A 11 3) (A 11 4) (A 11 5) (A 10 1)
      row10 h10 l102 l103 l104 l105 lo102 lo103 lo104
      hi102 hi103 hi104 hi105 ev102 ev103 ev104 ev105 l92
  have rowa : A 11 2=3+L 9 2+(A 10 1+L 10 1)/10+(A 10 1+1)%10 := by
    simpa only [lo101] using row11Trace.1
  have row11 : A 11 3=5+L 9 2 ∧ A 11 4=2 ∧ A 11 5=5 := row11Trace.2
  have oddq : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+A 9 1/10)%10 := by
    simpa only [reverse91] using od90
  have oddy : A 10 1=(A 9 1+L 9 1)%10+A 9 1%10 := by
    simpa only [reverse9.1,Nat.add_zero] using od91
  have evenp : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+(A 10 1+1)/10)%10 := by
    simpa only [reverse101] using ev101
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have cy : A 9 1=capCell k R 9 5 := hcap 9 1 (by decide)
  have cq : A 9 0=capCell k R 9 6 := hcap 9 0 (by decide)
  have cc : L 9 1=fifthLastLowAtNine k R := by
    have hj : j+1=3+(R 0).length := Nat.add_right_comm 2 (R 0).length 1
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j+1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have ce : L 9 0=sixthLastLowAtNine k R := rfl
  have cf : L 10 0=sixthLastLowAtTen k R := rfl
  have ct : L 11 1=fifthLastLowAtEleven k R := by
    have hj : j+1=3+(R 0).length := Nat.add_right_comm 2 (R 0).length 1
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+1)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (3+(R 0).length)
    rw [hj]
  have cap112 : A 11 2=capCell k R 11 4 := hcap 11 2 (by decide)
  have cap113 : A 11 3=capCell k R 11 3 := hcap 11 3 (by decide)
  have cap114 : A 11 4=capCell k R 11 2 := hcap 11 4 (by decide)
  have cap115 : A 11 5=capCell k R 11 1 := hcap 11 5 (by decide)
  have low112 : L 11 2=fourthLastLowAtEleven k R := by
    have hj : j+2=4+(R 0).length := Nat.add_right_comm 2 (R 0).length 2
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+2)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (4+(R 0).length)
    rw [hj]
  have oldRelation :
      (L 9 1=0 ∧ ((A 9 1≤9 ∧ A 9 1≠2 ∧ A 9 1≠4 ∧ A 9 1≠7) ∨ A 9 1=15)) ∨
      (L 9 1=1 ∧ ((A 9 1≤10 ∧ A 9 1≠2 ∧ A 9 1≠6 ∧ A 9 1≠8) ∨ A 9 1=14)) := by
    have old := returning_phase_nine_fifth_last_late_twenty_relation
      k R hk h (Nat.le_trans (by decide : 5≤6) hw) ha hb hc hd
    simpa only [←cy,←cc] using old
  have late := returning_phase_eleven_late_twenty_restrictions k R hk h
    (Nat.le_trans (by decide : 4≤6) hw) (by rw [←cap114]; exact row11.2.1)
    (by rw [←cap115]; exact row11.2.2)
  have correlated (hm : L 9 2=1) :
      (A 11 2=0 ∧ L 11 2=0) ∨ (A 11 2=2 ∧ L 11 2=0) ∨
      (A 11 2=4 ∧ L 11 2=1) ∨ (A 11 2=6 ∧ L 11 2=1) := by
    have hb6 : capCell k R 11 3=6 :=
      cap113.symm.trans (by simpa only [hm] using row11.1)
    have supplied := late.2 hb6
    simpa only [←cap112,←low112] using supplied
  have result := profile_of_actual_edges
    (A 9 0) (A 9 1) (L 9 0) (L 9 1)
    (A 10 0) (A 10 1) (L 10 0) (L 10 1)
    (A 11 1) (L 11 1) (A 11 2) (L 11 2) (L 9 2)
    (hA 9 0) (hL 9 0) (hA 10 0) (hL 10 0) (hL 10 1) (hL 11 1)
    lo90 lo91 oddq oddy lo100 evenp lo111 rowa oldRelation correlated
  simpa only [cy,cc,cq,ce,cf,ct] using result

#print axioms returning_phase_nine_upper_sixth_profile

end NeutralNineCap.EightBulkPhaseNineSixthProfile
