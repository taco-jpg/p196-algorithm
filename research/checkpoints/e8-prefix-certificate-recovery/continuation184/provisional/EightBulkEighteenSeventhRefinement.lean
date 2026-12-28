import P196.NeutralNineCap.EightBulkUpperTailTenRefinement
import P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile

/-! New seventh-cell correlations in the phase-nine sixth-eighteen arm.
All cells and carries are on the SAME positive 304*k returning trace.
The supplied phase-nine last four cells and fifth-ten/sixth-eighteen
hypotheses remain explicit, with width at least seven.

The first endpoint uses accepted UpperTail and Seventh interfaces.
The second endpoint additionally assumes the actual fifth phase-twelve
low carry is zero. It does not import or assume acceptance of the pending
generic phase-eleven-nine theorem that could discharge that premise.

This new source is UNCOMPILED. No surviving case is asserted realizable,
and no successful combined runtime input map is asserted.
-/
namespace NeutralNineCap.EightBulkEighteenSeventhRefinement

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
open NeutralNineCap.EightBulkUpperTailTenRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "q18Trace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace))

macro "q18Cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhCell))

macro "q18Low" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhLow))

macro "q18High" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventhHigh))

macro "q18ActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.actual_seventh_trace))

macro "q18Cap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.seventh_cap))

macro "q18CoeffBound" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "coeff_bound"))

macro "q18LowBound" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "low_bound"))

macro "q18HighBound" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "high_bound"))

macro "q18LowSucc" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "low"))

macro "q18HighSucc" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "high"))

macro "q18OddNine" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "odd9"))

macro "q18EvenTen" : term =>
  pure (Lean.mkIdent ((Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile
    `NeutralNineCap.EightBulkPhaseNineSeventhProfile.SeventhTrace).str "even10"))


macro "q18ZeroPrefixFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.zero_prefix_sixth_fiber))

/-- The actual carry entering the fifth-last phase-twelve cap cell. -/
def fifthLastLowAtTwelveQ18 (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (3+(R 0).length)

/-- The actual carry entering the sixth-last phase-twelve cap cell. -/
def sixthLastLowAtTwelveQ18 (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (2+(R 0).length)

/-- Necessary correlations. p is the phase-nine seventh cell; ell and m
are the entering seventh carries at phases nine and ten; v is its
phase-ten image. f,C,s are the actual sixth low10, cell11, and low11. -/
def EighteenSeventhEarlyProfile (p ell m v f C s : Nat) : Prop :=
  p≤8 ∧ v=2*p+ell+1 ∧ f=(v+m)/10 ∧
  C=7+f+(v+1)%10 ∧ (C+s)/10=1 ∧ 9≤C ∧ C≤17 ∧
  (p=4 → ell=1 ∧ v=10 ∧ f=1 ∧ C=9 ∧ s=1) ∧
  (p=0 → ell=0 → v=1 ∧ f=0 ∧ C=9 ∧ s=1)

private theorem residue_seventeen (f : Nat) (hf : f≤1) :
    (17+f)%10=7+f := by
  have cases : f=0 ∨ f=1 := by omega
  rcases cases with rfl | rfl <;> decide

private theorem carry_seventeen (f : Nat) (hf : f≤1) :
    (17+f)/10=1 := by
  have cases : f=0 ∨ f=1 := by omega
  rcases cases with rfl | rfl <;> decide

private theorem eighteen_early_fiber
    (p ell m v f C s : Nat)
    (hell : ell≤1) (hm : m≤1) (hf : f≤1) (hs : s≤1)
    (hzero : (p+ell)/10=0)
    (himage : v=(p+ell)%10+(p+1)%10)
    (hnext : f=(v+m)/10)
    (hC : C=7+f+(v+1)%10)
    (ht : (C+s)/10=1) :
    EighteenSeventhEarlyProfile p ell m v f C s := by
  have p9 : p≤9 := by omega
  have p8 : p≤8 := by
    by_cases hp : p=9
    · have e0 : ell=0 := by omega
      have v9 : v=9 := by simpa only [hp,e0] using himage
      have rem0 : (v+1)%10=0 := by rw [v9]
      have C8 : C≤8 := by omega
      omega
    · omega
  have r0 : (p+ell)%10=p+ell := Nat.mod_eq_of_lt (by omega)
  have r1 : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
  have linear : v=2*p+ell+1 := by
    rw [r0,r1] at himage
    omega
  have lower : 9≤C := by omega
  have upper : C≤17 := by
    have rr : (v+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have atFour : p=4 → ell=1 ∧ v=10 ∧ f=1 ∧ C=9 ∧ s=1 := by
    intro hp
    have e1 : ell=1 := by
      by_cases e0 : ell=0
      · have v9 : v=9 := by omega
        have rr : (v+1)%10=0 := by rw [v9]
        omega
      · omega
    have v10 : v=10 := by omega
    have f1 : f=1 := by omega
    have rr : (v+1)%10=1 := by rw [v10]
    have C9 : C=9 := by omega
    exact ⟨e1,v10,f1,C9,by omega⟩
  have atZero : p=0 → ell=0 → v=1 ∧ f=0 ∧ C=9 ∧ s=1 := by
    intro hp he
    have v1 : v=1 := by omega
    have f0 : f=0 := by omega
    have rr : (v+1)%10=2 := by rw [v1]
    have C9 : C=9 := by omega
    exact ⟨v1,f0,C9,by omega⟩
  exact ⟨p8,linear,hnext,hC,ht,lower,upper,atFour,atZero⟩

private theorem eighteen_zero_next_pullback
    (p ell m v f C : Nat)
    (hell : ell≤1) (hm : m≤1) (hp8 : p≤8)
    (hlinear : v=2*p+ell+1)
    (hnext : f=(v+m)/10)
    (hC : C=7+f+(v+1)%10) (hupper : C≤14) :
    p≤7 ∧ p≠3 ∧ (p=7 → ell=0) := by
  have pNotEight : p≠8 := by
    intro hp
    have vb : 17≤v ∧ v≤18 := by omega
    have f1 : f=1 := by omega
    have rem : (v+1)%10=v+1-10 := by omega
    omega
  have pNotThree : p≠3 := by
    intro hp
    have vb : 7≤v ∧ v≤8 := by omega
    have f0 : f=0 := by omega
    have rem : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    omega
  have atSeven : p=7 → ell=0 := by
    intro hp
    by_cases he : ell=0
    · exact he
    · have e1 : ell=1 := by omega
      have v16 : v=16 := by omega
      have f1 : f=1 := by omega
      have rem : (v+1)%10=7 := by rw [v16]
      omega
  exact ⟨by omega,pNotThree,atSeven⟩

private theorem nine_zero_next_carry (C s D n : Nat)
    (hC : C=9) (hs : s=1)
    (himage : D=(C+s)%10+C%10)
    (hzero : (D+n)/10=0) :
    D=9 ∧ n=0 := by
  have hD : D=9 := by simpa only [hC,hs] using himage
  exact ⟨hD,by omega⟩

private structure EighteenRows (A L : Nat → Nat → Nat) : Prop where
  inlet9 : L 9 1=0
  inlet11 : L 11 2=1
  row10 : A 10 1=17 ∧ A 10 2=1 ∧ A 10 3=14 ∧
    A 10 4=1 ∧ A 10 5=1 ∧ A 10 6=13
  row11 : A 11 2=9 ∧ A 11 3=6 ∧ A 11 4=6 ∧ A 11 5=2 ∧ A 11 6=5
  early : EighteenSeventhEarlyProfile
    (A 9 0) (L 9 0) (L 10 0) (A 10 0) (L 10 1) (A 11 1) (L 11 1)


private theorem eighteen_rows_from_trace
    (A L H : Nat → Nat → Nat) (tr : q18Trace A L H)
    (h9 : H 9 7=0) (h10 : H 10 7=1)
    (start : A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (hy : A 9 2=10) (hq : A 9 1=18)
    (he : L 9 1=0) (ht : L 11 2=1) :
    EighteenRows A L := by
  have reverse9 : H 9 3=0 ∧ H 9 4=1 :=
    existingSixth03ReverseNine (A 9 3) (A 9 4) (A 9 5) (A 9 6)
      (H 9 7) (H 9 3) (H 9 4) (H 9 5) (H 9 6) start h9
      (q18HighSucc tr 9 3 (by decide)) (q18HighSucc tr 9 4 (by decide))
      (q18HighSucc tr 9 5 (by decide)) (q18HighSucc tr 9 6 (by decide))
  have h921 : H 9 2=1 := by
    simpa only [hy,reverse9.1] using q18HighSucc tr 9 2 (by decide)
  have h911 : H 9 1=1 := by
    simpa only [hq,h921] using q18HighSucc tr 9 1 (by decide)
  have l921 : L 9 2=1 := by
    simpa only [hq,he] using q18LowSucc tr 9 1 (by decide)
  have l931 : L 9 3=1 := by
    simpa only [hy,l921] using q18LowSucc tr 9 2 (by decide)
  have row10 : A 10 3=13+L 9 3 ∧ A 10 4=1 ∧ A 10 5=1 ∧ A 10 6=13 :=
    existingSixth03RowTen (A 9 3) (A 9 4) (A 9 5) (A 9 6) (H 9 7)
      (L 9 3) (L 9 4) (L 9 5) (L 9 6)
      (H 9 3) (H 9 4) (H 9 5) (H 9 6)
      (A 10 3) (A 10 4) (A 10 5) (A 10 6)
      start h9 (q18LowBound tr 9 3) (q18LowBound tr 9 4) (q18LowBound tr 9 5)
      (q18LowSucc tr 9 3 (by decide)) (q18LowSucc tr 9 4 (by decide))
      (q18LowSucc tr 9 5 (by decide))
      (q18HighSucc tr 9 3 (by decide)) (q18HighSucc tr 9 4 (by decide))
      (q18HighSucc tr 9 5 (by decide)) (q18HighSucc tr 9 6 (by decide))
      (q18OddNine tr 3 (by decide)) (q18OddNine tr 4 (by decide))
      (q18OddNine tr 5 (by decide)) (q18OddNine tr 6 (by decide))
  have a101 : A 10 1=17 := by
    simpa only [hq,he,h921] using q18OddNine tr 1 (by decide)
  have a102 : A 10 2=1 := by
    simpa only [hy,l921,reverse9.1] using q18OddNine tr 2 (by decide)
  have a103 : A 10 3=14 := by
    simpa only [l931] using row10.1
  have h106 : H 10 6=1 := by
    simpa only [row10.2.2.2,h10] using q18HighSucc tr 10 6 (by decide)
  have h105 : H 10 5=0 := by
    simpa only [row10.2.2.1,h106] using q18HighSucc tr 10 5 (by decide)
  have h104 : H 10 4=0 := by
    simpa only [row10.2.1,h105] using q18HighSucc tr 10 4 (by decide)
  have h103 : H 10 3=1 := by
    simpa only [a103,h104] using q18HighSucc tr 10 3 (by decide)
  have h102 : H 10 2=0 := by
    simpa only [a102,h103] using q18HighSucc tr 10 2 (by decide)
  have h101 : H 10 1=1 := by
    simpa only [a101,h102] using q18HighSucc tr 10 1 (by decide)
  have l102 : L 10 2=1 := by
    calc
      L 10 2=(17+L 10 1)/10 := by
        simpa only [a101] using q18LowSucc tr 10 1 (by decide)
      _=1 := carry_seventeen (L 10 1) (q18LowBound tr 10 1)
  have l103 : L 10 3=0 := by
    simpa only [a102,l102] using q18LowSucc tr 10 2 (by decide)
  have a112 : A 11 2=9 := by
    simpa only [a102,l102,a101,h102] using
      q18EvenTen tr 2 (by decide) (by decide)
  have row11 :
      A 11 3=3+L 9 3+L 10 3+(A 10 2+1)%10 ∧
      A 11 4=5+L 9 3 ∧ A 11 5=2 ∧ A 11 6=5 :=
    existingSixth03RowEleven (A 10 3) (L 9 3) (A 10 4) (A 10 5) (A 10 6)
      (H 10 7) (L 10 3) (L 10 4) (L 10 5) (L 10 6)
      (H 10 3) (H 10 4) (H 10 5) (H 10 6)
      (A 11 3) (A 11 4) (A 11 5) (A 11 6) (A 10 2)
      row10 h10 (q18LowBound tr 10 3) (q18LowBound tr 10 4)
      (q18LowBound tr 10 5) (q18LowBound tr 10 6)
      (q18LowSucc tr 10 3 (by decide)) (q18LowSucc tr 10 4 (by decide))
      (q18LowSucc tr 10 5 (by decide))
      (q18HighSucc tr 10 3 (by decide)) (q18HighSucc tr 10 4 (by decide))
      (q18HighSucc tr 10 5 (by decide)) (q18HighSucc tr 10 6 (by decide))
      (q18EvenTen tr 3 (by decide) (by decide))
      (q18EvenTen tr 4 (by decide) (by decide))
      (q18EvenTen tr 5 (by decide) (by decide))
      (q18EvenTen tr 6 (by decide) (by decide)) (q18LowBound tr 9 3)
  have a113 : A 11 3=6 := by
    simpa only [l931,l103,a102] using row11.1
  have a114 : A 11 4=6 := by
    simpa only [l931] using row11.2.1
  have image : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
    simpa only [h911] using q18OddNine tr 0 (by decide)
  have Cimage : A 11 1=7+L 10 1+(A 10 0+1)%10 := by
    have hh := q18EvenTen tr 1 (by decide) (by decide)
    simpa only [a101,h101,residue_seventeen (L 10 1) (q18LowBound tr 10 1)]
      using hh
  have profile := eighteen_early_fiber
    (A 9 0) (L 9 0) (L 10 0) (A 10 0) (L 10 1) (A 11 1) (L 11 1)
    (q18LowBound tr 9 0) (q18LowBound tr 10 0)
    (q18LowBound tr 10 1) (q18LowBound tr 11 1)
    ((q18LowSucc tr 9 0 (by decide)).symm.trans he) image
    (q18LowSucc tr 10 0 (by decide)) Cimage
    ((q18LowSucc tr 11 1 (by decide)).symm.trans ht)
  exact ⟨he,ht,
    ⟨a101,a102,a103,row10.2.1,row10.2.2.1,row10.2.2.2⟩,
    ⟨a112,a113,a114,row11.2.2.1,row11.2.2.2⟩,profile⟩

private theorem actual_low_sixth (k : Nat) (R : Nat → List Nat) (u : Nat) :
    q18Low k R u 1=
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (2+(R 0).length) := by
  change lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length+1)=_
  rw [Nat.add_right_comm 1 (R 0).length 1]

private theorem actual_low_fifth (k : Nat) (R : Nat → List Nat) (u : Nat) :
    q18Low k R u 2=
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (3+(R 0).length) := by
  change lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length+2)=_
  rw [Nat.add_right_comm 1 (R 0).length 2]

private theorem actual_high_end
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    q18High k R u 7=(rightFrameAt u).highIn := by
  have hlen : (fullRow k R u).length=1+(R 0).length+7 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [fullRow,List.length_append,hb0,hr] using
      (existingCarry06AnchorLength 1 (R 0).length 7 (by decide))
  change exitCarry ((fullRow k R u).drop (1+(R 0).length+7)).reverse
    (rightFrameAt u).highIn=_
  rw [←hlen,List.drop_length] <;> rfl

private theorem actual_odd_eleven_sixth
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    q18Cell k R 12 1=
      (q18Cell k R 11 1+q18Low k R 11 1)%10+
      (q18Cell k R 11 1+q18High k R 11 2)%10 := by
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  have hedge : Accept (rightFrameAt 11) (Q 11) (Q 12) :=
    existingPhaseElevenEdge k R hk h 11
  have hlen (u : Nat) : (Q u).length=j+7 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 1 (R 0).length 7 (by decide))
  have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
  have parity : ¬11%2=0 := by decide
  have hh := right_cap_interior_step 11 (j+1) (Q 11) (Q 12)
    hedge (existingCarry06AnchorPositive 1 (R 0).length 1 (by decide))
    (by rw [hlen] <;> exact existingCarry06TailLt j 6 1 (by decide))
    (by rw [crop] <;> exact Nat.zero_le _)
    (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 6 1 (by decide))
  simpa only [q18Cell,q18Low,q18High,Q,j,cell,crop,Nat.sub_zero,
    parity,ite_false,Nat.add_assoc] using hh

private theorem actual_eighteen_rows
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    EighteenRows (q18Cell k R) (q18Low k R) := by
  have selected := returning_phase_nine_ten_sixth_refined k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd hy
  have inlets : sixthLastLowAtNine k R=0 ∧ fifthLastLowAtEleven k R=1 := by
    rcases selected with h13 | h14 | h18
    · exact False.elim ((by decide : (18:Nat)≠13) (hq.symm.trans h13.1))
    · exact False.elim ((by decide : (18:Nat)≠14) (hq.symm.trans h14.1))
    · exact h18.2
  have he : q18Low k R 9 1=0 := (actual_low_sixth k R 9).trans inlets.1
  have ht : q18Low k R 11 2=1 := (actual_low_fifth k R 11).trans inlets.2
  have h9 : q18High k R 9 7=0 := by
    rw [actual_high_end k R hk h 9] <;> rfl
  have h10 : q18High k R 10 7=1 := by
    rw [actual_high_end k R hk h 10] <;> rfl
  exact eighteen_rows_from_trace _ _ _ (q18ActualTrace k R hk h) h9 h10
    ⟨(q18Cap k R hw 9 3 (by decide)).trans ha,
     (q18Cap k R hw 9 4 (by decide)).trans hb,
     (q18Cap k R hw 9 5 (by decide)).trans hc,
     (q18Cap k R hw 9 6 (by decide)).trans hd⟩
    ((q18Cap k R hw 9 2 (by decide)).trans hy)
    ((q18Cap k R hw 9 1 (by decide)).trans hq) he ht


/-- Additional correlations under the explicit actual fifth low12=0
premise. No pending provider is used to establish that premise here. -/
def EighteenSeventhZeroNextProfile (p ell C s D n : Nat) : Prop :=
  9≤C ∧ C≤14 ∧ p≤7 ∧ p≠3 ∧
  (p=4 → ell=1 ∧ C=9 ∧ s=1 ∧ D=9 ∧ n=0) ∧
  (p=7 → ell=0) ∧
  (p=0 → ell=0 → C=9 ∧ s=1 ∧ D=9 ∧ n=0)

private theorem eighteen_zero_next_profile
    (A L H : Nat → Nat → Nat) (tr : q18Trace A L H)
    (rows : EighteenRows A L)
    (h11 : H 11 7=0)
    (odd11 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10)
    (hzero : L 12 2=0) :
    EighteenSeventhZeroNextProfile
      (A 9 0) (L 9 0) (A 11 1) (L 11 1) (A 12 1) (L 12 1) := by
  have h116 : H 11 6=0 := by
    simpa only [rows.row11.2.2.2.2,h11] using q18HighSucc tr 11 6 (by decide)
  have h115 : H 11 5=0 := by
    simpa only [rows.row11.2.2.2.1,h116] using q18HighSucc tr 11 5 (by decide)
  have h114 : H 11 4=0 := by
    simpa only [rows.row11.2.2.1,h115] using q18HighSucc tr 11 4 (by decide)
  have h113 : H 11 3=0 := by
    simpa only [rows.row11.2.1,h114] using q18HighSucc tr 11 3 (by decide)
  have h112 : H 11 2=0 := by
    simpa only [rows.row11.1,h113] using q18HighSucc tr 11 2 (by decide)
  have image : A 12 1=(A 11 1+L 11 1)%10+A 11 1%10 := by
    simpa only [h112,Nat.add_zero] using odd11
  have nextZero : (A 12 1+L 12 1)/10=0 :=
    (q18LowSucc tr 12 1 (by decide)).symm.trans hzero
  have bound := q18ZeroPrefixFiber
    (A 11 1) (L 11 1) (A 12 1) (L 12 1) 0
    (q18CoeffBound tr 11 1) (q18LowBound tr 11 1) (by decide)
    ((q18LowSucc tr 11 1 (by decide)).symm.trans rows.inlet11)
    (by simpa only [Nat.add_zero] using image) nextZero
  rcases rows.early with
    ⟨p8,linear,next,Cimage,_t,_lower,_upper,atFour,atZero⟩
  have pullback := eighteen_zero_next_pullback
    (A 9 0) (L 9 0) (L 10 0) (A 10 0) (L 10 1) (A 11 1)
    (q18LowBound tr 9 0) (q18LowBound tr 10 0) p8 linear next Cimage bound.2.1
  have four : A 9 0=4 →
      L 9 0=1 ∧ A 11 1=9 ∧ L 11 1=1 ∧ A 12 1=9 ∧ L 12 1=0 := by
    intro hp
    have rr := atFour hp
    have zz := nine_zero_next_carry (A 11 1) (L 11 1) (A 12 1) (L 12 1)
      rr.2.2.2.1 rr.2.2.2.2 image nextZero
    exact ⟨rr.1,rr.2.2.2.1,rr.2.2.2.2,zz.1,zz.2⟩
  have zero : A 9 0=0 → L 9 0=0 →
      A 11 1=9 ∧ L 11 1=1 ∧ A 12 1=9 ∧ L 12 1=0 := by
    intro hp he
    have rr := atZero hp he
    have zz := nine_zero_next_carry (A 11 1) (L 11 1) (A 12 1) (L 12 1)
      rr.2.2.1 rr.2.2.2 image nextZero
    exact ⟨rr.2.2.1,rr.2.2.2,zz.1,zz.2⟩
  exact ⟨bound.1,bound.2.1,pullback.1,pullback.2.1,
    four,pullback.2.2,zero⟩

/-- Accepted-Upper early transport for the sixth-eighteen arm.
The seventh-cell correlations remain on the SAME actual return.
No phase-twelve premise is used by this endpoint. -/
theorem returning_phase_nine_ten_eighteen_seventh_early_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    sixthLastLowAtNine k R=0 ∧ fifthLastLowAtEleven k R=1 ∧
    capCell k R 10 6=17 ∧ capCell k R 10 5=1 ∧
    capCell k R 11 5=9 ∧ capCell k R 11 4=6 ∧
    capCell k R 11 3=6 ∧ capCell k R 11 2=2 ∧ capCell k R 11 1=5 ∧
    EighteenSeventhEarlyProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R) (seventhLastLowAtTen k R)
      (capCell k R 10 7) (sixthLastLowAtTen k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R) := by
  have rows := actual_eighteen_rows k R hk h hw ha hb hc hd hy hq
  have cap (u i : Nat) (hi : i≤6) :
      q18Cell k R u i=capCell k R u (7-i) := q18Cap k R hw u i hi
  have e9 : sixthLastLowAtNine k R=0 :=
    (actual_low_sixth k R 9).symm.trans rows.inlet9
  have t11 : fifthLastLowAtEleven k R=1 :=
    (actual_low_fifth k R 11).symm.trans rows.inlet11
  have low90 : q18Low k R 9 0=seventhLastLowAtNine k R := rfl
  have low100 : q18Low k R 10 0=seventhLastLowAtTen k R := rfl
  have low101 : q18Low k R 10 1=sixthLastLowAtTen k R :=
    actual_low_sixth k R 10
  have low111 : q18Low k R 11 1=sixthLastLowAtEleven k R :=
    actual_low_sixth k R 11
  refine ⟨e9,t11,
    (cap 10 1 (by decide)).symm.trans rows.row10.1,
    (cap 10 2 (by decide)).symm.trans rows.row10.2.1,
    (cap 11 2 (by decide)).symm.trans rows.row11.1,
    (cap 11 3 (by decide)).symm.trans rows.row11.2.1,
    (cap 11 4 (by decide)).symm.trans rows.row11.2.2.1,
    (cap 11 5 (by decide)).symm.trans rows.row11.2.2.2.1,
    (cap 11 6 (by decide)).symm.trans rows.row11.2.2.2.2,?_⟩
  simpa only [cap 9 0 (by decide),cap 10 0 (by decide),cap 11 1 (by decide),
    low90,low100,low101,low111] using rows.early

/-- New pullback restrictions with an explicit actual fifth-low12-zero
premise. A later accepted theorem may discharge that premise externally
without changing this statement. Neither p=0 nor p=4 is contradicted. -/
theorem returning_phase_nine_ten_eighteen_seventh_zero_next_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (hzero : fifthLastLowAtTwelveQ18 k R=0) :
    EighteenSeventhZeroNextProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R)
      (capCell k R 12 6) (sixthLastLowAtTwelveQ18 k R) := by
  have rows := actual_eighteen_rows k R hk h hw ha hb hc hd hy hq
  have h11 : q18High k R 11 7=0 := by
    rw [actual_high_end k R hk h 11] <;> rfl
  have z12 : q18Low k R 12 2=0 :=
    (actual_low_fifth k R 12).trans hzero
  have result := eighteen_zero_next_profile _ _ _ (q18ActualTrace k R hk h)
    rows h11 (actual_odd_eleven_sixth k R hk h) z12
  have low90 : q18Low k R 9 0=seventhLastLowAtNine k R := rfl
  have low111 : q18Low k R 11 1=sixthLastLowAtEleven k R :=
    actual_low_sixth k R 11
  have low121 : q18Low k R 12 1=sixthLastLowAtTwelveQ18 k R :=
    actual_low_sixth k R 12
  simpa only [q18Cap k R hw 9 0 (by decide),
    q18Cap k R hw 11 1 (by decide),q18Cap k R hw 12 1 (by decide),
    low90,low111,low121] using result

#print axioms returning_phase_nine_ten_eighteen_seventh_early_profile
#print axioms returning_phase_nine_ten_eighteen_seventh_zero_next_restrictions
end NeutralNineCap.EightBulkEighteenSeventhRefinement
