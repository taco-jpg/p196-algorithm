import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! One further actual cell to the left of the accepted phase-nine suffix.
Every coefficient and carry below belongs to one positive 304*k return.
The supplied last four cells remain [6,10,10,6]. The first conclusion
transports a zero phase-ten carry through selected fifth/sixth cases.
The second conclusion excludes seventh value nine above the ten/thirteen
case. No suffix occurrence or realization of a remaining case is supplied.

This extension is UNCOMPILED. Its direct Sixth03 provider is accepted.
No successor runtime input map is asserted by this source package.
-/
namespace NeutralNineCap.EightBulkPhaseNineSeventhProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSeventhHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingSeventhZeroFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.zero_prefix_sixth_fiber))

macro "existingSeventhNineImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.zero_prefix_nine_image))

/-- Actual carry entering the seventh-last phase-nine cap cell. -/
def seventhLastLowAtNine (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length)

/-- Actual carry entering the seventh-last phase-ten cap cell. -/
def seventhLastLowAtTen (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (1+(R 0).length)

/-- Actual carry entering the sixth-last phase-eleven cap cell. -/
def sixthLastLowAtEleven (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (2+(R 0).length)

/-- Necessary alternatives only. q is the sixth phase-nine cell; p is
the seventh. e,f,t are actual phase-nine/ten/eleven carries. -/
def UpperSeventhProfile (q p e f t : Nat) : Prop :=
  9≤p ∧ p≤14 ∧ (p=9 → e=1) ∧
  (q=14 → p=14 → e=0) ∧
  (((q=9 ∧ p=9) ∨ (q=14 ∧ p=14)) → f=0 ∧ t=1)

private def seventhCell (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) (1+(R 0).length+i)

private def seventhLow (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length+i)

private def seventhHigh (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (1+(R 0).length+i)

private structure SeventhTrace (A L H : Nat → Nat → Nat) : Prop where
  coeff_bound : ∀ u i, A u i≤18
  low_bound : ∀ u i, L u i≤1
  high_bound : ∀ u i, H u i≤1
  low : ∀ u i, i≤6 → L u (i+1)=(A u i+L u i)/10
  high : ∀ u i, i≤6 → H u i=(A u i+H u (i+1))/10
  odd9 : ∀ i, i≤6 →
    A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10
  even10 : ∀ i, 1≤i → i≤6 →
    A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10

private theorem actual_seventh_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    SeventhTrace (seventhCell k R) (seventhLow k R) (seventhHigh k R) := by
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+7 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 1 (R 0).length 7 (by decide))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u i
    exact existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  · intro u i
    exact existingPhaseElevenLowBound (Q u) (hedge u).1
      (rightFrameAt u).lowIn (j+i) (low_in_le u)
  · intro u i
    have hh : (rightFrameAt u).highIn≤1 :=
      (table_shape (u%76) (Nat.mod_lt _ (by decide))).highIn
    exact existingSeventhHighBound (Q u) (hedge u).1
      (rightFrameAt u).highIn (j+i) hh
  · intro u i hi
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn
      (j+i) (by rw [hlen]; exact existingCarry06TailLt j 6 i hi)
    simpa only [seventhCell,seventhLow,Q,j,Nat.add_assoc] using hh
  · intro u i hi
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn
      (j+i) (by rw [hlen]; exact existingCarry06TailLt j 6 i hi)
    simpa only [seventhCell,seventhHigh,Q,j,Nat.add_assoc] using hh
  · intro i hi
    have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hparity : ¬9%2=0 := by decide
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 1 (R 0).length i (by decide))
      (by rw [hlen]; exact existingCarry06TailLt j 6 i hi)
      (by rw [hcrop]; exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen]; exact existingCarry06TailLt j 6 i hi)
    simpa only [seventhCell,seventhLow,seventhHigh,Q,j,cell,hcrop,
      Nat.sub_zero,hparity,ite_false,Nat.add_assoc] using hh
  · intro i hi hi6
    have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hparity : 10%2=0 := by decide
    have hj : 1+(R 0).length+i-1=1+(R 0).length+(i-1) := by omega
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 1 (R 0).length i (by decide))
      (by rw [hlen]; exact existingCarry06TailLt j 6 i hi6)
      (by rw [hcrop]; exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen]; exact existingCarry06TailLt j 6 i hi6)
    simpa only [seventhCell,seventhLow,seventhHigh,Q,j,cell,hcrop,
      Nat.sub_zero,hparity,ite_true,hj] using hh

private theorem seventh_cap
    (k : Nat) (R : Nat → List Nat) (hw : 7≤(R 0).length)
    (u i : Nat) (hi : i≤6) :
    seventhCell k R u i=capCell k R u (7-i) := by
  have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 1+(R 0).length+i=(word u).length+((R 0).length-(7-i)) := by
    rw [hb0]
    exact existingCarry06CapIndex 1 (R 0).length 7 i (by decide) hw
      (Nat.le_trans hi (by decide : 6≤7))
  change (word u++periodicRow (304*k) R u).getD (1+(R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(7-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(7-i))

private theorem selected_zero_seventh
    (A L H : Nat → Nat → Nat) (tr : SeventhTrace A L H)
    (hy : A 9 2=9) (hc : L 9 2=1)
    (ha : A 9 3=6) (hb : A 9 4=10)
    (he : L 9 1=1) (hf : L 10 1=0) (ht : L 11 2=1) :
    UpperSeventhProfile (A 9 1) (A 9 0) (L 9 0) (L 10 0) (L 11 1) := by
  have low90 : L 9 1=(A 9 0+L 9 0)/10 := tr.low 9 0 (by decide)
  have low100 : L 10 1=(A 10 0+L 10 0)/10 := tr.low 10 0 (by decide)
  have high91 : H 9 1=(A 9 1+H 9 2)/10 := tr.high 9 1 (by decide)
  have high92 : H 9 2=(A 9 2+H 9 3)/10 := tr.high 9 2 (by decide)
  have high93 : H 9 3=(A 9 3+H 9 4)/10 := tr.high 9 3 (by decide)
  have high94 : H 9 4=(A 9 4+H 9 5)/10 := tr.high 9 4 (by decide)
  have h94bound : H 9 4≤1 := tr.high_bound 9 4
  have h95bound : H 9 5≤1 := tr.high_bound 9 5
  have h930 : H 9 3=0 := by omega
  have h941 : H 9 4=1 := by omega
  have h920 : H 9 2=0 := by omega
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    tr.odd9 0 (by decide)
  have hcarry : (A 9 0+L 9 0)/10=1 := low90.symm.trans he
  have hzero : (A 10 0+L 10 0)/10=0 := low100.symm.trans hf
  have bounds := existingSeventhZeroFiber
    (A 9 0) (L 9 0) (A 10 0) (L 10 0) (H 9 1)
    (tr.coeff_bound 9 0) (tr.low_bound 9 0) (tr.high_bound 9 1)
    hcarry od90 hzero
  have q14high : A 9 1=14 → H 9 1=1 := by
    intro hq
    omega
  have p14low : A 9 1=14 → A 9 0=14 → L 9 0=0 := by
    intro hq hp
    exact bounds.2.2.2 (q14high hq) hp
  unfold UpperSeventhProfile
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,p14low,?_⟩
  intro selected
  have hp10 : A 10 0=9 := by
    rcases selected with hp9 | hp14
    · have hpLow : L 9 0=1 := bounds.2.2.1 hp9.2
      have hqHigh : H 9 1=0 := by omega
      simpa only [hp9.2,hpLow,hqHigh] using od90
    · have hpLow : L 9 0=0 := p14low hp14.1 hp14.2
      have hqHigh : H 9 1=1 := q14high hp14.1
      simpa only [hp14.2,hpLow,hqHigh] using od90
  have hq10 : A 10 1=9 := by
    have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
      tr.odd9 1 (by decide)
    rcases selected with hp9 | hp14
    · simpa only [hp9.1,he,h920] using od91
    · simpa only [hp14.1,he,h920] using od91
  have hy10 : A 10 2=9 := by
    have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
      tr.odd9 2 (by decide)
    simpa only [hy,hc,h930] using od92
  have next10 : A 10 3=13+L 9 3 := by
    have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 :=
      tr.odd9 3 (by decide)
    have hb3 : L 9 3≤1 := tr.low_bound 9 3
    omega
  have high103 : H 10 3=(A 10 3+H 10 4)/10 := tr.high 10 3 (by decide)
  have h103 : H 10 3=1 := by
    have hb3 : L 9 3≤1 := tr.low_bound 9 3
    have hb4 : H 10 4≤1 := tr.high_bound 10 4
    omega
  have high102 : H 10 2=(A 10 2+H 10 3)/10 := tr.high 10 2 (by decide)
  have h102 : H 10 2=1 := by omega
  have high101 : H 10 1=(A 10 1+H 10 2)/10 := tr.high 10 1 (by decide)
  have h101 : H 10 1=1 := by omega
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
    tr.even10 1 (by decide) (by decide)
  have hY : A 11 1=9+(A 10 0+1)%10 := by
    simpa only [hq10,hf,h101] using ev101
  have low111 : L 11 2=(A 11 1+L 11 1)/10 := tr.low 11 1 (by decide)
  have hlate : (A 11 1+L 11 1)/10=1 := low111.symm.trans ht
  exact existingSeventhNineImage (A 10 0) (L 10 0) (A 11 1) (L 11 1)
    (tr.low_bound 11 1) hp10 hzero hY hlate

private theorem ten_thirteen_seventh_lower
    (A L H : Nat → Nat → Nat) (tr : SeventhTrace A L H)
    (hy : A 9 2=10) (hq : A 9 1=13)
    (he : L 9 1=1) (ht : L 11 2=1) :
    10≤A 9 0 := by
  have low90 : L 9 1=(A 9 0+L 9 0)/10 := tr.low 9 0 (by decide)
  have ep : L 9 0≤1 := tr.low_bound 9 0
  have lower : 9≤A 9 0 := by omega
  apply Classical.byContradiction
  intro hn
  have hp : A 9 0=9 := by omega
  have ep1 : L 9 0=1 := by omega
  have high92 : H 9 2=(A 9 2+H 9 3)/10 := tr.high 9 2 (by decide)
  have h93b : H 9 3≤1 := tr.high_bound 9 3
  have h921 : H 9 2=1 := by omega
  have high91 : H 9 1=(A 9 1+H 9 2)/10 := tr.high 9 1 (by decide)
  have h911 : H 9 1=1 := by omega
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    tr.odd9 0 (by decide)
  have hp10 : A 10 0=0 := by simpa only [hp,ep1,h911] using od90
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
    tr.odd9 1 (by decide)
  have hq10 : A 10 1=8 := by simpa only [hq,he,h921] using od91
  have low100 : L 10 1=(A 10 0+L 10 0)/10 := tr.low 10 0 (by decide)
  have lp10 : L 10 0≤1 := tr.low_bound 10 0
  have l101 : L 10 1=0 := by omega
  have high101 : H 10 1=(A 10 1+H 10 2)/10 := tr.high 10 1 (by decide)
  have h102b : H 10 2≤1 := tr.high_bound 10 2
  have h101 : H 10 1=0 := by omega
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
    tr.even10 1 (by decide) (by decide)
  have hq11 : A 11 1=8 := by simpa only [hq10,l101,hp10,h101] using ev101
  have low111 : L 11 2=(A 11 1+L 11 1)/10 := tr.low 11 1 (by decide)
  have l111b : L 11 1≤1 := tr.low_bound 11 1
  omega

/-- The selected y=9 fifth-cell branches constrain the actual seventh
cell and transport the boundary carry information one cell farther left. -/
theorem returning_phase_nine_selected_seventh_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=9)
    (hyLow : fifthLastLowAtNine k R=1)
    (hq : capCell k R 9 6=9 ∨
      (capCell k R 9 6=14 ∧ sixthLastLowAtNine k R=1)) :
    UpperSeventhProfile
      (capCell k R 9 6) (capCell k R 9 7)
      (seventhLastLowAtNine k R) (seventhLastLowAtTen k R)
      (sixthLastLowAtEleven k R) := by
  have accepted := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have selected := accepted.2.2.1 hy hyLow
  have he : sixthLastLowAtNine k R=1 := by
    rcases hq with h9 | h14
    · exact selected.2.2.1 h9
    · exact h14.2
  have supplied : sixthLastLowAtTen k R=0 ∧ fifthLastLowAtEleven k R=1 :=
    selected.2.2.2 hq
  let A := seventhCell k R
  let L := seventhLow k R
  let H := seventhHigh k R
  have tr : SeventhTrace A L H := actual_seventh_trace k R hk h
  have cp : A 9 0=capCell k R 9 7 := seventh_cap k R hw 9 0 (by decide)
  have cq : A 9 1=capCell k R 9 6 := seventh_cap k R hw 9 1 (by decide)
  have cy : A 9 2=capCell k R 9 5 := seventh_cap k R hw 9 2 (by decide)
  have ca : A 9 3=capCell k R 9 4 := seventh_cap k R hw 9 3 (by decide)
  have cb : A 9 4=capCell k R 9 3 := seventh_cap k R hw 9 4 (by decide)
  have idx1 : 1+(R 0).length+1=2+(R 0).length := by omega
  have idx2 : 1+(R 0).length+2=3+(R 0).length := by omega
  have ly : L 9 2=fifthLastLowAtNine k R := by
    simp only [L,seventhLow,fifthLastLowAtNine,idx2]
  have le : L 9 1=sixthLastLowAtNine k R := by
    simp only [L,seventhLow,sixthLastLowAtNine,idx1]
  have lf : L 10 1=sixthLastLowAtTen k R := by
    simp only [L,seventhLow,sixthLastLowAtTen,idx1]
  have lt : L 11 2=fifthLastLowAtEleven k R := by
    simp only [L,seventhLow,fifthLastLowAtEleven,idx2]
  have result := selected_zero_seventh A L H tr
    (cy.trans hy) (ly.trans hyLow) (ca.trans ha) (cb.trans hb)
    (le.trans he) (lf.trans supplied.1) (lt.trans supplied.2)
  have l90 : L 9 0=seventhLastLowAtNine k R := rfl
  have l100 : L 10 0=seventhLastLowAtTen k R := rfl
  have l111 : L 11 1=sixthLastLowAtEleven k R := by
    simp only [L,seventhLow,sixthLastLowAtEleven,idx1]
  simpa only [cq,cp,l90,l100,l111] using result

/-- Above fifth ten and sixth thirteen, the seventh actual phase-nine
coefficient cannot be nine; its actual forward carry already rules out
all smaller coefficients. No fifth-cell upper-bound successor is used. -/
theorem returning_phase_nine_ten_thirteen_seventh_ge_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10)
    (hq : capCell k R 9 6=13) :
    10≤capCell k R 9 7 := by
  have accepted := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have selected := accepted.1 hy
  have he : sixthLastLowAtNine k R=1 := by
    rcases selected.1 with h13 | h14 | h18
    · exact h13.2
    · omega
    · omega
  have ht : fifthLastLowAtEleven k R=1 := selected.2 (Or.inl hq)
  let A := seventhCell k R
  let L := seventhLow k R
  let H := seventhHigh k R
  have tr : SeventhTrace A L H := actual_seventh_trace k R hk h
  have cp : A 9 0=capCell k R 9 7 := seventh_cap k R hw 9 0 (by decide)
  have cq : A 9 1=capCell k R 9 6 := seventh_cap k R hw 9 1 (by decide)
  have cy : A 9 2=capCell k R 9 5 := seventh_cap k R hw 9 2 (by decide)
  have idx1 : 1+(R 0).length+1=2+(R 0).length := by omega
  have idx2 : 1+(R 0).length+2=3+(R 0).length := by omega
  have le : L 9 1=sixthLastLowAtNine k R := by
    simp only [L,seventhLow,sixthLastLowAtNine,idx1]
  have lt : L 11 2=fifthLastLowAtEleven k R := by
    simp only [L,seventhLow,fifthLastLowAtEleven,idx2]
  have result := ten_thirteen_seventh_lower A L H tr
    (cy.trans hy) (cq.trans hq) (le.trans he) (lt.trans ht)
  simpa only [cp] using result

#print axioms returning_phase_nine_selected_seventh_profile
#print axioms returning_phase_nine_ten_thirteen_seventh_ge_ten

end NeutralNineCap.EightBulkPhaseNineSeventhProfile
