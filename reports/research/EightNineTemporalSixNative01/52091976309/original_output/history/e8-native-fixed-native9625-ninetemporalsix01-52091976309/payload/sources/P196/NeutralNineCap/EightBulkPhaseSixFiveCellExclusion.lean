import P196.NeutralNineCap.EightBulkLocalColumns

/-!
SOURCE ONLY, UNCOMPILED.

The SAME phase-four even edge followed by the phase-five odd edge excludes
the five-cell phase-six word [11,16,11,16,11]. The finite certificates are
ordinary kernel-reduced List computations. The state encodes one actual
coefficient and its two actual incoming scan bits. The even source starts
one cell before the odd source, preserving the original even-edge indexing.

The last corollary retains an explicitly supplied parameter-two profile.
No interval occurrence or global return exclusion is supplied.
-/
namespace NeutralNineCap.EightBulkPhaseSixFiveCellExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFiveCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingFiveLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingFiveHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))
macro "existingFiveLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingFiveHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingFiveFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))
macro "existingFiveEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingFiveWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingFivePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

private def encode (a l h : Nat) : Nat := 4*a+2*l+h

private theorem decode_encode (a l h : Nat) (hl : l<=1) (hh : h<=1) :
    encode a l h/4=a ∧ encode a l h/2%2=l ∧ encode a l h%2=h := by
  simp only [encode]
  omega

private theorem encode_lt (a l h : Nat)
    (ha : a<=18) (hl : l<=1) (hh : h<=1) : encode a l h<76 := by
  simp only [encode]
  omega

private def evenArc (u v y : Nat) : Bool :=
  decide (v/2%2=(u/4+u/2%2)/10 ∧
    u%2=(u/4+v%2)/10 ∧
    y=(v/4+v/2%2)%10+(u/4+v%2)%10)

private def advance (S : List Nat) (y : Nat) : List Nat :=
  (List.range 76).filter (fun v => S.any (fun u => evenArc u v y))

private theorem advance_mem (S : List Nat) (u v y : Nat)
    (hu : u∈S) (hv : v<76) (ha : evenArc u v y=true) :
    v∈advance S y := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hv,?_⟩
  exact List.any_eq_true.mpr ⟨u,hu,ha⟩

private def fiveReach (b0 b1 b2 b3 b4 : Nat) : List Nat :=
  advance (advance (advance (advance (advance (List.range 76) b0) b1) b2) b3) b4

private theorem empty_5_18_5_8_5 : fiveReach 5 18 5 8 5=[] := by decide
private theorem empty_15_17_15_7_15 : fiveReach 15 17 15 7 15=[] := by decide
private theorem empty_5_8_5_18_5 : fiveReach 5 8 5 18 5=[] := by decide
private theorem empty_15_7_15_17_15 : fiveReach 15 7 15 17 15=[] := by decide

private theorem actual_even_path
    (A L H B : Nat → Nat)
    (ab : ∀ i, i<=5 → A i<=18)
    (lb : ∀ i, i<=5 → L i<=1)
    (hb : ∀ i, i<=5 → H i<=1)
    (lo : ∀ i, i<5 → L (i+1)=(A i+L i)/10)
    (hi : ∀ i, i<5 → H i=(A i+H (i+1))/10)
    (row : ∀ i, i<5 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10) :
    encode (A 5) (L 5) (H 5)∈fiveReach (B 0) (B 1) (B 2) (B 3) (B 4) := by
  let code : Nat → Nat := fun i => encode (A i) (L i) (H i)
  have bound : ∀ i, i<=5 → code i<76 := by
    intro i h
    exact encode_lt _ _ _ (ab i h) (lb i h) (hb i h)
  have arc : ∀ i, i<5 → evenArc (code i) (code (i+1)) (B i)=true := by
    intro i h
    have d0 := decode_encode (A i) (L i) (H i) (lb i (by omega)) (hb i (by omega))
    have d1 := decode_encode (A (i+1)) (L (i+1)) (H (i+1))
      (lb (i+1) (by omega)) (hb (i+1) (by omega))
    simp only [code,evenArc,d0.1,d0.2.1,d0.2.2,d1.1,d1.2.1,d1.2.2,
      decide_eq_true_eq]
    exact ⟨lo i h,hi i h,row i h⟩
  have h0 : code 0∈List.range 76 := List.mem_range.mpr (bound 0 (by decide))
  have h1 := advance_mem _ _ _ _ h0 (bound 1 (by decide)) (arc 0 (by decide))
  have h2 := advance_mem _ _ _ _ h1 (bound 2 (by decide)) (arc 1 (by decide))
  have h3 := advance_mem _ _ _ _ h2 (bound 3 (by decide)) (arc 2 (by decide))
  have h4 := advance_mem _ _ _ _ h3 (bound 4 (by decide)) (arc 3 (by decide))
  have h5 := advance_mem _ _ _ _ h4 (bound 5 (by decide)) (arc 4 (by decide))
  exact h5

private theorem odd_eleven
    (b l h p q : Nat) (bb : b<=18) (lb : l<=1) (hb : h<=1)
    (lo : p=(b+l)/10) (hi : q=(b+h)/10)
    (row : (b+l)%10+(b+h)%10=11) :
    p=q ∧ l+h=1 ∧ b=5+10*p := by
  by_cases middle : b=9
  · subst b
    omega
  · have sync : p=q := by omega
    exact ⟨sync,by omega,by omega⟩

private theorem odd_sixteen
    (b l h p q : Nat) (bb : b<=18) (lb : l<=1) (hb : h<=1)
    (lo : p=(b+l)/10) (hi : q=(b+h)/10)
    (row : (b+l)%10+(b+h)%10=16) :
    p=q ∧ l=h ∧ b+l=8+10*p := by
  by_cases middle : b=9
  · subst b
    omega
  · have sync : p=q := by omega
    exact ⟨sync,by omega,by omega⟩

private theorem odd_five_forms
    (B L H : Nat → Nat)
    (bb : ∀ i, i<5 → B i<=18)
    (lb : ∀ i, i<=5 → L i<=1)
    (hb : ∀ i, i<=5 → H i<=1)
    (lo : ∀ i, i<5 → L (i+1)=(B i+L i)/10)
    (hi : ∀ i, i<5 → H i=(B i+H (i+1))/10)
    (row : ∀ i, i<5 →
      (B i+L i)%10+(B i+H (i+1))%10=(if i%2=0 then 11 else 16)) :
    (B 0=5 ∧ B 1=18 ∧ B 2=5 ∧ B 3=8 ∧ B 4=5) ∨
    (B 0=15 ∧ B 1=17 ∧ B 2=15 ∧ B 3=7 ∧ B 4=15) ∨
    (B 0=5 ∧ B 1=8 ∧ B 2=5 ∧ B 3=18 ∧ B 4=5) ∨
    (B 0=15 ∧ B 1=7 ∧ B 2=15 ∧ B 3=17 ∧ B 4=15) := by
  have f0 := odd_eleven (B 0) (L 0) (H 1) (L 1) (H 0)
    (bb 0 (by decide)) (lb 0 (by decide)) (hb 1 (by decide))
    (lo 0 (by decide)) (hi 0 (by decide)) (by simpa using row 0 (by decide))
  have f1 := odd_sixteen (B 1) (L 1) (H 2) (L 2) (H 1)
    (bb 1 (by decide)) (lb 1 (by decide)) (hb 2 (by decide))
    (lo 1 (by decide)) (hi 1 (by decide)) (by simpa using row 1 (by decide))
  have f2 := odd_eleven (B 2) (L 2) (H 3) (L 3) (H 2)
    (bb 2 (by decide)) (lb 2 (by decide)) (hb 3 (by decide))
    (lo 2 (by decide)) (hi 2 (by decide)) (by simpa using row 2 (by decide))
  have f3 := odd_sixteen (B 3) (L 3) (H 4) (L 4) (H 3)
    (bb 3 (by decide)) (lb 3 (by decide)) (hb 4 (by decide))
    (lo 3 (by decide)) (hi 3 (by decide)) (by simpa using row 3 (by decide))
  have f4 := odd_eleven (B 4) (L 4) (H 5) (L 5) (H 4)
    (bb 4 (by decide)) (lb 4 (by decide)) (hb 5 (by decide))
    (lo 4 (by decide)) (hi 4 (by decide)) (by simpa using row 4 (by decide))
  have z : L 0=0 ∨ L 0=1 := by have := lb 0 (by decide); omega
  have o : L 1=0 ∨ L 1=1 := by have := lb 1 (by decide); omega
  rcases z with z | z <;> rcases o with o | o
  · exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by omega⟩))

/-- A two-edge obstruction with the actual unreset scan recurrences. -/
theorem even_odd_five_cell_eleven_sixteen_impossible
    (A B L H P Q : Nat → Nat)
    (ab : ∀ i, i<=5 → A i<=18)
    (bb : ∀ i, i<5 → B i<=18)
    (lb : ∀ i, i<=5 → L i<=1) (hb : ∀ i, i<=5 → H i<=1)
    (pb : ∀ i, i<=5 → P i<=1) (qb : ∀ i, i<=5 → Q i<=1)
    (lo : ∀ i, i<5 → L (i+1)=(A i+L i)/10)
    (hi : ∀ i, i<5 → H i=(A i+H (i+1))/10)
    (even_row : ∀ i, i<5 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10)
    (plo : ∀ i, i<5 → P (i+1)=(B i+P i)/10)
    (qhi : ∀ i, i<5 → Q i=(B i+Q (i+1))/10)
    (odd_row : ∀ i, i<5 →
      (B i+P i)%10+(B i+Q (i+1))%10=(if i%2=0 then 11 else 16)) :
    False := by
  have path := actual_even_path A L H B ab lb hb lo hi even_row
  rcases odd_five_forms B P Q bb pb qb plo qhi odd_row with f | f | f | f
  · rcases f with ⟨h0,h1,h2,h3,h4⟩
    rw [h0,h1,h2,h3,h4,empty_5_18_5_8_5] at path
    exact List.not_mem_nil path
  · rcases f with ⟨h0,h1,h2,h3,h4⟩
    rw [h0,h1,h2,h3,h4,empty_15_17_15_7_15] at path
    exact List.not_mem_nil path
  · rcases f with ⟨h0,h1,h2,h3,h4⟩
    rw [h0,h1,h2,h3,h4,empty_5_8_5_18_5] at path
    exact List.not_mem_nil path
  · rcases f with ⟨h0,h1,h2,h3,h4⟩
    rw [h0,h1,h2,h3,h4,empty_15_7_15_17_15] at path
    exact List.not_mem_nil path

/-- The forbidden cells lie in the actual phase-six row of the SAME
positive return. Phase four starts at J-1; phase five and six start at J. -/
theorem returning_phase_six_not_five_eleven_sixteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+4<(R 0).length) :
    ¬(∀ i, i<5 →
      cell (fullRow k R 6) (8+r+i)=(if i%2=0 then 11 else 16)) := by
  intro target
  have edge4 : Accept (rightFrameAt 4) (fullRow k R 4) (fullRow k R 5) :=
    existingFiveEdge k R hk h 4
  have edge5 : Accept (rightFrameAt 5) (fullRow k R 5) (fullRow k R 6) :=
    existingFiveEdge k R hk h 5
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingFivePorts u).1
    have hr := existingFiveWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  let A : Nat → Nat := fun i => cell (fullRow k R 4) (7+r+i)
  let B : Nat → Nat := fun i => cell (fullRow k R 5) (8+r+i)
  let L : Nat → Nat := fun i =>
    lowAt (fullRow k R 4) (rightFrameAt 4).lowIn (7+r+i)
  let H : Nat → Nat := fun i =>
    highAt (fullRow k R 4) (rightFrameAt 4).highIn (7+r+i)
  let P : Nat → Nat := fun i =>
    lowAt (fullRow k R 5) (rightFrameAt 5).lowIn (8+r+i)
  let Q : Nat → Nat := fun i =>
    highAt (fullRow k R 5) (rightFrameAt 5).highIn (8+r+i)
  have low4 : ∀ i, i<5 → L (i+1)=(A i+L i)/10 := by
    intro i hi
    have e := existingFiveLowSucc (fullRow k R 4) (rightFrameAt 4).lowIn
      (7+r+i) (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using e
  have high4 : ∀ i, i<5 → H i=(A i+H (i+1))/10 := by
    intro i hi
    have e := existingFiveHighSucc (fullRow k R 4) (rightFrameAt 4).highIn
      (7+r+i) (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using e
  have row4 : ∀ i, i<5 →
      B i=(A (i+1)+L (i+1))%10+(A i+H (i+1))%10 := by
    intro i hi
    have crop : (rightFrameAt 4).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 4 (8+r+i)
      (fullRow k R 4) (fullRow k R 5) edge4 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_pos (show 4%2=0 from rfl),crop,Nat.sub_zero] at e
    have previous : 8+r+i-1=7+r+i := by omega
    have next : 7+r+(i+1)=8+r+i := by omega
    dsimp only [A,B,L,H]
    rw [next]
    simpa only [previous,cell] using e
  have low5 : ∀ i, i<5 → P (i+1)=(B i+P i)/10 := by
    intro i hi
    have e := existingFiveLowSucc (fullRow k R 5) (rightFrameAt 5).lowIn
      (8+r+i) (by rw [hlen]; omega)
    simpa only [B,P,Nat.add_assoc] using e
  have high5 : ∀ i, i<5 → Q i=(B i+Q (i+1))/10 := by
    intro i hi
    have e := existingFiveHighSucc (fullRow k R 5) (rightFrameAt 5).highIn
      (8+r+i) (by rw [hlen]; omega)
    simpa only [B,Q,Nat.add_assoc] using e
  have row5 : ∀ i, i<5 →
      (B i+P i)%10+(B i+Q (i+1))%10=(if i%2=0 then 11 else 16) := by
    intro i hi
    have crop : (rightFrameAt 5).targetLeft.length=0 := rfl
    have e := right_cap_interior_step 5 (8+r+i)
      (fullRow k R 5) (fullRow k R 6) edge5 (by omega)
      (by rw [hlen]; omega) (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    rw [if_neg (show ¬5%2=0 from by decide),crop,Nat.sub_zero] at e
    have output :
        cell (fullRow k R 6) (8+r+i)=
          (B i+P i)%10+(B i+Q (i+1))%10 := by
      simpa only [B,P,Q,cell,Nat.add_assoc] using e
    exact output.symm.trans (target i hi)
  exact even_odd_five_cell_eleven_sixteen_impossible A B L H P Q
    (fun i _ => existingFiveCellBound _ edge4.1 (7+r+i))
    (fun i _ => existingFiveCellBound _ edge5.1 (8+r+i))
    (fun i _ => existingFiveLowBound _ edge4.1 _ (7+r+i) (low_in_le 4))
    (fun i _ => existingFiveHighBound _ edge4.1 _ (7+r+i) (existingFiveFrameHigh 4))
    (fun i _ => existingFiveLowBound _ edge5.1 _ (8+r+i) (low_in_le 5))
    (fun i _ => existingFiveHighBound _ edge5.1 _ (8+r+i) (existingFiveFrameHigh 5))
    low4 high4 row4 low5 high5 row5

/-- An explicit parameter-two profile cannot have five initial actual
phase-six lift bits equal to one. No profile occurrence is inferred. -/
theorem returning_parameter_two_no_five_lifts
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+4<(R 0).length)
    (profile : ∀ i, i<5 →
      cell (fullRow k R 6) (8+r+i)=
        (if i%2=0 then 2 else 7)+
          9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)) :
    ¬(∀ i, i<5 →
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)=1) := by
  intro lifts
  apply returning_phase_six_not_five_eleven_sixteen k R hk h r hmargin
  intro i hi
  have value := profile i hi
  rw [lifts i hi] at value
  by_cases even : i%2=0
  · simpa only [if_pos even,Nat.mul_one] using value
  · simpa only [if_neg even,Nat.mul_one] using value

end NeutralNineCap.EightBulkPhaseSixFiveCellExclusion

/- Strict-build endpoint audits, repeated independently after import. -/
#print axioms NeutralNineCap.EightBulkPhaseSixFiveCellExclusion.even_odd_five_cell_eleven_sixteen_impossible
#print axioms NeutralNineCap.EightBulkPhaseSixFiveCellExclusion.returning_phase_six_not_five_eleven_sixteen
#print axioms NeutralNineCap.EightBulkPhaseSixFiveCellExclusion.returning_parameter_two_no_five_lifts
