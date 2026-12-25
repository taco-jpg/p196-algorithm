import P196.Foundations.LychrelDigitSums

/-!
A complete width-30 finite control for the retained F8 even-source boundary.
Every row and every physical transition is explicit. The geometry includes
the existing lower bound 29 <= 30. No original196 occurrence, orbit age,
or preceding history is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def controlRow (k i : Nat) : Nat :=
  let rows : Array (Array Nat) := #[
    #[9, 9, 10, 9, 9, 9, 9, 9, 4, 8, 7, 5, 9, 13, 2, 2, 13, 9, 5, 7, 8, 4, 9, 9, 9, 9, 9, 10, 9, 9],
    #[10, 9, 0, 0, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 0, 0, 9, 10],
    #[1, 0, 10, 0, 10, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 10, 0, 10, 0, 1],
    #[2, 1, 0, 2, 0, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 0, 2, 0, 1, 2],
    #[4, 2, 0, 4, 1, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 1, 4, 0, 2, 4],
    #[8, 4, 0, 8, 3, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 3, 8, 0, 4, 8]
  ]
  (rows.getD k #[]).getD i 0

def controlWidth (k : Nat) : Nat :=
  (#[30, 31, 32, 32, 32, 32] : Array Nat).getD k 0

def controlCarry (k : Nat) : Nat :=
  (#[1, 1, 0, 0, 0] : Array Nat).getD k 0

private theorem initial_finite :
    ∀ i : Fin 30,
      controlRow 0 i ≤ 18 ∧
      controlRow 0 i = controlRow 0 (30-1-i.val) ∧
      (i.val = 30-1-i.val → controlRow 0 i % 2 = 0) := by
  decide

private theorem initial_admissible : Admissible 30 (controlRow 0) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (initial_finite ⟨i, hi⟩).1
  · intro i hi
    exact (initial_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (initial_finite ⟨i, hi⟩).2.2 hcentre

private theorem checked_prefix :
    controlRow 0 0 = 9 ∧ controlRow 0 1 = 9 ∧ controlRow 0 2 = 10 ∧
    controlRow 0 3 = 9 ∧ controlRow 0 4 = 9 ∧ controlRow 0 5 = 9 ∧
    controlRow 0 6 = 9 ∧ controlRow 0 7 = 9 ∧ controlRow 0 8 = 4 ∧
    controlRow 0 9 = 8 ∧ controlRow 0 10 = 7 := by
  decide

private theorem checked_collar :
    ∀ i : Fin 8, 4 ≤ i.val → controlRow 0 i = 9 := by
  decide

set_option synthInstance.maxSize 4096 in
private theorem checked_transitions :
    ∀ k : Fin 5,
      carry (controlRow k.val) (controlWidth k.val) = controlCarry k.val ∧
      nextWidth (controlRow k.val) (controlWidth k.val) = controlWidth (k.val+1) ∧
      ∀ i : Fin (controlWidth (k.val+1)),
        nextColumns (controlRow k.val) (controlWidth k.val) i.val =
          controlRow (k.val+1) i.val := by
  decide

private theorem checked_row_facts :
    controlRow 2 9 = 8 ∧ controlRow 2 10 = 9 ∧
    (∀ i : Fin 15, 10 ≤ i.val → controlRow 2 i = 9) ∧
    controlRow 2 15 = 10 ∧ controlRow 3 15 = 1 ∧
    controlRow 4 15 = 3 ∧ controlRow 5 15 = 7 := by
  decide

set_option synthInstance.maxSize 4096 in
private theorem checked_ports :
    ∀ i : Fin 16, 10 ≤ i.val →
      carry (controlRow 2) i = 0 ∧
      carry (controlRow 3) i = 1 ∧
      carry (controlRow 4) i = 1 ∧
      carry (controlRow 2) (32-i.val) = 1 ∧
      carry (controlRow 3) (32-i.val) = 0 ∧
      carry (controlRow 4) (32-i.val) = 0 := by
  decide

private theorem checked_last :
    ∀ i : Fin 32, controlRow 5 i ≤ 9 := by
  decide

private theorem checked_value :
    DecimalDigits.value (controlRow 0) 30 =
      1000999994876032339578500000099 := by
  decide

private theorem checked_residues :
    DecimalDigits.value (controlRow 0) 30 =
      1000999994876032339578500000099 ∧
    DecimalDigits.value (controlRow 0) 30 % 9 = 8 ∧
    ¬ 3 ∣ DecimalDigits.value (controlRow 0) 30 ∧
    DecimalDigits.value (controlRow 0) 30 % 11 = 0 := by
  rw [checked_value] <;> decide

/- Local transport uses the existing public bounded congruence APIs.
No finite certificate below reduces a nested five-step actual expression. -/
private theorem advance_agreement
    (L W : Nat) (r q q' : Nat → Nat)
    (hr : ∀ i, i < L → r i = q i)
    (hw : nextWidth q L = W)
    (hs : ∀ i, i < W → nextColumns q L i = q' i) :
    nextWidth r L = W ∧
      ∀ i, i < W → nextColumns r L i = q' i := by
  have hc := carry_congr_upto r q L hr L (Nat.le_refl L)
  have hwr : nextWidth r L = nextWidth q L := by
    simp only [nextWidth, hc]
  refine ⟨hwr.trans hw, ?_⟩
  intro i hi
  rw [← hs i hi]
  unfold nextColumns
  rw [hc]
  by_cases hz : carry q L = 0
  · have hWL : W = L := by
      simpa only [nextWidth, hz, if_true] using hw.symm
    have hiL : i < L := by omega
    have hjL : L-1-i < L := by omega
    simp only [hz, if_true, columnSum, reflected,
      output_congr_upto r q L hr i hiL,
      output_congr_upto r q L hr (L-1-i) hjL]
  · simp only [hz, if_false, columnSum, reflected,
      extended_congr_upto r q L hr]

/-- A single complete F8 control satisfies the actual two-growth,
three-nongrowth history, complete-value nondivisibility, L=2*v, and 29<=L.
The displayed fixed widths are each proved to be the actual next width. -/
theorem even_source_boundary_control :
    let q := controlRow 0
    let g := nextColumns q 30
    let e := nextColumns g 31
    let h := nextColumns e 32
    let k := nextColumns h 32
    let m := nextColumns k 32
    Admissible 30 q ∧
    (q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧ q 4 = 9 ∧
      q 5 = 9 ∧ q 6 = 9 ∧ q 7 = 9 ∧ q 8 = 4 ∧ q 9 = 8 ∧ q 10 = 7) ∧
    (∀ i, 4 ≤ i → i < 8 → q i = 9) ∧
    (carry q 30 = 1 ∧ nextWidth q 30 = 31 ∧
      carry g 31 = 1 ∧ nextWidth g 31 = 32 ∧
      carry e 32 = 0 ∧ nextWidth e 32 = 32 ∧
      carry h 32 = 0 ∧ nextWidth h 32 = 32 ∧
      carry k 32 = 0 ∧ nextWidth k 32 = 32) ∧
    (∀ i, i < 31 → g i = controlRow 1 i) ∧
    (∀ i, i < 32 → e i = controlRow 2 i) ∧
    (∀ i, i < 32 → h i = controlRow 3 i) ∧
    (∀ i, i < 32 → k i = controlRow 4 i) ∧
    (∀ i, i < 32 → m i = controlRow 5 i) ∧
    (e 9 = 8 ∧ e 10 = 9 ∧
      (∀ i, 10 ≤ i → i < 15 → e i = 9) ∧
      e 15 = 10 ∧ h 15 = 1 ∧ k 15 = 3 ∧ m 15 = 7) ∧
    (∀ i, 10 ≤ i → i ≤ 15 →
      carry e i = 0 ∧ carry h i = 1 ∧ carry k i = 1 ∧
      carry e (32-i) = 1 ∧ carry h (32-i) = 0 ∧ carry k (32-i) = 0) ∧
    (∀ i, i < 32 → m i ≤ 9) ∧
    (DecimalDigits.value q 30 = 1000999994876032339578500000099 ∧
      DecimalDigits.value q 30 % 9 = 8 ∧
      ¬ 3 ∣ DecimalDigits.value q 30 ∧
      DecimalDigits.value q 30 % 11 = 0) ∧
    ((8 : Nat) < 30-4 ∧ (8+2 : Nat) < 15 ∧
      (2*15 : Nat) < 32 ∧ 30 = 2*15 ∧ (29 : Nat) ≤ 30) := by
  dsimp only
  let q := controlRow 0
  let g := nextColumns q 30
  let e := nextColumns g 31
  let h := nextColumns e 32
  let k := nextColumns h 32
  let m := nextColumns k 32
  obtain ⟨hcq, hwq, hs0⟩ := checked_transitions (0 : Fin 5)
  change carry q 30 = 1 at hcq
  change nextWidth q 30 = 31 at hwq
  have hg : ∀ i, i < 31 → g i = controlRow 1 i :=
    fun i hi => hs0 ⟨i, hi⟩
  obtain ⟨hc1, hw1, hs1⟩ := checked_transitions (1 : Fin 5)
  have hcg : carry g 31 = 1 :=
    (carry_congr_upto g (controlRow 1) 31 hg 31 (Nat.le_refl 31)).trans hc1
  obtain ⟨hwg, he⟩ := advance_agreement 31 32 g
    (controlRow 1) (controlRow 2) hg hw1 (fun i hi => hs1 ⟨i, hi⟩)
  change ∀ i, i < 32 → e i = controlRow 2 i at he
  obtain ⟨hc2, hw2, hs2⟩ := checked_transitions (2 : Fin 5)
  have hce : carry e 32 = 0 :=
    (carry_congr_upto e (controlRow 2) 32 he 32 (Nat.le_refl 32)).trans hc2
  obtain ⟨hwe, hh⟩ := advance_agreement 32 32 e
    (controlRow 2) (controlRow 3) he hw2 (fun i hi => hs2 ⟨i, hi⟩)
  change ∀ i, i < 32 → h i = controlRow 3 i at hh
  obtain ⟨hc3, hw3, hs3⟩ := checked_transitions (3 : Fin 5)
  have hch : carry h 32 = 0 :=
    (carry_congr_upto h (controlRow 3) 32 hh 32 (Nat.le_refl 32)).trans hc3
  obtain ⟨hwh, hk⟩ := advance_agreement 32 32 h
    (controlRow 3) (controlRow 4) hh hw3 (fun i hi => hs3 ⟨i, hi⟩)
  change ∀ i, i < 32 → k i = controlRow 4 i at hk
  obtain ⟨hc4, hw4, hs4⟩ := checked_transitions (4 : Fin 5)
  have hck : carry k 32 = 0 :=
    (carry_congr_upto k (controlRow 4) 32 hk 32 (Nat.le_refl 32)).trans hc4
  obtain ⟨hwk, hm⟩ := advance_agreement 32 32 k
    (controlRow 4) (controlRow 5) hk hw4 (fun i hi => hs4 ⟨i, hi⟩)
  change ∀ i, i < 32 → m i = controlRow 5 i at hm
  obtain ⟨hE9, hE10, hNines, hE15, hH15, hK15, hM15⟩ := checked_row_facts
  have hcollar : ∀ i, 4 ≤ i → i < 8 → q i = 9 :=
    fun i hlo hi => checked_collar ⟨i, hi⟩ hlo
  have hnines : ∀ i, 10 ≤ i → i < 15 → e i = 9 := by
    intro i hlo hi
    exact (he i (Nat.lt_trans hi (by decide : 15 < 32))).trans
      (hNines ⟨i, hi⟩ hlo)
  have hports : ∀ i, 10 ≤ i → i ≤ 15 →
      carry e i = 0 ∧ carry h i = 1 ∧ carry k i = 1 ∧
      carry e (32-i) = 1 ∧ carry h (32-i) = 0 ∧ carry k (32-i) = 0 := by
    intro i hlo hi
    have hi32 : i ≤ 32 := Nat.le_trans hi (by decide : 15 ≤ 32)
    have him : 32-i ≤ 32 := Nat.sub_le 32 i
    obtain ⟨he0, hh1, hk1, he1, hh0, hk0⟩ :=
      checked_ports ⟨i, Nat.lt_of_le_of_lt hi (by decide : 15 < 16)⟩ hlo
    exact ⟨(carry_congr_upto e (controlRow 2) 32 he i hi32).trans he0,
      (carry_congr_upto h (controlRow 3) 32 hh i hi32).trans hh1,
      (carry_congr_upto k (controlRow 4) 32 hk i hi32).trans hk1,
      (carry_congr_upto e (controlRow 2) 32 he (32-i) him).trans he1,
      (carry_congr_upto h (controlRow 3) 32 hh (32-i) him).trans hh0,
      (carry_congr_upto k (controlRow 4) 32 hk (32-i) him).trans hk0⟩
  have hsmall : ∀ i, i < 32 → m i ≤ 9 := by
    intro i hi
    rw [hm i hi]
    exact checked_last ⟨i, hi⟩
  exact ⟨initial_admissible, checked_prefix, hcollar,
    ⟨hcq, hwq, hcg, hwg, hce, hwe, hch, hwh, hck, hwk⟩,
    hg, he, hh, hk, hm,
    ⟨(he 9 (by decide)).trans hE9, (he 10 (by decide)).trans hE10, hnines,
      (he 15 (by decide)).trans hE15, (hh 15 (by decide)).trans hH15,
      (hk 15 (by decide)).trans hK15, (hm 15 (by decide)).trans hM15⟩,
    hports, hsmall, checked_residues, by decide⟩

#print axioms even_source_boundary_control

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl
