import P196.N228RootSuffixCarry.Root114Windows
import P196.NeutralNineCap.RootOneGate
import P196.N76LiteralBridge.PeriodicAdapter

/-! Bind the new four-cell suffix projection to the original literal stream,
the neutral-nine return, and the known eight-cell-band return. All actual
prefixes, inlets, and complete physical edge hypotheses are retained.
No finite table or normalized transition is reevaluated here.
-/
namespace NeutralNineCap.Root114Gate

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The original literal frames keep their actual high-side prefix guards;
only their already checked complete window facts are used. -/
theorem literal_seven_options (X : Nat → List Nat)
    (hE : ∀ t, t<7 → Accept (tableFrame t) (X t) (X (t+1)))
    (P : List Nat) (d : Nat) (hroot : X 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] := by
  let C : Nat → Nat := fun t => if t=0 ∨ t%2=1 then 1 else 0
  let J : Nat → Nat := fun t =>
    if t=0 then 3+exitCarry (X 0).reverse 1
    else if t=2 then 4+exitCarry (X 2).reverse 1
    else if t=4 then 1+exitCarry (X 4).reverse 0
    else 1+exitCarry (X 6).reverse 1
  have h0 : Accept f0 (X 0) (X 1) := by
    simpa only [frame0_eq] using hE 0 (by decide)
  have h1 : Accept f1 (X 1) (X 2) := by
    simpa only [frame1_eq] using hE 1 (by decide)
  have h2 : Accept f2 (X 2) (X 3) := by
    simpa only [frame2_eq] using hE 2 (by decide)
  have h3 : Accept f3 (X 3) (X 4) := by
    simpa only [frame3_eq] using hE 3 (by decide)
  have h4 : Accept f4 (X 4) (X 5) := by
    simpa only [frame4_eq] using hE 4 (by decide)
  have h5 : Accept f5 (X 5) (X 6) := by
    simpa only [frame5_eq] using hE 5 (by decide)
  have h6 : Accept f6 (X 6) (X 7) := by
    simpa only [frame6_eq] using hE 6 (by decide)
  have hw : OpeningWindows X C J := {
    source_bounded := fun t ht => (hE t ht).1
    low_binary := by
      intro t ht
      dsimp only [C]
      split <;> decide
    window0 := by simpa [C,J] using ((accept0 _ _).mp h0).2
    window1 := by simpa [C] using ((accept1 _ _).mp h1).2.2
    window2 := by simpa [C,J] using ((accept2 _ _).mp h2).2
    window3 := by simpa [C] using ((accept3 _ _).mp h3).2.2
    window4 := by simpa [C,J] using ((accept4 _ _).mp h4).2
    window5 := by simpa [C] using ((accept5 _ _).mp h5).2.2
    window6 := by simpa [C,J] using ((accept6 _ _).mp h6).2 }
  exact seven_window_options X C J hw P d hroot

/-- The three real lap roots of the unchanged original First228 stream
obey the suffix restriction. The genuine full return is kept. -/
theorem first228_lap_root_options (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (j : Fin 3) (P : List Nat) (d : Nat)
    (hroot : Q (76*j.val)=P++[d,1,1,4]) : d∈[0,4,5,13,14] := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_seven_options (fun i => Q (76*j.val+i)) ?_ P d
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*j.val+i<228 := by have hj := j.isLt; omega
  have ht' : 76*j.val+i+1<228 := by have hj := j.isLt; omega
  have hm : (76*j.val+i)%76=i := by have hj := j.isLt; omega
  have hz : (76*j.val+i+1)%228=76*j.val+(i+1) := by omega
  have he := hl (76*j.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- Neutral phase5 has phase1's synthetic right frame, and phase6 has
phase0's synthetic right frame. Their original literal prefix guards
are different; these are equalities only after the actual right-frame
construction has replaced those guards. -/
private theorem neutral_opening_windows (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) :
    OpeningWindows (fun t => [9,9]++Q t) C (fun t => 9*C t) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h5a : Accept (rightFrame (tableFrame 1) (C 5) (9*C 5) 9)
      ([9,9]++Q 5) ([9,9]++Q 6) := h5.2
  have h6a : Accept (rightFrame (tableFrame 0) (C 6) (9*C 6) 9)
      ([9,9]++Q 6) ([9,9]++Q 7) := h6.2
  exact {
    source_bounded := fun t ht => (h t (by omega)).2.1
    low_binary := fun t ht => (h t (by omega)).1
    window0 := by
      simpa using existingNeutralTenEvenWindow 0 (C 0) (Q 0) (Q 1)
        (Or.inl rfl) h0.1 h0.2
    window1 := by
      simpa using existingNeutralTenOddWindow 1 (C 1) (Q 1) (Q 2)
        (Or.inl rfl) h1.1 h1.2
    window2 := by
      simpa using existingNeutralTenEvenWindow 2 (C 2) (Q 2) (Q 3)
        (Or.inr (Or.inl rfl)) h2.1 h2.2
    window3 := by
      simpa using existingNeutralTenOddWindow 3 (C 3) (Q 3) (Q 4)
        (Or.inr rfl) h3.1 h3.2
    window4 := by
      simpa using existingNeutralTenEvenWindow 4 (C 4) (Q 4) (Q 5)
        (Or.inr (Or.inr rfl)) h4.1 h4.2
    window5 := by
      simpa using existingNeutralTenOddWindow 1 (C 5) (Q 5) (Q 6)
        (Or.inl rfl) h5.1 h5a
    window6 := by
      simpa using existingNeutralTenEvenWindow 0 (C 6) (Q 6) (Q 7)
        (Or.inl rfl) h6.1 h6a }

theorem returning_neutral_full_root_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (d : Nat) (hroot : [9,9]++Q 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] :=
  seven_window_options (fun t => [9,9]++Q t) C (fun t => 9*C t)
    (neutral_opening_windows C Q h) P d hroot

theorem returning_neutral_root_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (d : Nat) (hroot : Q 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] := by
  apply returning_neutral_full_root_options C Q h ([9,9]++P) d
  rw [hroot,List.append_assoc]

/-- Both actual streams are rotated together at roots0,76,152. -/
theorem returning_neutral_lap_root_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (d : Nat)
    (hroot : Q (76*j.val)=P++[d,1,1,4]) : d∈[0,4,5,13,14] := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  apply returning_neutral_root_options _ _ hr P d
  simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hroot

private theorem eight_opening_edge (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<7) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hs := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using hs

private theorem eight_opening_windows (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    OpeningWindows (fun t => word t++R t)
      (fun t => if t%2=0 then 1 else 0) (fun _ => 9) := by
  have h0 := eight_opening_edge k R hk h 0 (by decide)
  have h1 := eight_opening_edge k R hk h 1 (by decide)
  have h2 := eight_opening_edge k R hk h 2 (by decide)
  have h3 := eight_opening_edge k R hk h 3 (by decide)
  have h4 := eight_opening_edge k R hk h 4 (by decide)
  have h5 := eight_opening_edge k R hk h 5 (by decide)
  have h6 := eight_opening_edge k R hk h 6 (by decide)
  have h5a : Accept (rightFrameAt 1) (word 5++R 5) (word 6++R 6) := h5
  have h6a : Accept (rightFrameAt 0) (word 6++R 6) (word 7++R 7) := h6
  exact {
    source_bounded := fun t ht => (eight_opening_edge k R hk h t ht).1
    low_binary := by intro t ht; split <;> decide
    window0 := by
      simpa using existingEight914EvenWindow 0
        (word 0++R 0) (word 1++R 1) (Or.inl rfl) h0
    window1 := by
      simpa using existingEight914OddWindow 1
        (word 1++R 1) (word 2++R 2) (Or.inl rfl) h1
    window2 := by
      simpa using existingEight914EvenWindow 2
        (word 2++R 2) (word 3++R 3) (Or.inr (Or.inl rfl)) h2
    window3 := by
      simpa using existingEight914OddWindow 3
        (word 3++R 3) (word 4++R 4) (Or.inr rfl) h3
    window4 := by
      simpa using existingEight914EvenWindow 4
        (word 4++R 4) (word 5++R 5) (Or.inr (Or.inr rfl)) h4
    window5 := by
      simpa using existingEight914OddWindow 1
        (word 5++R 5) (word 6++R 6) (Or.inl rfl) h5a
    window6 := by
      simpa using existingEight914EvenWindow 0
        (word 6++R 6) (word 7++R 7) (Or.inl rfl) h6a }

/-- The arbitrary actual source prefix includes the entire known bulk
collar. The seven opening edges are taken from the full304*k return. -/
theorem returning_eight_full_root_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hroot : word 0++R 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] :=
  seven_window_options (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (eight_opening_windows k R hk h) P d hroot

theorem returning_eight_root_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hroot : R 0=P++[d,1,1,4]) :
    d∈[0,4,5,13,14] := by
  apply returning_eight_full_root_options k R hk h (word 0++P) d
  rw [hroot,List.append_assoc]

/-- The local CopyInterface suffix cannot extend to a returned cap.
Its single accepted opening edge is not contradicted. -/
theorem returning_eight_not_tail_two_one_one_four (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat) :
    R 0≠P++[2,1,1,4] := by
  intro hroot
  have hd := returning_eight_root_options k R hk h P 2 hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  omega

#print axioms literal_seven_options
#print axioms first228_lap_root_options
#print axioms returning_neutral_full_root_options
#print axioms returning_neutral_root_options
#print axioms returning_neutral_lap_root_options
#print axioms returning_eight_full_root_options
#print axioms returning_eight_root_options
#print axioms returning_eight_not_tail_two_one_one_four


end NeutralNineCap.Root114Gate

