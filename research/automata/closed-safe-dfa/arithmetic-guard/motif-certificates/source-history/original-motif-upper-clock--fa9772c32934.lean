import P196.OriginalMotifWidthBudget
import P196.CentreEndpointDensity.UpperClock

/-!
Equality in the exact motif upper-period budget supplies the original 0001
overflow clock on the same finite interval. The generic equality clock is
imported unchanged from CentreEndpointDensity.UpperClock.

The periodic extension below contains only the already supplied finite
outer-column and carry observations. Its conclusion explicitly reduces the
observation index modulo the finite interval length. No future actual row,
full Frame occurrence, safety premise, 3/6-center assumption, finite scan,
or strict all-period exclusion is inferred from that extension.
-/
namespace P196.OriginalMotifUpperClock

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifPositiveReturn P196.OriginalMotifCycleBudget
open P196.OriginalMotifWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def gainSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gainSum g n + g n

private theorem nextWidth_eq_add_carry (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    nextWidth q L = L + carry q L := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  unfold nextWidth
  split <;> omega

/-- A finite actual interval with a returned outer column and equality in
the original lower-growth potential has the exact cyclic 0001 carry clock.
Every observed row on the right is within the supplied interval. -/
theorem actual_quarter_window_clock
    (q : Nat → Nat) (L T : Nat)
    (ha : Admissible L q) (hT : 0 < T)
    (hhead : (iterPairs q L T).2 0 = q 0)
    (hequality : T + 4*L = 4*(iterPairs q L T).1) :
    T % 4 = 0 ∧ ∃ k : Nat, k ≤ 3 ∧ ∀ j : Nat,
      carry (iterPairs q L ((k+j)%T)).2
        (iterPairs q L ((k+j)%T)).1 =
          if j%4=3 then 1 else 0 := by
  let Q := fun j => (iterPairs q L (j%T)).2 0
  let c := fun j => carry (iterPairs q L (j%T)).2
    ((iterPairs q L (j%T)).1-1)
  let g := fun j => carry (iterPairs q L (j%T)).2
    (iterPairs q L (j%T)).1
  have hqb : ∀ j, 0 < Q j ∧ Q j ≤ 18 := by
    intro j
    have had := iterPairs_admissible q L (j%T) ha
    exact ⟨had.2.1, had.2.2.1 0 had.1⟩
  have hcb : ∀ j, c j ≤ 1 := by
    intro j
    have had := iterPairs_admissible q L (j%T) ha
    exact carry_bounded _ _ had.2.2.1 _ (by omega)
  have hg : ∀ j, g j = (Q j+c j)/10 := by
    intro j
    exact (CentreEndpointDensity.actual_outer_step
      (iterPairs q L (j%T)).2 (iterPairs q L (j%T)).1
      (iterPairs_admissible q L (j%T) ha)).1
  have hn : ∀ j, Q (j+1) = CentreEndpointDensity.rootNext (Q j) (c j) := by
    intro j
    have hr : j%T < T := Nat.mod_lt j hT
    have hm : (j+1)%T = (j%T+1)%T := by
      calc
        (j+1)%T = (j%T+1%T)%T := Nat.add_mod j 1 T
        _ = (j%T+1)%T := by
          simpa only [Nat.mod_mod] using (Nat.add_mod (j%T) 1 T).symm
    have hs : (iterPairs q L (j%T+1)).2 0 =
        CentreEndpointDensity.rootNext (Q j) (c j) :=
      (CentreEndpointDensity.actual_outer_step
        (iterPairs q L (j%T)).2 (iterPairs q L (j%T)).1
        (iterPairs_admissible q L (j%T) ha)).2
    change (iterPairs q L ((j+1)%T)).2 0 =
      CentreEndpointDensity.rootNext (Q j) (c j)
    rw [hm]
    by_cases hsmall : j%T+1 < T
    · rw [Nat.mod_eq_of_lt hsmall]
      exact hs
    · have he : j%T+1 = T := by omega
      rw [he, Nat.mod_self]
      rw [he, hhead] at hs
      exact hs
  have hQmod : ∀ j, Q j = Q (j%T) := by
    intro j
    dsimp only [Q]
    rw [Nat.mod_mod]
  have hgmod : ∀ j, g j = g (j%T) := by
    intro j
    dsimp only [g]
    rw [Nat.mod_mod]
  have hsum : ∀ n : Nat, n ≤ T →
      L + gainSum g n = (iterPairs q L n).1 := by
    intro n
    induction n with
    | zero =>
        intro hn
        rfl
    | succ n ih =>
        intro hn
        have hnT : n < T := by omega
        have hp := ih (by omega)
        have hgn : g n =
            carry (iterPairs q L n).2 (iterPairs q L n).1 := by
          dsimp only [g]
          rw [Nat.mod_eq_of_lt hnT]
        have hw := nextWidth_eq_add_carry
          (iterPairs q L n).2 (iterPairs q L n).1
          (iterPairs_admissible q L n ha)
        change L + (gainSum g n + g n) =
          nextWidth (iterPairs q L n).2 (iterPairs q L n).1
        rw [←Nat.add_assoc, hp, hgn]
        exact hw.symm
  have hsat : T = 4*gainSum g T := by
    have h := hsum T (Nat.le_refl T)
    omega
  have hc := CentreEndpointDensity.quarter_clock_of_outer T Q c g (gainSum g)
    hT hqb hcb hg hn hQmod hgmod rfl (fun _ => rfl) hsat
  exact hc

/-- The upper equality t=8E in the exact terminal budget forces that same
finite clock. This uses three copies only to obtain the existing prefix room.
All terminalExtra observations retain their original finish ports and centers. -/
theorem motif_upper_budget_clock {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t = 8*budgetSum x t) :
    ∃ k : Nat, k ≤ 3 ∧ ∀ j : Nat,
      carry
        (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) ((k+j)%t)).2
        (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) ((k+j)%t)).1 =
        if j%4=3 then 1 else 0 := by
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have hready := (motif_edge_sound (C.edge i) 2).1
  have ha : Admissible L q := ready_admissible hready
  have hentry : foldPrefix L q = (C.frame i).word 2 := ready_fold hready
  have hreturn : C.frame (certificateState C i 2 t).1 = C.frame i :=
    congrArg C.frame hphase
  have hmotif := positive_frame_return_nonempty C i 2 t ht hreturn
  have hpos : 0 < (C.frame i).motif.length := List.length_pos_iff.mpr hmotif
  have hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (2+1)).length := by
    simp only [motifPower, List.length_append, List.length_nil]
    omega
  have hcoords :=
    certificate_return_initial_columns C i 2 q L t 3 ha hentry hreturn hroom
  have hhead : (iterPairs q L t).2 0 = q 0 := hcoords 0 (by decide)
  have hbudget := supplied_motif_phase_width_budget C i 2 t q L
    ha hentry hphase hroom
  have hterminal := phase_cycle_terminal_gain C i 2 t hphase x hx
  have hwidth := hbudget.1
  rw [hterminal] at hwidth
  have he : t+4*L = 4*(iterPairs q L t).1 := by omega
  exact (actual_quarter_window_clock q L t ha ht hhead he).2

#print axioms P196.OriginalMotifUpperClock.actual_quarter_window_clock
#print axioms P196.OriginalMotifUpperClock.motif_upper_budget_clock

end P196.OriginalMotifUpperClock
