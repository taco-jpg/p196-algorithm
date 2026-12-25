import P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven
import P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic

/-!
Physical pullback of the surviving-marker neighbour restrictions.
All coefficients and carry bits come from one complete source and its
literal five successors. No converse or actual-196 reachability is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions
open DecimalDigits FoldedDecimal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- A four-variable cancellation bridge; the surrounding physical
context never enters this Presburger calculation. -/
private theorem pullback_remainder_eq
    (a x y t : Nat)
    (h : y + 10*(a/10) = a+x+t) :
    y = a%10+x+t := by
  have hm := Nat.mod_add_div a 10
  omega

set_option synthInstance.maxSize 4096 in
private theorem source_neighbour_four_table :
    ∀ (A : Fin 19) (r v : Fin 2),
      let G := A.val%10+4+(A.val+r.val)/10
      let E := (G+1)%10+4+(G+v.val)/10
      4 ≤ E ∧ E ≤ 16 ∧
      ((E=4 ∨ E=7 ∨ E=8) →
        (A.val=5 ∨ A.val=7 ∨ A.val=8 ∨
          A.val=14 ∨ A.val=16 ∨ A.val=17)) := by
  decide

set_option synthInstance.maxSize 4096 in
private theorem source_neighbour_seven_table :
    ∀ (A : Fin 19) (r v : Fin 2),
      let G := A.val%10+7+(A.val+r.val)/10
      let E := (G+1)%10+7+(G+v.val)/10
      7 ≤ E ∧ E ≤ 16 ∧
      ((E=7 ∨ E=8 ∨ E=9 ∨ E=10 ∨ E=12 ∨ E=13 ∨ E=14 ∨ E=15) →
        (A.val≠1 ∧ A.val≠5 ∧ A.val≠10 ∧ A.val≠14) ∧
        (A.val=9 → r.val=0)) := by
  decide

/-- Proof-only factorization of the existing source-neighbour conclusions.
The two literal growth equations determine G and E from A and the two bits. -/
private theorem source_neighbour_scalar
    (x A G E r v : Nat)
    (hx : x=4 ∨ x=7) (hA : A≤18) (hr : r≤1) (hv : v≤1)
    (hG : G+10*(A/10) = A+x+(A+r)/10)
    (hE : E+10*((G+1)/10) = G+x+1+(G+v)/10) :
    x≤E ∧ E≤16 ∧
    (x=4 → (E=4 ∨ E=7 ∨ E=8) →
      (A=5 ∨ A=7 ∨ A=8 ∨ A=14 ∨ A=16 ∨ A=17)) ∧
    (x=7 → (E=7 ∨ E=8 ∨ E=9 ∨ E=10 ∨ E=12 ∨ E=13 ∨ E=14 ∨ E=15) →
      (A≠1 ∧ A≠5 ∧ A≠10 ∧ A≠14) ∧ (A=9 → r=0)) := by
  have hGform : G = A%10+x+(A+r)/10 :=
    pullback_remainder_eq A x G ((A+r)/10) hG
  have hEform : E = (G+1)%10+x+(G+v)/10 := by
    apply pullback_remainder_eq (G+1) x E ((G+v)/10)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hE
  rcases hx with h4 | h7
  · subst x
    have hrow :
        4≤E ∧ E≤16 ∧
        ((E=4 ∨ E=7 ∨ E=8) →
          (A=5 ∨ A=7 ∨ A=8 ∨ A=14 ∨ A=16 ∨ A=17)) := by
      simpa only [← hGform, ← hEform] using
        source_neighbour_four_table
          ⟨A, Nat.lt_succ_of_le hA⟩
          ⟨r, Nat.lt_succ_of_le hr⟩
          ⟨v, Nat.lt_succ_of_le hv⟩
    refine ⟨hrow.1, hrow.2.1, ?_, ?_⟩
    · intro _
      exact hrow.2.2
    · intro h
      cases h
  · subst x
    have hrow :
        7≤E ∧ E≤16 ∧
        ((E=7 ∨ E=8 ∨ E=9 ∨ E=10 ∨ E=12 ∨ E=13 ∨ E=14 ∨ E=15) →
          (A≠1 ∧ A≠5 ∧ A≠10 ∧ A≠14) ∧ (A=9 → r=0)) := by
      simpa only [← hGform, ← hEform] using
        source_neighbour_seven_table
          ⟨A, Nat.lt_succ_of_le hA⟩
          ⟨r, Nat.lt_succ_of_le hr⟩
          ⟨v, Nat.lt_succ_of_le hv⟩
    refine ⟨hrow.1, hrow.2.1, ?_, ?_⟩
    · intro h
      cases h
    · intro _
      exact hrow.2.2

/-- Width calculations are proved without any physical carry context. -/
private theorem neighbour_index_bounds (L W N j : Nat)
    (hj : j < L-4) (hW : W = L+1) (hN : N = L+2) :
    j+1 < L ∧ j+2 ≤ L ∧ j+1 < W ∧ j+2 ≤ W ∧
      j < N ∧ j+1 < N ∧ j+2 ≤ N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem neighbour_reflected_index (N i : Nat) :
    N-1-i = N-(i+1) := by
  omega

private theorem neighbour_backward_index (N i : Nat) (hi : i+1 ≤ N) :
    N-(i+1)+1 = N-i := by
  omega

private theorem neighbour_marker_quotients (x : Nat) (hx : x ≤ 8) :
    (x+1)/10 = 0 ∧ (x+10)/10 = 1 := by
  constructor <;> omega

/-- The shared ten in the second growth equation cancels in five Nat variables. -/
private theorem neighbour_growth_shift (E G x c b : Nat)
    (h : E+10*(c+1) = G+(x+10)+1+b) :
    E+10*c = G+x+1+b := by
  omega

/-- One physical derivation supplies both the source restriction and the
adjacent-four correlation, with all scalar facts shared between them. -/
private theorem physical_neighbour_data
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    ((q j = 4 ∧
      (q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
        q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) ∧
      (e (j+1) = 4 ∨ e (j+1) = 7 ∨ e (j+1) = 8)) ∨
    (q j = 7 ∧
      (q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧ q (j+1) ≠ 10 ∧ q (j+1) ≠ 14) ∧
      (e (j+1) = 7 ∨ e (j+1) = 8 ∨ e (j+1) = 9 ∨
        e (j+1) = 10 ∨ e (j+1) = 12 ∨ e (j+1) = 13 ∨
        e (j+1) = 14 ∨ e (j+1) = 15) ∧
      (q (j+1) = 9 → carry q (L-(j+2)) = 0))) ∧
    (q j = 4 → e (j+1) = 4 →
      nextColumns e N (j+1) = 9 ∧
      nextColumns (nextColumns e N) N (j+1) = 9 ∧
      nextColumns (nextColumns (nextColumns e N) N) N (j+1) = 9 ∧
      carry e (N-(j+2)) = 1 ∧
      carry (nextColumns e N) (N-(j+2)) = 1 ∧
      carry (nextColumns (nextColumns e N) N) (N-(j+2)) = 1) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → _
  intro hc0 hc1 hc2 hlow
  have hj4 : 4 ≤ j := Nat.le_trans (by decide : 4 ≤ 6) hj0
  have hj5 : 5 ≤ j := Nat.le_trans (by decide : 5 ≤ 6) hj0
  obtain ⟨hcq, hW, qp, hcg, hNN, gp, he0, he1, he2, he3, he4, estrip, hej⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  obtain ⟨_, _, hgj⟩ :=
    ZeroGapMarkerOutput.first_marker_output_strip
      q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change W = L+1 at hW
  change N = L+2 at hNN
  obtain ⟨j1L, j2L, j1W, j2W, jN, j1N, j2N⟩ :=
    neighbour_index_bounds L W N j hj hW hNN
  change carry g W = 1 at hcg
  change g j = q j+10 at hgj
  change e 0 = 1 at he0
  change e 1 = 0 at he1
  change e 2 = 10 at he2
  change e 3 = 0 at he3
  change e 4 = 10 at he4
  change e j = q j at hej
  change ∀ i, 5 ≤ i → i < j → e i = 9 at estrip
  have ga : Admissible W g := NormalizationBridge.admissible_next q L ha
  have ea : Admissible N e := NormalizationBridge.admissible_next g W ga
  have ha' : Admissible N h := by
    simpa only [nextWidth, hc0, if_true] using
      NormalizationBridge.admissible_next e N ea
  have ka : Admissible N k := by
    simpa only [nextWidth, hc1, if_true] using
      NormalizationBridge.admissible_next h N ha'
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W ga.2.2.1
  have eb := carry_bounded e N ea.2.2.1
  have hb := carry_bounded h N ha'.2.2.1
  have kb := carry_bounded k N ka.2.2.1
  have h47 : q j = 4 ∨ q j = 7 :=
    ZeroGapNonemptyMarkerFourSeven.physical_nonempty_marker_four_or_seven
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hc0 hc1 hc2 hlow
  have qloj : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j hj4 (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j hj4 (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    rw [qloj]
    exact (neighbour_marker_quotients (q j) hx).1
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    rw [gloj, hgj]
    simpa only [Nat.add_zero] using (neighbour_marker_quotients (q j) hx).2
  have qlo2 : carry q (j+2) = q (j+1)/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have glo2 : carry g (j+2) = (g (j+1)+1)/10 := by
    change (g (j+1)+carry g (j+1))/10 = (g (j+1)+1)/10
    rw [glo1]
  have qback1 : carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10 := by
    have hi : L-1-(j+1) = L-(j+2) :=
      neighbour_reflected_index L (j+1)
    simpa only [hi] using
      (folded_carry_transition q L (j+1) j1L ha.2.2.2.1).2
  have gback1 : carry g (W-(j+1)) =
      (g (j+1)+carry g (W-(j+2)))/10 := by
    have hi : W-1-(j+1) = W-(j+2) :=
      neighbour_reflected_index W (j+1)
    simpa only [hi] using
      (folded_carry_transition g W (j+1) j1W ga.2.2.2.1).2
  have eqG : g (j+1)+10*carry q (j+2) =
      q (j+1)+q j+carry q (L-(j+1)) := by
    have hh := next_column_overflow_interior q L (j+1) (Nat.succ_pos j) j1L
      ha.2.2.2.1 hcq
    have hi : L-(j+1)+1 = L-j :=
      neighbour_backward_index L j (Nat.le_of_lt j1L)
    have hp : j+1-1 = j := Nat.add_sub_cancel j 1
    simpa only [hi, hp, qhij, qlo1, Nat.add_zero] using hh
  have eqE : e (j+1)+10*carry g (j+2) =
      g (j+1)+q j+1+carry g (W-(j+1)) := by
    have hh := next_column_overflow_interior g W (j+1) (Nat.succ_pos j) j1W
      ga.2.2.2.1 hcg
    have hi : W-(j+1)+1 = W-j :=
      neighbour_backward_index W j (Nat.le_of_lt j1W)
    have hp : j+1-1 = j := Nat.add_sub_cancel j 1
    have hh' : e (j+1)+10*(carry g (j+2)+1) =
        g (j+1)+(q j+10)+1+carry g (W-(j+1)) := by
      simpa only [hi, hp, ghij, glo1, hgj] using hh
    exact neighbour_growth_shift (e (j+1)) (g (j+1)) (q j)
      (carry g (j+2)) (carry g (W-(j+1))) hh'
  have hA := ha.2.2.1 (j+1) j1L
  have hG := ga.2.2.1 (j+1) j1W
  have hpb := qb (j+2) j2L
  have hub := qb (L-(j+1)) (Nat.sub_le _ _)
  have hrb := qb (L-(j+2)) (Nat.sub_le _ _)
  have hvb := gb (W-(j+2)) (Nat.sub_le _ _)
  have hbb := gb (W-(j+1)) (Nat.sub_le _ _)
  have hcb := gb (j+2) j2W
  have sourceG : g (j+1)+10*(q (j+1)/10) =
      q (j+1)+q j+(q (j+1)+carry q (L-(j+2)))/10 := by
    simpa only [qlo2, qback1] using eqG
  have sourceE : e (j+1)+10*((g (j+1)+1)/10) =
      g (j+1)+q j+1+(g (j+1)+carry g (W-(j+2)))/10 := by
    simpa only [glo2, gback1] using eqE
  have sourceScalar := source_neighbour_scalar
    (q j) (q (j+1)) (g (j+1)) (e (j+1))
    (carry q (L-(j+2))) (carry g (W-(j+2)))
    h47 hA hrb hvb sourceG sourceE
  have hElower : q j ≤ e (j+1) := sourceScalar.1
  have hEupper : e (j+1) ≤ 16 := sourceScalar.2.1
  have heSmall : e j ≤ 8 := by simpa only [hej] using hx
  obtain ⟨eloj, ehij, hloj, hhij, kloj, khij, _⟩ :=
    ZeroGapNonemptyMarkerFourSeven.physical_marker_ports
      e N j hj0 jN ea.2.2.1 ea.2.2.2.1
      hc0 hc1 hc2 hlow he0 he1 he2 he3 he4 estrip heSmall
  have elo1 : carry e (j+1) = 0 := by
    change (e j+carry e j)/10 = 0
    rw [eloj, hej]
    exact (neighbour_marker_quotients (q j) hx).1
  have elo2 : carry e (j+2) = e (j+1)/10 := by
    change (e (j+1)+carry e (j+1))/10 = e (j+1)/10
    rw [elo1, Nat.add_zero]
  have hlo1 : carry h (j+1) = h j/10 := by
    change (h j+carry h j)/10 = h j/10
    rw [hloj, Nat.add_zero]
  have klo1 : carry k (j+1) = k j/10 := by
    change (k j+carry k j)/10 = k j/10
    rw [kloj, Nat.add_zero]
  have eback1 : carry e (N-(j+1)) =
      (e (j+1)+carry e (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi] using
      (folded_carry_transition e N (j+1) j1N ea.2.2.2.1).2
  have hback0 : carry h (N-j) =
      (h j+carry h (N-(j+1)))/10 := by
    have hi : N-1-j = N-(j+1) := neighbour_reflected_index N j
    simpa only [hi] using
      (folded_carry_transition h N j jN ha'.2.2.2.1).2
  have hback1 : carry h (N-(j+1)) =
      (h (j+1)+carry h (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi] using
      (folded_carry_transition h N (j+1) j1N ha'.2.2.2.1).2
  have kback0 : carry k (N-j) =
      (k j+carry k (N-(j+1)))/10 := by
    have hi : N-1-j = N-(j+1) := neighbour_reflected_index N j
    simpa only [hi] using
      (folded_carry_transition k N j jN ka.2.2.2.1).2
  have kback1 : carry k (N-(j+1)) =
      (k (j+1)+carry k (N-(j+2)))/10 := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi] using
      (folded_carry_transition k N (j+1) j1N ka.2.2.2.1).2
  have hhighH : (h j+carry h (N-(j+1)))/10 = 1 :=
    hback0.symm.trans hhij
  have hhighK : (k j+carry k (N-(j+1)))/10 = 1 :=
    kback0.symm.trans khij
  have emitH : h j = 2*q j+1+carry e (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := neighbour_reflected_index N j
    have hh : h j+10*(carry e (j+1)+carry e (N-j)) =
        2*e j+carry e j+carry e (N-(j+1)) := by
      simpa only [hi] using
        next_column_no_overflow e N j jN ea.2.2.2.1 hc0
    rw [elo1, ehij, eloj, hej] at hh
    simpa only [Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hh
  have emitH1 : h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
      2*e (j+1)+carry e (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi, elo1, Nat.add_zero] using
      next_column_no_overflow e N (j+1) j1N ea.2.2.2.1 hc0
  have emitK : k j+10*(carry h (j+1)+1) =
      2*h j+carry h (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := neighbour_reflected_index N j
    have hh := next_column_no_overflow h N j jN ha'.2.2.2.1 hc1
    change k j+10*(carry h (j+1)+carry h (N-j)) =
      2*h j+carry h j+carry h (N-1-j) at hh
    change carry h j = 0 at hloj
    change carry h (N-j) = 1 at hhij
    rw [hi, hhij, hloj, Nat.add_zero] at hh
    exact hh
  have emitK1 : k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
      2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi] using
      next_column_no_overflow h N (j+1) j1N ha'.2.2.2.1 hc1
  have emitM : m j+10*(carry k (j+1)+1) =
      2*k j+carry k (N-(j+1)) := by
    have hi : N-1-j = N-(j+1) := neighbour_reflected_index N j
    have hh := next_column_no_overflow k N j jN ka.2.2.2.1 hc2
    change m j+10*(carry k (j+1)+carry k (N-j)) =
      2*k j+carry k j+carry k (N-1-j) at hh
    change carry k j = 0 at kloj
    change carry k (N-j) = 1 at khij
    rw [hi, khij, kloj, Nat.add_zero] at hh
    exact hh
  have emitM1 : m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
      2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) := by
    have hi : N-1-(j+1) = N-(j+2) :=
      neighbour_reflected_index N (j+1)
    simpa only [hi] using
      next_column_no_overflow k N (j+1) j1N ka.2.2.2.1 hc2
  have scalarBits :
      carry e (j+2) ≤ 1 ∧ carry h (j+1) ≤ 1 ∧ carry h (j+2) ≤ 1 ∧
      carry k (j+1) ≤ 1 ∧ carry k (j+2) ≤ 1 ∧
      carry e (N-(j+1)) ≤ 1 ∧ carry e (N-(j+2)) ≤ 1 ∧
      carry h (N-(j+1)) ≤ 1 ∧ carry h (N-(j+2)) ≤ 1 ∧
      carry k (N-(j+1)) ≤ 1 ∧ carry k (N-(j+2)) ≤ 1 :=
    ⟨eb (j+2) j2N, hb (j+1) (Nat.le_of_lt j1N), hb (j+2) j2N,
      kb (j+1) (Nat.le_of_lt j1N), kb (j+2) j2N,
      eb (N-(j+1)) (Nat.sub_le _ _), eb (N-(j+2)) (Nat.sub_le _ _),
      hb (N-(j+1)) (Nat.sub_le _ _), hb (N-(j+2)) (Nat.sub_le _ _),
      kb (N-(j+1)) (Nat.sub_le _ _), kb (N-(j+2)) (Nat.sub_le _ _)⟩
  have scalarForward :
      carry e (j+2) = e (j+1)/10 ∧
      carry h (j+1) = h j/10 ∧
      carry h (j+2) = (h (j+1)+carry h (j+1))/10 ∧
      carry k (j+1) = k j/10 ∧
      carry k (j+2) = (k (j+1)+carry k (j+1))/10 :=
    ⟨elo2, hlo1, rfl, klo1, rfl⟩
  have scalarBack :
      carry e (N-(j+1)) = (e (j+1)+carry e (N-(j+2)))/10 ∧
      carry h (N-(j+1)) = (h (j+1)+carry h (N-(j+2)))/10 ∧
      carry k (N-(j+1)) = (k (j+1)+carry k (N-(j+2)))/10 :=
    ⟨eback1, hback1, kback1⟩
  have scalarHigh :
      (h j+carry h (N-(j+1)))/10 = 1 ∧
      (k j+carry k (N-(j+1)))/10 = 1 := ⟨hhighH, hhighK⟩
  have scalarEmissions :
      h j = 2*q j+1+carry e (N-(j+1)) ∧
      h (j+1)+10*(carry e (j+2)+carry e (N-(j+1))) =
        2*e (j+1)+carry e (N-(j+2)) ∧
      k j+10*(carry h (j+1)+1) = 2*h j+carry h (N-(j+1)) ∧
      k (j+1)+10*(carry h (j+2)+carry h (N-(j+1))) =
        2*h (j+1)+carry h (j+1)+carry h (N-(j+2)) ∧
      m j+10*(carry k (j+1)+1) = 2*k j+carry k (N-(j+1)) ∧
      m (j+1)+10*(carry k (j+2)+carry k (N-(j+1))) =
        2*k (j+1)+carry k (j+1)+carry k (N-(j+2)) :=
    ⟨emitH, emitH1, emitK, emitK1, emitM, emitM1⟩
  have scalarSmall : m j ≤ 9 ∧ m (j+1) ≤ 9 :=
    ⟨hlow j jN, hlow (j+1) j1N⟩
  obtain ⟨cut4, cut7⟩ := ZeroGapMarkerNeighbourArithmetic.marker_neighbour_restrictions
    (q j) (e (j+1)) (h j) (h (j+1)) (k j) (k (j+1)) (m j) (m (j+1))
    (carry e (j+2)) (carry h (j+1)) (carry h (j+2))
    (carry k (j+1)) (carry k (j+2))
    (carry e (N-(j+1))) (carry e (N-(j+2)))
    (carry h (N-(j+1))) (carry h (N-(j+2)))
    (carry k (N-(j+1))) (carry k (N-(j+2)))
    h47 hElower hEupper scalarBits scalarForward scalarBack scalarHigh
    scalarEmissions scalarSmall
  constructor
  · rcases h47 with h4 | h7
    · obtain ⟨_, _, _, _, _, _, hE4⟩ := cut4 h4
      have hA4 :
          q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
          q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17 := by
        exact sourceScalar.2.2.1 h4 hE4
      exact Or.inl ⟨h4, hA4, hE4⟩
    · have hE7 := cut7 h7
      have hA7 : q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧
          q (j+1) ≠ 10 ∧ q (j+1) ≠ 14 := by
        exact (sourceScalar.2.2.2 h7 hE7).1
      have hr0 : q (j+1) = 9 → carry q (L-(j+2)) = 0 := by
        exact (sourceScalar.2.2.2 h7 hE7).2
      exact Or.inr ⟨h7, hA7, hE7, hr0⟩
  
  · intro hfour hEfour
    change h (j+1) = 9 ∧ k (j+1) = 9 ∧ m (j+1) = 9 ∧
      carry e (N-(j+2)) = 1 ∧ carry h (N-(j+2)) = 1 ∧
      carry k (N-(j+2)) = 1
    exact ZeroGapMarkerNeighbourArithmetic.four_marker_next_four
      (q j) (e (j+1)) (h j) (h (j+1)) (k j) (k (j+1)) (m j) (m (j+1))
      (carry e (j+2)) (carry h (j+1)) (carry h (j+2))
      (carry k (j+1)) (carry k (j+2))
      (carry e (N-(j+1))) (carry e (N-(j+2)))
      (carry h (N-(j+1))) (carry h (N-(j+2)))
      (carry k (N-(j+1))) (carry k (N-(j+2)))
      h47 hElower hEupper scalarBits scalarForward scalarBack scalarHigh
      scalarEmissions scalarSmall hfour hEfour

/-- Necessary source-neighbour restrictions for the same complete five-step
history at a first low marker after a nonempty neutral collar. -/
theorem physical_nonempty_marker_neighbour_restrictions
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (q j = 4 ∧
      (q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
        q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17) ∧
      (e (j+1) = 4 ∨ e (j+1) = 7 ∨ e (j+1) = 8)) ∨
    (q j = 7 ∧
      (q (j+1) ≠ 1 ∧ q (j+1) ≠ 5 ∧ q (j+1) ≠ 10 ∧ q (j+1) ≠ 14) ∧
      (e (j+1) = 7 ∨ e (j+1) = 8 ∨ e (j+1) = 9 ∨
        e (j+1) = 10 ∨ e (j+1) = 12 ∨ e (j+1) = 13 ∨
        e (j+1) = 14 ∨ e (j+1) = 15) ∧
      (q (j+1) = 9 → carry q (L-(j+2)) = 0)) := by
  dsimp only
  intro hc0 hc1 hc2 hlow
  exact (physical_neighbour_data q L j ha h0 h1 h2 h3 hj0 hj hx hpre
    hc0 hc1 hc2 hlow).1

/-- After a nonempty first marker four, a four in the next column of the
second growth forces three subsequent nines and all three inward carries. -/
theorem physical_four_marker_next_four
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 4 →
    nextColumns e N (j+1) = 9 ∧
    nextColumns (nextColumns e N) N (j+1) = 9 ∧
    nextColumns (nextColumns (nextColumns e N) N) N (j+1) = 9 ∧
    carry e (N-(j+2)) = 1 ∧
    carry (nextColumns e N) (N-(j+2)) = 1 ∧
    carry (nextColumns (nextColumns e N) N) (N-(j+2)) = 1 := by
  dsimp only
  intro hc0 hc1 hc2 hlow hEfour
  exact (physical_neighbour_data q L j ha h0 h1 h2 h3 hj0 hj hx hpre
    hc0 hc1 hc2 hlow).2 hfour hEfour

#print axioms physical_nonempty_marker_neighbour_restrictions
#print axioms physical_four_marker_next_four
end P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions
