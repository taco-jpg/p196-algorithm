import P196.Periodic.AffineReturns.AffineDynamics.Graph

/-! Exact matrix powers: transient rows vanish and the remaining part is periodic. -/

namespace PaperAffineDynamics

open PaperAffineRuns
open MovingCorridorFlux (prefixSum)

def matrixMul (r : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  dot r (A i) (fun k => B k j)

theorem matrixMul_assoc (r : Nat) (A B C : Nat → Nat → Int) (i j : Nat) :
    matrixMul r (matrixMul r A B) C i j = matrixMul r A (matrixMul r B C) i j := by
  unfold matrixMul dot
  calc
    _ = prefixSum (fun k => prefixSum (fun l => A i l * (B l k * C k j)) r) r := by
      apply sum_congr
      intro k hk
      rw [← sum_mul_right]
      apply sum_congr
      intro l hl
      exact Int.mul_assoc _ _ _
    _ = prefixSum (fun l => prefixSum (fun k => A i l * (B l k * C k j)) r) r :=
      sum_swap _ r r
    _ = _ := by
      apply sum_congr
      intro l hl
      exact sum_mul_left _ _ _

theorem dot_delta_left (r i : Nat) (x : Nat → Int) (hi : i < r) :
    dot r (fun k => if i = k then 1 else 0) x = x i := by
  unfold dot
  rw [sum_congr _ (fun k => if k = i then x i else 0) r
    (by
      intro k hk
      by_cases he : i = k
      · subst k; simp
      · have hki : k ≠ i := Ne.symm he
        simp [he,hki]),sum_single,if_pos hi]

theorem dot_delta_right (r j : Nat) (x : Nat → Int) (hj : j < r) :
    dot r x (fun k => if k = j then 1 else 0) = x j := by
  unfold dot
  rw [sum_congr _ (fun k => if k = j then x j else 0) r
    (by intro k hk; by_cases he : k = j <;> simp [he]),sum_single,if_pos hj]

private theorem nonzero_sum_term (f : Nat → Int) (r : Nat) (hs : prefixSum f r ≠ 0) :
    ∃ k, k < r ∧ f k ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  apply hs
  apply sum_zero
  intro k hk
  by_cases he : f k = 0
  · exact he
  · exact False.elim (hn ⟨k,hk,he⟩)

namespace ConservedGraph

variable {r : Nat} (G : ConservedGraph r)

def power (G : ConservedGraph r) : Nat → Nat → Nat → Int
  | 0, i, j => if i = j then 1 else 0
  | t+1, i, j => matrixMul r G.matrix (power G t) i j

theorem power_add (a b : Nat) (i j : Fin r) :
    G.power (a+b) i.val j.val = matrixMul r (G.power b) (G.power a) i.val j.val := by
  induction b generalizing i j with
  | zero =>
    simp only [Nat.add_zero]
    exact (dot_delta_left r i.val (fun k => G.power a k j.val) i.isLt).symm
  | succ b ih =>
    change matrixMul r G.matrix (G.power (a+b)) i.val j.val =
      matrixMul r (matrixMul r G.matrix (G.power b)) (G.power a) i.val j.val
    rw [matrixMul_assoc]
    apply sum_congr
    intro k hk
    dsimp only
    rw [ih ⟨k,hk⟩ j]

theorem power_nonnegative (t : Nat) (i j : Fin r) : 0 ≤ G.power t i.val j.val := by
  induction t generalizing i with
  | zero => unfold power; split <;> omega
  | succ t ih =>
    apply sum_nonneg
    intro k hk
    exact Int.mul_nonneg (G.nonnegative i.val i.isLt k hk) (ih ⟨k,hk⟩)

/-- A nonzero matrix-power entry supplies a literal path in the original graph. -/
theorem power_support (t : Nat) (i j : Fin r) (hn : G.power t i.val j.val ≠ 0) :
    ∃ x : Nat → Fin r, G.Walk t x ∧ x 0 = j ∧ x t = i := by
  induction t generalizing i with
  | zero =>
    have hij : i = j := by
      apply Fin.ext
      by_cases he : i.val = j.val
      · exact he
      · simp [power,he] at hn
    subst i
    exact ⟨fun _ => j,by intro t ht; omega,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨k,hk,hne⟩ := nonzero_sum_term
      (fun k => G.matrix i.val k * G.power t k j.val) r hn
    have hpn : G.power t k j.val ≠ 0 := by
      intro hz
      simp only [hz,Int.mul_zero] at hne
      contradiction
    have han : G.matrix i.val k ≠ 0 := by
      intro hz
      simp only [hz,Int.zero_mul] at hne
      contradiction
    have hedge : G.Edge ⟨k,hk⟩ i := by
      have hnn := G.nonnegative i.val i.isLt k hk
      unfold Edge
      dsimp only
      omega
    obtain ⟨x,hx,hx0,hxt⟩ := ih ⟨k,hk⟩ hpn
    let y : Nat → Fin r := fun s => if s ≤ t then x s else i
    refine ⟨y,?_,?_,?_⟩
    · intro s hs
      by_cases hst : s < t
      · simpa only [y,if_pos (show s ≤ t by omega),
          if_pos (show s+1 ≤ t by omega)] using hx s hst
      · have he : s = t := by omega
        subst s
        simpa only [y,if_pos (Nat.le_refl t),if_neg (by omega : ¬ t+1 ≤ t),hxt] using hedge
    · simpa only [y,if_pos (Nat.zero_le t)] using hx0
    · simp only [y,if_neg (by omega : ¬ t+1 ≤ t)]

/-- Every transient row of every actual matrix power from time r onward vanishes. -/
theorem transient_power_zero (t : Nat) (ht : r ≤ t) (i j : Fin r)
    (hi : ¬ G.Cyclic i) : G.power t i.val j.val = 0 := by
  by_cases hz : G.power t i.val j.val = 0
  · exact hz
  · obtain ⟨x,hx,hx0,hxt⟩ := G.power_support t i j hz
    have hw : G.Walk r (fun s => x (t-r+s)) := by
      intro s hs
      simpa only [Nat.add_assoc] using hx (t-r+s) (by omega)
    have hc := G.long_walk_terminal_cyclic (fun s => x (t-r+s)) hw
    have he : t-r+r = t := by omega
    dsimp only at hc
    rw [he,hxt] at hc
    exact False.elim (hi hc)

theorem cyclic_iter (i : Fin r) (hi : G.Cyclic i) (t : Nat) :
    G.Cyclic (iter G.next i t) := by
  induction t with
  | zero => exact hi
  | succ t ih => exact G.cyclic_next _ ih

theorem cyclic_matrix_entry (i j : Fin r) (hj : G.Cyclic j) :
    G.matrix i.val j.val = if i = G.next j then 1 else 0 := by
  have hc := (G.cyclic_column j hj).1
  by_cases he : i = G.next j
  · subst i; simpa using hc.1
  · simpa only [if_neg he] using hc.2 i he

theorem cyclic_power_column (t : Nat) (i j : Fin r) (hj : G.Cyclic j) :
    G.power t i.val j.val = if i = iter G.next j t then 1 else 0 := by
  induction t generalizing i with
  | zero => simp [power,iter,Fin.ext_iff]
  | succ t ih =>
    let v := iter G.next j t
    have hv : G.Cyclic v := G.cyclic_iter j hj t
    have hp : G.power (t+1) i.val j.val = G.matrix i.val v.val := by
      change prefixSum (fun k => G.matrix i.val k * G.power t k j.val) r = _
      rw [sum_congr _ (fun k => if k = v.val then G.matrix i.val v.val else 0) r
        (by
          intro k hk
          have hh := ih ⟨k,hk⟩
          change G.power t k j.val = if (⟨k,hk⟩ : Fin r) = v then 1 else 0 at hh
          rw [hh]
          by_cases he : k = v.val
          · have hf : (⟨k,hk⟩ : Fin r) = v := Fin.ext he
            simp [he,hf]
          · have hf : (⟨k,hk⟩ : Fin r) ≠ v := by intro e; exact he (congrArg Fin.val e)
            simp [he,hf]),sum_single,if_pos v.isLt]
    rw [hp,G.cyclic_matrix_entry i v hv]
    rfl

/-- Every common period of the actual directed cycles gives the exact
matrix identity A^(r+p)=A^r; no power periodicity is assumed. -/
theorem power_period_at_dimension (p : Nat)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i) (i j : Fin r) :
    G.power (r+p) i.val j.val = G.power r i.val j.val := by
  rw [G.power_add]
  change prefixSum (fun k => G.power p i.val k * G.power r k j.val) r = _
  rw [sum_congr _ (fun k => if k = i.val then G.power r i.val j.val else 0) r
    (by
      intro k hk
      dsimp only
      by_cases hc : G.Cyclic ⟨k,hk⟩
      · have he := G.cyclic_power_column p i ⟨k,hk⟩ hc
        rw [hp ⟨k,hk⟩ hc] at he
        rw [he]
        by_cases hki : k = i.val
        · have hf : i = (⟨k,hk⟩ : Fin r) := Fin.ext hki.symm
          rw [if_pos hf,if_pos hki,Int.one_mul,hki]
        · have hf : i ≠ (⟨k,hk⟩ : Fin r) := by intro e; exact hki (congrArg Fin.val e).symm
          simp [hf,hki]
      · have hz := G.transient_power_zero r (Nat.le_refl _) ⟨k,hk⟩ j hc
        change G.power r k j.val = 0 at hz
        by_cases hki : k = i.val
        · subst k
          simp [hz]
        · simp [hki,hz]),sum_single,if_pos i.isLt]

theorem power_periodic (p : Nat)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i)
    (t : Nat) (ht : r ≤ t) (i j : Fin r) :
    G.power (t+p) i.val j.val = G.power t i.val j.val := by
  have hall : ∀ n, ∀ i j : Fin r,
      G.power (r+n+p) i.val j.val = G.power (r+n) i.val j.val := by
    intro n
    induction n with
    | zero => intro i j; simpa using G.power_period_at_dimension p hp i j
    | succ n ih =>
      intro i j
      rw [show r+(n+1)+p = (r+n+p)+1 by omega,
        show r+(n+1) = (r+n)+1 by omega]
      change prefixSum (fun k => G.matrix i.val k * G.power (r+n+p) k j.val) r =
        prefixSum (fun k => G.matrix i.val k * G.power (r+n) k j.val) r
      apply sum_congr
      intro k hk
      dsimp only
      rw [ih ⟨k,hk⟩ j]
  have hh := hall (t-r) i j
  simpa only [show r+(t-r)=t by omega] using hh

theorem common_power_periodic (t : Nat) (ht : r ≤ t) (i j : Fin r) :
    G.power (t+G.commonPeriod) i.val j.val = G.power t i.val j.val :=
  G.power_periodic G.commonPeriod G.commonPeriod_spec t ht i j

end ConservedGraph
end PaperAffineDynamics
