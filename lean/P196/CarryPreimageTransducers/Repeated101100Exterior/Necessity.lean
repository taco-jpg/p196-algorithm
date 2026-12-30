import P196.CarryPreimageTransducers.Repeated101100Exterior.Transfer

/-! Arbitrary temporal multiples and all phases are excluded in bases five
and six by a strict rank on complete actual second-column transfers. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100

theorem SourcePrefix.root_parameters {b k width phase : Nat}
    (P : SourcePrefix b (6*k) width (clock phase)) (hb : 2 ≤ b)
    (hk : 0 < k) (hw : 0 < width) :
    Allowed b ∧ ∀ t, t ≤ 6*k → P.coefficient 0 t=rootCoefficient b (phase+t) := by
  have hc := P.root_column (by omega) hw
  have hcolumn : PaperRootRun.CanonicalRootColumn b (6*k)
      (fun t => (rotatedSchedule k phase).getD t false) (P.coefficient 0) := by
    refine ⟨by omega,hc.coefficients,hc.closed,?_⟩
    intro t ht
    rw [clock_schedule k phase t hk ht]
    exact hc.steps t ht
  obtain ⟨ha,hvalue⟩ := canonical_column_coefficients b k phase hb hk
    (P.coefficient 0) (P.positive_first hw) hcolumn
  refine ⟨ha,?_⟩
  intro t ht
  by_cases hs : t < 6*k
  · exact hvalue t hs
  · have he : t=6*k := by omega
    rw [he,P.closed 0 hw,hvalue 0 (by omega)]
    unfold rootCoefficient
    congr 1
    omega

theorem PairStep.congr_index {b r s z w : Nat} {c d : Bool} (he : r%6=s%6) :
    PairStep b r z c d w ↔ PairStep b s z c d w := by
  have he' : (r+1)%6=(s+1)%6 := by omega
  simp only [PairStep,rootOutput,rootCoefficient,clock,Nat.zero_add,he,he']

/-- The second-column input ports are derived from the actual first
column, including its recorded high carry and overflow partner digit. -/
theorem SourcePrefix.pair_step {b k width phase : Nat}
    (P : SourcePrefix b (6*k) width (clock phase)) (hb : 2 ≤ b)
    (hk : 0 < k) (hw : 2 ≤ width) (t : Nat) (ht : t < 6*k) :
    PairStep b (phase+t) (P.coefficient 1 t) (P.carry 0 t) (P.carry 1 t)
      (P.coefficient 1 (t+1)) := by
  have hc := (P.root_parameters hb hk (by omega)).2
  have h0 := P.steps 0 (by omega) t ht
  have h1 := P.steps 1 (by omega) t ht
  rw [P.canonical t ht,hc t (by omega),hc (t+1) (by omega)] at h0
  have hg : clock phase t=clock 0 (phase+t) := by simp [clock]
  rw [hg] at h0 h1
  have ho : P.port 1 t=rootOutput b (phase+t) (P.carry 0 t) := h0.2
  rw [ho] at h1
  refine ⟨?_,h1.1⟩
  have hr := (root_local_iff _ _ _ _ _).mp h0.1
  simpa only [Nat.add_assoc] using hr

theorem SourcePrefix.block_rank {b k width phase : Nat}
    (P : SourcePrefix b (6*k) width (clock phase)) (hb : b=5 ∨ b=6)
    (hk : 0 < k) (hw : 2 ≤ width) (i : Nat) (hi : i < k) :
    rank b (phase%6) (P.coefficient 1 (6*(i+1))) < rank b (phase%6) (P.coefficient 1 (6*i)) := by
  have hbase : 2 ≤ b := by rcases hb with rfl | rfl <;> decide
  have h := pointwise_rank hb (Nat.mod_lt _ (by decide))
    (fun t => P.coefficient 1 (6*i+t)) (fun t => P.carry 0 (6*i+t))
    (fun t => P.carry 1 (6*i+t))
    (P.bounded 1 (by omega) (6*i+6) (by omega)) (by
      intro t ht
      have hs := P.pair_step hbase hk hw (6*i+t) (by omega)
      have he : (phase+(6*i+t))%6=(phase%6+t)%6 := by omega
      have hh := PairStep.congr_index (b := b) (z := P.coefficient 1 (6*i+t))
        (c := P.carry 0 (6*i+t)) (d := P.carry 1 (6*i+t))
        (w := P.coefficient 1 (6*i+t+1)) he
      simpa only [Nat.add_assoc] using hh.mp hs)
  simpa only [Nat.add_zero,show 6*i+6=6*(i+1) by omega] using h

theorem strict_rank_cannot_close (k : Nat) (hk : 0 < k) (v : Nat → Nat)
    (hs : ∀ i, i < k → v (i+1) < v i) (hc : v k=v 0) : False := by
  have hbound : ∀ i, i ≤ k → i+v i ≤ v 0 := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hstep := hs i (by omega)
      omega
  have hlast := hbound k (Nat.le_refl k)
  omega

theorem no_two_columns_five_six {b k width phase : Nat}
    (P : SourcePrefix b (6*k) width (clock phase)) (hb : b=5 ∨ b=6)
    (hk : 0 < k) (hw : 2 ≤ width) : False := by
  apply strict_rank_cannot_close k hk (fun i => rank b (phase%6) (P.coefficient 1 (6*i)))
  · intro i hi
    exact P.block_rank hb hk hw i hi
  · simp only [Nat.mul_zero,P.closed 1 (by omega)]

/-- Every genuine two-column rooted prefix already forces base four. -/
theorem two_columns_base_four {b k width phase : Nat}
    (P : SourcePrefix b (6*k) width (clock phase)) (hb : 2 ≤ b)
    (hk : 0 < k) (hw : 2 ≤ width) : b=4 := by
  have ha := (P.root_parameters hb hk (by omega)).1
  rcases ha with he | he | he
  · exact he
  · exact False.elim (no_two_columns_five_six P (Or.inl he) hk hw)
  · exact False.elim (no_two_columns_five_six P (Or.inr he) hk hw)

theorem actual_two_columns_base_four {b k width phase : Nat}
    (P : ActualPrefix b (6*k) width (clock phase)) (hb : 2 ≤ b)
    (hk : 0 < k) (hw : 2 ≤ width) : b=4 :=
  two_columns_base_four P.toSource hb hk hw

theorem reachable_cycle_base_four (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (h : PaperAdjacentOnes.ReachableCycle (PositionEdge b (6*k) (clock phase))
      (canonicalState (6*k) (clock phase))) : b=4 := by
  obtain ⟨q,hq⟩ := PaperAdjacentOnes.reachable_cycle_arbitrary_prefix h 2
  exact two_columns_base_four (prefixOfWalk hq) hb hk (by decide)

end P196.PaperRepeated101100Exterior
