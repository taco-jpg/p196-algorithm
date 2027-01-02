import P196.OriginalMotifSaturatedInverseCells

/-! Source-only finite spatial composition of the inverse-cell theorem.
The original packed-digit adapter must supply these exact column equations.
No temporal period, inverse uniqueness, or additional graph table is used. -/
namespace P196.OriginalMotifSaturatedSpatial
open P196.OriginalMotifSaturatedInverseCells

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Exact flat/growth equations at each spatial cell. The growth-phase
high output is the next inner cut's actual high digit at the next time. -/
def FlatGrowthColumns (N : Nat) (a b l h : Nat → Nat → Nat) : Prop :=
  ∀ i, i < N → ∀ r,
    a i (2*r+1)+10*l (i+1) (2*r) =
      a i (2*r)+b i (2*r)+l i (2*r) ∧
    b i (2*r+1)+10*h i (2*r) =
      a i (2*r)+b i (2*r)+h (i+1) (2*r) ∧
    a i (2*r+2)+10*l (i+1) (2*r+1) =
      a i (2*r+1)+b i (2*r+1)+l i (2*r+1) ∧
    b (i+1) (2*r+2)+10*h i (2*r+1) =
      a i (2*r+1)+b i (2*r+1)+h (i+1) (2*r+1)

/-- The same inverse family at cut i after discarding q flat/growth pairs.
The stored high digit is always the digit after the corresponding growth. -/
def ShiftedFamily (k i q : Nat) (l h b : Nat → Nat → Nat) : Prop :=
  InverseFamily k (fun t => l i (t+2*q)) (fun t => h i (t+2*q))
    (fun r => b i (2*r+2*q+2))

private theorem one_cut
    (N k i q : Nat) (a b l h : Nat → Nat → Nat)
    (hk : k ≤ 1) (hi : i < N)
    (ha : ∀ j, j < N → ∀ t, a j t ≤ 9)
    (hb : ∀ j, j < N → ∀ t, b j t ≤ 9)
    (hl : ∀ j, j ≤ N → ∀ t, l j t ≤ 1)
    (he : FlatGrowthColumns N a b l h)
    (hf : ShiftedFamily k (i+1) q l h b) :
    ShiftedFamily k i (q+1) l h b := by
  have ht := inverse_family_tail k
    (fun t => a i (t+2*q)) (fun t => b i (t+2*q))
    (fun t => l i (t+2*q)) (fun t => h i (t+2*q))
    (fun t => l (i+1) (t+2*q)) (fun t => h (i+1) (t+2*q))
    (fun r => b (i+1) (2*r+2*q+2))
    hk (fun t => ha i hi _) (fun t => hb i hi _)
    (fun t => hl i (by omega) _) (fun t => hl (i+1) (by omega) _)
    hf
    (fun r => by
      simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using (he i hi (r+q)).1)
    (fun r => by
      simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using (he i hi (r+q)).2.1)
    (fun r => by
      simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using (he i hi (r+q)).2.2.1)
    (fun r => by
      simpa only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using (he i hi (r+q)).2.2.2)
  simpa only [ShiftedFamily, Nat.mul_add, Nat.mul_one,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht

/-- Transport from the homogeneous inner cut to every outer cut, losing
exactly one flat/growth pair per spatial step. No history is recreated. -/
theorem inverse_family_across_columns
    (N k : Nat) (a b l h : Nat → Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ j, j < N → ∀ t, a j t ≤ 9)
    (hb : ∀ j, j < N → ∀ t, b j t ≤ 9)
    (hl : ∀ j, j ≤ N → ∀ t, l j t ≤ 1)
    (he : FlatGrowthColumns N a b l h)
    (hf : ShiftedFamily k N 0 l h b) :
    ∀ q, q ≤ N → ShiftedFamily k (N-q) q l h b := by
  intro q
  induction q with
  | zero =>
    intro _
    simpa only [Nat.sub_zero] using hf
  | succ q ih =>
    intro hq
    have hpre := ih (by omega)
    let i := N-(q+1)
    have hi : i < N := by
      dsimp only [i]
      omega
    have hindex : i+1 = N-q := by
      dsimp only [i]
      omega
    have hinner : ShiftedFamily k (i+1) q l h b := by
      rw [hindex]
      exact hpre
    exact one_cut N k i q a b l h hk hi ha hb hl he hinner

/-- The actual outer boundary has zero incoming low carry and a leading
one after every growth. It cannot be reached from either homogeneous
inverse family through any finite number of exact decimal columns. -/
theorem inverse_family_columns_impossible
    (N k : Nat) (a b l h : Nat → Nat → Nat)
    (hk : k ≤ 1)
    (ha : ∀ j, j < N → ∀ t, a j t ≤ 9)
    (hb : ∀ j, j < N → ∀ t, b j t ≤ 9)
    (hl : ∀ j, j ≤ N → ∀ t, l j t ≤ 1)
    (he : FlatGrowthColumns N a b l h)
    (hf : ShiftedFamily k N 0 l h b)
    (hl0 : ∀ t, l 0 t = 0)
    (hb0 : ∀ r, b 0 (2*r+2) = 1) :
    False := by
  have hout := inverse_family_across_columns N k a b l h
    hk ha hb hl he hf N (Nat.le_refl N)
  simp only [Nat.sub_self, ShiftedFamily] at hout
  exact inverse_family_outer_contradiction k
    (fun t => l 0 (t+2*N)) (fun t => h 0 (t+2*N))
    (fun r => b 0 (2*r+2*N+2)) hout
    (fun t => hl0 _)
    (fun r => by
      simpa only [Nat.mul_add, Nat.add_assoc] using hb0 (r+N))

#print axioms FlatGrowthColumns
#print axioms ShiftedFamily
#print axioms inverse_family_across_columns
#print axioms inverse_family_columns_impossible
end P196.OriginalMotifSaturatedSpatial
