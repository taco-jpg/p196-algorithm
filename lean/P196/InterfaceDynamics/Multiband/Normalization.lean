import P196.InterfaceDynamics.Multiband.Model

/-! Exact same-length normalization of one nested layer. This accounts for
every first band digit, final carry and stable tail, for arbitrary bounded
inner words and either entering carry. -/

namespace PaperMultiBand

open Agent109

def wrapDigits (B : Word) (s m : Nat) (C : Word) (e : Nat) : Word :=
  let D := norm B e
  let N := norm C (kOf s)
  let E := norm B.reverse (kOf s)
  D.1 ++ [entrance s D.2] ++ List.replicate m (tOf s) ++ N.1 ++
    [entrance s N.2] ++ List.replicate m (tOf s) ++ E.1

theorem norm_wrap (B C : Word) (s m e : Nat) (hB : Bounded B)
    (hC : Bounded C) (hs : s ≤ 18) (hn : s ≠ 9) (he : e ≤ 1) :
    norm (wrap B s (m + 1) C) e =
      (wrapDigits B s m C e, (norm B.reverse (kOf s)).2) := by
  have hD := norm_carry_le B e hB he
  have hN := norm_carry_le C (kOf s) hC (kOf_le_one s)
  simp only [wrap, norm_append, norm_band s m _ hs hn hD,
    norm_band s m _ hs hn hN, wrapDigits, entrance]
  simp only [List.singleton_append, List.append_assoc]

theorem normalize_wrap (B C : Word) (s m : Nat) (hB : Bounded B)
    (hC : Bounded C) (hs : s ≤ 18) (hn : s ≠ 9) :
    normalize (wrap B s (m + 1) C) 0 =
      wrapDigits B s m C 0 ++ carryWord (norm B.reverse (kOf s)).2 := by
  rw [normalize_eq_norm, norm_wrap B C s m 0 hB hC hs hn (by omega)]

theorem actual_overflow (l : Layer) (ls : List Layer) (C : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) :
    (norm (source (l :: ls) C) 0).2 = Agent2Exterior.overflow l.symbol l.block := by
  have h := valid_tail l ls hl
  rw [source, show l.extra + 2 = (l.extra + 1) + 1 by omega,
    norm_wrap l.block _ l.symbol (l.extra + 1) 0 h.1.1
      (source_bounded ls C h.2 hC) h.1.2.1 h.1.2.2 (by omega)]
  simp only [Agent2Exterior.overflow, norm_agrees, kOf_eq_div l.symbol h.1.2.1]

theorem actual_overflow_bit (s : Nat) (B : Word) (hB : Bounded B) (hs : s ≤ 18) :
    Agent2Exterior.overflow s B ≤ 1 := by
  rw [Agent2Exterior.overflow, ← kOf_eq_div s hs, ← norm_agrees]
  exact norm_carry_le B.reverse (kOf s) (bounded_reverse B hB) (kOf_le_one s)

/-- Exact outgoing-carry mass, used in the unreduced integer charge identity. -/
def carryMass : Word → Nat → Nat
  | [], _ => 0
  | a :: as, e => (a + e) / 10 + carryMass as ((a + e) / 10)

theorem norm_sum_exact (W : Word) (e : Nat) :
    (norm W e).1.sum + (norm W e).2 + 9 * carryMass W e = W.sum + e := by
  induction W generalizing e with
  | nil => simp [norm, carryMass]
  | cons a as ih =>
      have ht := ih ((a + e) / 10)
      have hd := Nat.mod_add_div (a + e) 10
      simp only [norm, carryMass, List.sum_cons]
      omega

end PaperMultiBand

#print axioms PaperMultiBand.norm_wrap
#print axioms PaperMultiBand.actual_overflow
#print axioms PaperMultiBand.norm_sum_exact
