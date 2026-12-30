import P196.InterfaceDynamics.Multiband.Normalization

/-! Exact reflected alignment for any number of nested bands. The overflow
case retains the appended leading1 and its shifted partner positions. -/

namespace PaperMultiBand

open Agent109

theorem pair_padded (X Y Z : Word) (m t : Nat) (h : X.length = Y.length) :
    pair (X ++ List.replicate m t ++ Z ++ List.replicate m t ++ Y) =
      wrap (zipAdd X Y.reverse) (t + t) m (pair Z) := by
  have hp := pair_split X [] Z [] Y m 0 t 0 h rfl
  simpa [wrap, zipAdd] using hp

theorem pair_wrap_nooverflow (B C : Word) (s m e : Nat) :
    pair (wrapDigits B s (m + 1) C e) =
      wrap (zipAdd ((norm B e).1 ++ [entrance s (norm B e).2])
        ((norm B.reverse (kOf s)).1.reverse ++ [tOf s]))
        (phase s) m (rawCenter s C 0) := by
  have hp := pair_padded ((norm B e).1 ++ [entrance s (norm B e).2])
    ([tOf s] ++ (norm B.reverse (kOf s)).1) (coreDigits s C 0) m (tOf s)
    (by simp [norm_length])
  have hw : wrapDigits B s (m + 1) C e =
      ((norm B e).1 ++ [entrance s (norm B e).2]) ++ List.replicate m (tOf s) ++
        coreDigits s C 0 ++ List.replicate m (tOf s) ++
        ([tOf s] ++ (norm B.reverse (kOf s)).1) := by
    simp only [wrapDigits, coreDigits, if_pos rfl, ite_true, List.replicate_succ', List.append_assoc]
  rw [hw]
  simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    rawCenter, phase] using hp

theorem pair_wrap_overflow (B C : Word) (s m e : Nat) :
    pair (wrapDigits B s m C e ++ [1]) =
      wrap (zipAdd ((norm B e).1 ++ [entrance s (norm B e).2])
        ([1] ++ (norm B.reverse (kOf s)).1.reverse))
        (phase s) m (rawCenter s C 1) := by
  have hp := pair_padded ((norm B e).1 ++ [entrance s (norm B e).2])
    ((norm B.reverse (kOf s)).1 ++ [1]) (coreDigits s C 1) m (tOf s)
    (by simp [norm_length])
  have hw : wrapDigits B s m C e ++ [1] =
      ((norm B e).1 ++ [entrance s (norm B e).2]) ++ List.replicate m (tOf s) ++
        coreDigits s C 1 ++ List.replicate m (tOf s) ++
        ((norm B.reverse (kOf s)).1 ++ [1]) := by
    simp only [wrapDigits, coreDigits, Nat.one_ne_zero, if_false, List.nil_append, List.append_assoc]
  rw [hw]
  simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    rawCenter, phase] using hp

theorem core_layer (a b m g : Nat) (B C : Word) (hB : Bounded B)
    (hC : Bounded C) (hb : b ≤ 18) (hn : b ≠ 9) (hg : g ≤ 1) :
    rawCenter a (wrap B b (m + 2) C) g =
      wrap (rawInterior a b B g) (phase b) (m + g) (rawCenter b C g) := by
  have he : m + 2 = (m + 1) + 1 := by omega
  have hnw := norm_wrap B C b (m + 1) (kOf a) hB hC hb hn (kOf_le_one a)
  rw [← he] at hnw
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · have hp := pair_padded
      ([tOf a] ++ (norm B (kOf a)).1 ++ [entrance b (norm B (kOf a)).2])
      ([tOf b] ++ (norm B.reverse (kOf b)).1 ++ [entrance a (norm B.reverse (kOf b)).2])
      (coreDigits b C 0) m (tOf b) (by simp [norm_length])
    have hw : coreDigits a (wrap B b (m + 2) C) 0 =
        ([tOf a] ++ (norm B (kOf a)).1 ++ [entrance b (norm B (kOf a)).2]) ++
          List.replicate m (tOf b) ++ coreDigits b C 0 ++ List.replicate m (tOf b) ++
          ([tOf b] ++ (norm B.reverse (kOf b)).1 ++ [entrance a (norm B.reverse (kOf b)).2]) := by
      simp only [coreDigits, hnw, if_pos rfl, ite_true, wrapDigits, List.replicate_succ', List.append_assoc]
    rw [rawCenter, hw]
    simpa only [rawInterior, if_pos rfl, Nat.add_zero, rawCenter, phase,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc] using hp
  · have hp := pair_padded
      ((norm B (kOf a)).1 ++ [entrance b (norm B (kOf a)).2])
      ((norm B.reverse (kOf b)).1 ++ [entrance a (norm B.reverse (kOf b)).2])
      (coreDigits b C 1) (m + 1) (tOf b) (by simp [norm_length])
    have hw : coreDigits a (wrap B b (m + 2) C) 1 =
        ((norm B (kOf a)).1 ++ [entrance b (norm B (kOf a)).2]) ++
          List.replicate (m + 1) (tOf b) ++ coreDigits b C 1 ++
          List.replicate (m + 1) (tOf b) ++
          ((norm B.reverse (kOf b)).1 ++ [entrance a (norm B.reverse (kOf b)).2]) := by
      simp only [coreDigits, hnw, Nat.one_ne_zero, if_false, List.nil_append,
        wrapDigits, List.append_assoc]
    rw [rawCenter, hw]
    simpa only [rawInterior, Nat.one_ne_zero, if_false, rawCenter, phase,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc] using hp

theorem rawCore_identity (g a : Nat) (ls : List Layer) (C : Word)
    (hl : ValidLayers ls) (hC : Bounded C) (hg : g ≤ 1) :
    rawCenter a (source ls C) g = rawCore g a ls C := by
  induction ls generalizing a with
  | nil => rfl
  | cons l ls ih =>
      have h := valid_tail l ls hl
      rw [source, core_layer a l.symbol l.extra g l.block (source ls C)
        h.1.1 (source_bounded ls C h.2 hC) h.1.2.1 h.1.2.2 hg,
        ih l.symbol h.2]
      rfl

end PaperMultiBand

#print axioms PaperMultiBand.core_layer
#print axioms PaperMultiBand.rawCore_identity
