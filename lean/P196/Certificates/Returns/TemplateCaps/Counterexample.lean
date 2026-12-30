import P196.Certificates.Returns.TemplateCaps.Caps
import P196.Certificates.Returns.TemplateCaps.Ordinary

/-! Every fixed cap K>=2 identifies two genuine ordinary inputs whose
actual one-step capped maximal-run descriptions differ. Both explicit
integers have a palindromic second ordinary iterate. -/

namespace PaperTemplateCaps

open Agent109 PaperThreeRun

theorem capped_inputs (K : Nat) (hK : 2 ≤ K) :
    capDescription K (tenWord K) = [(10,K)] ∧
    capDescription K (tenWord (K+1)) = [(10,K)] := by
  have hm : min (K+1) K = K := Nat.min_eq_right (by omega)
  constructor
  · simpa only [tenWord, Nat.min_self] using
      capDescription_replicate K 10 K (by omega)
  · simpa only [tenWord, hm] using
      capDescription_replicate K 10 (K+1) (by omega)

theorem capped_successors (K : Nat) (hK : 2 ≤ K) :
    capDescription K (successorWord K) = [(1,1),(2,K-1),(1,1)] ∧
    capDescription K (successorWord (K+1)) = [(1,1),(2,K),(1,1)] := by
  have h1 : min 1 K = 1 := Nat.min_eq_left (by omega)
  have hm : min (K-1) K = K-1 := Nat.min_eq_left (by omega)
  have hk : K+1-1=K := by omega
  constructor
  · simpa only [successorWord, h1, hm] using
      capDescription_three K 1 2 1 (K-1) (by decide) (by omega) (by decide)
  · simpa only [successorWord, h1, hk, Nat.min_self] using
      capDescription_three K 1 2 1 (K+1-1) (by decide) (by omega) (by decide)

theorem capped_successors_ne (K : Nat) (hK : 2 ≤ K) :
    capDescription K (successorWord K) ≠ capDescription K (successorWord (K+1)) := by
  intro he
  rw [(capped_successors K hK).1, (capped_successors K hK).2] at he
  have hh := congrArg (fun rs : List Run => (rs.getD 1 (0,0)).2) he
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hh
  omega

theorem capped_words_equal (K : Nat) (hK : 2 ≤ K) :
    capWord K (tenWord K) = capWord K (tenWord (K+1)) := by
  unfold capWord
  rw [(capped_inputs K hK).1, (capped_inputs K hK).2]

theorem capped_successor_words_ne (K : Nat) (hK : 2 ≤ K) :
    capWord K (successorWord K) ≠ capWord K (successorWord (K+1)) := by
  intro he
  have hh := congrArg maximalRuns he
  rw [maximalRuns_capWord K _ (by omega), maximalRuns_capWord K _ (by omega)] at hh
  exact capped_successors_ne K hK hh

/-- Literal cap counterexample before any abstraction of an ordinary orbit. -/
theorem word_cap_counterexample (K : Nat) (hK : 2 ≤ K) :
    Bounded (tenWord K) ∧ Bounded (tenWord (K+1)) ∧
    (tenWord K).reverse = tenWord K ∧ (tenWord (K+1)).reverse = tenWord (K+1) ∧
    capDescription K (tenWord K) = capDescription K (tenWord (K+1)) ∧
    capDescription K (stepWord (tenWord K)) ≠
      capDescription K (stepWord (tenWord (K+1))) := by
  refine ⟨(tenWord_valid K).1, (tenWord_valid (K+1)).1,
    (tenWord_valid K).2, (tenWord_valid (K+1)).2,
    (capped_inputs K hK).1.trans (capped_inputs K hK).2.symm, ?_⟩
  rw [fold_tenWord K (by omega), fold_tenWord (K+1) (by omega)]
  exact capped_successors_ne K hK

/-- Full source witnesses: exact canonical decimal words and actual
ordinary steps, with no realizability or rewrite premise. -/
theorem ordinary_cap_counterexample (K : Nat) (hK : 2 ≤ K) :
    ∃ x y : Nat, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      digits x = List.replicate K 5 ∧ digits y = List.replicate (K+1) 5 ∧
      pairWord x = tenWord K ∧ pairWord y = tenWord (K+1) ∧
      pairWord (Lychrel196.step x) = successorWord K ∧
      pairWord (Lychrel196.step y) = successorWord (K+1) ∧
      capDescription K (pairWord x) = capDescription K (pairWord y) ∧
      capDescription K (pairWord (Lychrel196.step x)) ≠
        capDescription K (pairWord (Lychrel196.step y)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit x 2) ∧
      Lychrel196.Palindrome (Lychrel196.orbit y 2) := by
  refine ⟨seed K, seed (K+1), seed_positive K (by omega),
    seed_positive (K+1) (by omega), ?_, seed_digits K, seed_digits (K+1),
    seed_profile K, seed_profile (K+1), seed_successor_profile K (by omega),
    seed_successor_profile (K+1) (by omega), ?_, ?_,
    seed_orbit_two_palindrome K (by omega), seed_orbit_two_palindrome (K+1) (by omega)⟩
  · intro he
    have hh := seed_injective K (K+1) he
    omega
  · rw [seed_profile, seed_profile]
    exact (capped_inputs K hK).1.trans (capped_inputs K hK).2.symm
  · rw [seed_successor_profile K (by omega), seed_successor_profile (K+1) (by omega)]
    exact capped_successors_ne K hK

/-- No deterministic successor on capped run descriptions agrees with
the ordinary step on all positive integer realizations. -/
theorem no_exact_cap_quotient (K : Nat) (hK : 2 ≤ K) :
    ¬∃ F : List Run → List Run, ∀ x : Nat, 0 < x →
      capDescription K (pairWord (Lychrel196.step x)) = F (capDescription K (pairWord x)) := by
  rintro ⟨F,hF⟩
  obtain ⟨x,y,hx,hy,_,_,_,_,_,_,_,he,hn,_⟩ := ordinary_cap_counterexample K hK
  apply hn
  rw [hF x hx, hF y hy, he]

theorem no_exact_capped_word_quotient (K : Nat) (hK : 2 ≤ K) :
    ¬∃ F : Word → Word, ∀ x : Nat, 0 < x →
      capWord K (pairWord (Lychrel196.step x)) = F (capWord K (pairWord x)) := by
  rintro ⟨F,hF⟩
  have h0 := hF (seed K) (seed_positive K (by omega))
  have h1 := hF (seed (K+1)) (seed_positive (K+1) (by omega))
  rw [seed_profile K, seed_successor_profile K (by omega)] at h0
  rw [seed_profile (K+1), seed_successor_profile (K+1) (by omega)] at h1
  apply capped_successor_words_ne K hK
  rw [h0, h1, capped_words_equal K hK]

end PaperTemplateCaps
