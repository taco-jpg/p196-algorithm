import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Checks

/-! Exhaustion of the twenty already checked prefix states when N ≤ 20.
The existing common-suffix certificate supplies injectivity. No new
acceptance, rejection, or transition assumption is introduced here. -/
namespace Agent104.DFASafety.TwentyOneStateLowerBound
open Agent107.FoldedTransducer Agent107.FoldedDFA
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def anchor {N : Nat} (M : DFA N) (i : Fin 20) : Fin N :=
  M.run M.start (TwentyStateLowerBound.certificate.«prefix» i)

theorem anchors_injective {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∀ i j, anchor M i = anchor M j → i = j := by
  intro i j he
  by_cases hij : i = j
  · exact hij
  · obtain ⟨r, hr⟩ := TwentyStateLowerBound.certificate_checked.2.2.2.2 i j hij
    have hne := checked_row_distinguishes TwentyStateLowerBound.certificate
      TwentyStateLowerBound.certificate_checked M hc hs hseed r
    rcases hr with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · rw [hp, hn] at hne
      exact False.elim (hne he)
    · rw [hp, hn] at hne
      exact False.elim (hne he.symm)

private theorem finite_injection_covers {K N : Nat} (f : Fin K → Fin N)
    (hi : ∀ i j, f i = f j → i = j) (hN : N ≤ K) (s : Fin N) :
    ∃ i, f i = s := by
  classical
  by_cases hex : ∃ i, f i = s
  · exact hex
  · exfalso
    have hmiss : ∀ i, f i ≠ s := by
      intro i he
      exact hex ⟨i, he⟩
    let g : Fin (K + 1) → Fin N := fun i =>
      if h : i.val < K then f ⟨i.val, h⟩ else s
    have hg : ∀ i j, g i = g j → i = j := by
      intro i j he
      by_cases hia : i.val < K
      · by_cases hja : j.val < K
        · have hf : f ⟨i.val, hia⟩ = f ⟨j.val, hja⟩ := by
            simpa only [g, dif_pos hia, dif_pos hja] using he
          exact Fin.ext (congrArg (fun z : Fin K => z.val) (hi _ _ hf))
        · have hf : f ⟨i.val, hia⟩ = s := by
            simpa only [g, dif_pos hia, dif_neg hja] using he
          exact False.elim (hmiss _ hf)
      · by_cases hja : j.val < K
        · have hf : s = f ⟨j.val, hja⟩ := by
            simpa only [g, dif_neg hia, dif_pos hja] using he
          exact False.elim (hmiss _ hf.symm)
        · apply Fin.ext
          have hib := i.isLt
          have hjb := j.isLt
          omega
    have hbound := fin_injective_le (K + 1) N g hg
    omega

theorem anchors_cover {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 20) (s : Fin N) :
    ∃ i, anchor M i = s :=
  finite_injection_covers (anchor M) (anchors_injective M hc hs hseed) hN s

theorem forced_anchor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 20)
    (p : List Nat) (a : Fin 20)
    (hneq : ∀ i, i ≠ a → M.run M.start p ≠ anchor M i) :
    M.run M.start p = anchor M a := by
  obtain ⟨i, hi⟩ := anchors_cover M hc hs hseed hN (M.run M.start p)
  by_cases hia : i = a
  · simpa only [hia] using hi.symm
  · exact False.elim (hneq i hia hi.symm)

#print axioms anchors_injective
#print axioms anchors_cover
#print axioms forced_anchor
end Agent104.DFASafety.TwentyOneStateLowerBound
