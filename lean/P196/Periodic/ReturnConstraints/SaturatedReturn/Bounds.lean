import P196.Periodic.ReturnConstraints.SaturatedReturn.Local

namespace PaperSaturatedReturn

open DecimalDigits Lychrel196 DecimalQuantitativeMass

def low (n K : Nat) : Nat := n % 10^K

theorem saturated_zero_step (n K : Nat) (hK : 0 < K)
    (hs : Saturated n K 0) (ht : Saturated (step n) K 0) :
    low n K + 1 ≤ low (step n) K := by
  obtain ⟨d,L,hd,hs⟩ := hs
  obtain ⟨e,J,he,ht⟩ := ht
  have h := zero_increment n d e L J K hd he hs ht hK
  rw [canonical_prefix n d L K hd (by have := hs.1; omega),
    canonical_prefix (step n) e J K he (by have := ht.1; omega)] at h
  exact h

theorem saturated_nine_step (n K : Nat) (hK : 0 < K)
    (hs : Saturated n K 9) (ht : Saturated (step n) K 9) :
    low (step n) K + 1 ≤ low n K := by
  obtain ⟨d,L,hd,hs⟩ := hs
  obtain ⟨e,J,he,ht⟩ := ht
  have h := nine_decrement n d e L J K hd he hs ht hK
  rw [canonical_prefix n d L K hd (by have := hs.1; omega),
    canonical_prefix (step n) e J K he (by have := ht.1; omega)] at h
  exact h

theorem saturated_no_switch (n K c c' : Nat)
    (hs : Saturated n K c) (ht : Saturated (step n) K c')
    (hc : Extreme c) (hL : 2*K+2 ≤ decimalLength n) : c' = c := by
  obtain ⟨d,L,hd,hs⟩ := hs
  obtain ⟨e,J,he,ht⟩ := ht
  rw [decimalLength_of_canonical n d L hd] at hL
  exact center_no_switch n d e L J K c c' hd he hs ht hc hL

theorem zero_prefix_ledger (n K N : Nat) (hK : 0 < K)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 0) :
    N + low n K ≤ low (orbit n N) K := by
  induction N with
  | zero => simp [orbit]
  | succ N ih =>
    have h0 := ih (fun t ht => hs t (by omega))
    have h1 := saturated_zero_step (orbit n N) K hK (hs N (by omega)) (hs (N+1) (by omega))
    change low (orbit n N) K + 1 ≤ low (orbit n (N+1)) K at h1
    omega

theorem nine_prefix_ledger (n K N : Nat) (hK : 0 < K)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 9) :
    N + low (orbit n N) K ≤ low n K := by
  induction N with
  | zero => simp [orbit]
  | succ N ih =>
    have h0 := ih (fun t ht => hs t (by omega))
    have h1 := saturated_nine_step (orbit n N) K hK (hs N (by omega)) (hs (N+1) (by omega))
    change low (orbit n (N+1)) K + 1 ≤ low (orbit n N) K at h1
    omega

/-- Exact source bound for N consecutive transitions in the zero class. -/
theorem zero_prefix_bound (n K N : Nat) (hK : 0 < K)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 0) :
    N ≤ 10^K - 1 - low n K := by
  have h := zero_prefix_ledger n K N hK hs
  have hb : low (orbit n N) K < 10^K := Nat.mod_lt _ (Nat.pow_pos (by decide))
  omega

/-- Exact source bound for N consecutive transitions in the nine class. -/
theorem nine_prefix_bound (n K N : Nat) (hK : 0 < K)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 9) :
    N ≤ low n K := by
  have h := nine_prefix_ledger n K N hK hs
  omega

theorem prefix_color (n K N c : Nat) (hc : Extreme c) (h0 : Saturated n K c)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 0 ∨ Saturated (orbit n t) K 9)
    (hw : ∀ t, t ≤ N → 2*K+2 ≤ decimalLength (orbit n t)) :
    ∀ t, t ≤ N → Saturated (orbit n t) K c := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    have hi := ih (by omega)
    rcases hs (t+1) ht with hz | hn
    · have he := saturated_no_switch (orbit n t) K c 0 hi hz hc (hw t (by omega))
      rwa [he] at hz
    · have he := saturated_no_switch (orbit n t) K c 9 hi hn hc (hw t (by omega))
      rwa [he] at hn

/-- Union-class bound, retaining the source's two-center-position condition. -/
theorem union_prefix_bound (n K N : Nat) (hK : 0 < K)
    (hs : ∀ t, t ≤ N → Saturated (orbit n t) K 0 ∨ Saturated (orbit n t) K 9)
    (hw : ∀ t, t ≤ N → 2*K+2 ≤ decimalLength (orbit n t)) :
    N ≤ 10^K-1 := by
  rcases hs 0 (by omega) with hz | hn
  · have hc := prefix_color n K N 0 (Or.inl rfl) hz hs hw
    have hb := zero_prefix_bound n K N hK hc
    omega
  · have hc := prefix_color n K N 9 (Or.inr rfl) hn hs hw
    have hb := nine_prefix_bound n K N hK hc
    have hl : low n K < 10^K := Nat.mod_lt _ (Nat.pow_pos (by decide))
    omega

theorem no_persistent_union (n K : Nat) (hK : 0 < K)
    (hs : ∀ t, Saturated (orbit n t) K 0 ∨ Saturated (orbit n t) K 9)
    (hw : ∀ t, 2*K+2 ≤ decimalLength (orbit n t)) : False := by
  have h := union_prefix_bound n K (10^K) hK (fun t _ => hs t) (fun t _ => hw t)
  have hp : 0 < 10^K := Nat.pow_pos (by decide)
  omega

end PaperSaturatedReturn
