import P196.Actual196NongrowthAdjacency.NineRuns
import P196.Actual196NongrowthAdjacency.Incoming1000Prefix

/-!
Exact actual boundary states for incoming1000 histories with a positive
nine run immediately inside each exterior column. The untouched middle
retains its original full-profile edges and endpoints. This is a necessary
condition; no first-hit minimality or occurrence in the196 orbit is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The accepted nine-edge description meets the actual zero boundary
only at the positive exterior label1 and product state5. -/
theorem zero_start_nine_boundary (x : Symbol) (p q : ProductState)
    (hx : 0 < x.val) (hleft : edgeB x 0 p = true)
    (h9 : edgeB 9 p q = true) : x.val = 1 ∧ p = 5 ∧ q = 5 := by
  have ht : ∀ x : Symbol, ∀ p q : ProductState,
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] →
      0 < x.val → edgeB x 0 p = true → x.val = 1 ∧ p = 5 ∧ q = 5 := by
    decide
  exact ht x p q ((nine_edge_description p q).mp h9) hx hleft

private theorem nine_from_five (q : ProductState)
    (h : edgeB 9 5 q = true) : q = 5 := by
  have ht : ∀ q : ProductState,
      (5,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] → q = 5 := by decide
  exact ht q ((nine_edge_description 5 q).mp h)

/-- Every original boundary in the run has the SAME state. -/
theorem positive_nine_boundary_states (x : Symbol) (v : Nat → ProductState)
    (k : Nat) (hk : 0 < k) (hx : 0 < x.val)
    (hleft : edgeB x 0 (v 0) = true)
    (h9 : ∀ j, j < k → edgeB 9 (v j) (v (j+1)) = true) :
    x.val = 1 ∧ ∀ j, j ≤ k → v j = 5 := by
  have he := nine_chain_contract v k hk h9
  have hb := zero_start_nine_boundary x (v 0) (v k) hx hleft he
  refine ⟨hb.1, ?_⟩
  intro j hj
  by_cases hz : j = 0
  · simpa only [hz] using hb.2.1
  · have hjedge := nine_chain_contract v j (by omega)
      (fun i hi => h9 i (by omega))
    rw [hb.2.1] at hjedge
    exact nine_from_five (v j) hjedge

/-- Reflection swaps the actual low and high carries in BOTH layers. -/
theorem profileState_five_reflect_ten (q : Nat → Nat) (N : Nat)
    (hq : ∀ j, j < N → q j ≤ 18) (hc : carry q N = 0)
    (i : Nat) (hi : i ≤ N)
    (h : profileState q N hq hc i hi = 5) :
    profileState q N hq hc (N-i) (by omega) = 10 := by
  have h0 := congrArg (fun p : ProductState => low (first p)) h
  have h1 := congrArg (fun p : ProductState => high (first p)) h
  have h2 := congrArg (fun p : ProductState => low (second p)) h
  have h3 := congrArg (fun p : ProductState => high (second p)) h
  simp only [profileState, first_pack, carryState, low_mkState] at h0
  simp only [profileState, first_pack, carryState, high_mkState] at h1
  simp only [profileState, second_pack, carryState, low_mkState] at h2
  simp only [profileState, second_pack, carryState, high_mkState] at h3
  change carry q i = 0 at h0
  change carry q (N-i) = 1 at h1
  change carry (nextColumns q N) i = 0 at h2
  change carry (nextColumns q N) (N-i) = 1 at h3
  apply Fin.ext
  change (2 * carry q (N-i) + carry q (N-(N-i))) +
    4 * (2 * carry (nextColumns q N) (N-i) +
      carry (nextColumns q N) (N-(N-i))) = 10
  rw [show N-(N-i) = i by omega, h0, h1, h2, h3]

/-- Proof arguments are quantified so this property depends only on the
original row, width and run length. Every state uses that row's actual carries. -/
def NineBoundary (q : Nat → Nat) (N k : Nat) : Prop :=
  q 0 = 1 ∧ 2 * (k+1) < N ∧
  ∀ (hq : ∀ j, j < N → q j ≤ 18) (hc : carry q N = 0)
    (j : Nat) (_ : 1 ≤ j) (_ : j ≤ k+1) (hj : j ≤ N),
    profileState q N hq hc j hj = 5 ∧
      profileState q N hq hc (N-j) (by omega) = 10

/-- Full actual profile, arbitrary parity. The two different fixed states
force a nonempty untouched middle. -/
theorem profile_nine_boundary (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q)
    (hc0 : carry q N = 0) (hc1 : carry (nextColumns q N) N = 0)
    (hsmall : ∀ j, j < N → nextColumns (nextColumns q N) N j ≤ 9)
    (k : Nat) (hk : 0 < k) (hkN : k+1 < N)
    (h9 : ∀ j, j < k → q (j+1) = 9) : NineBoundary q N k := by
  let v : Nat → ProductState := fun j =>
    if hj : j ≤ N then profileState q N ha.2.2.1 hc0 j hj else 0
  have hv : ∀ j (hj : j ≤ N),
      v j = profileState q N ha.2.2.1 hc0 j hj := by
    intro j hj
    simp only [v, dif_pos hj]
  let u : Nat → ProductState := fun j => v (j+1)
  let x : Symbol := ⟨q 0, by have := ha.2.2.1 0 ha.1; omega⟩
  have e0 := profile_edgeB q N ha.2.2.1 ha.2.2.2.1 hc0 hc1
    0 ha.1 (hsmall 0 ha.1)
  have hzero := Incoming1000Prefix.profileState_zero q N ha.2.2.1 hc0 hc1
  have hleft : edgeB x 0 (u 0) = true := by
    change edgeB x 0 (v 1) = true
    rw [hv 1 (by omega)]
    simpa only [hzero, Nat.zero_add] using e0
  have hrun : ∀ j, j < k → edgeB 9 (u j) (u (j+1)) = true := by
    intro j hj
    have he := profile_edgeB q N ha.2.2.1 ha.2.2.2.1 hc0 hc1
      (j+1) (by omega) (hsmall (j+1) (by omega))
    change edgeB 9 (v (j+1)) (v ((j+1)+1)) = true
    rw [hv (j+1) (by omega), hv ((j+1)+1) (by omega)]
    simpa only [h9 j hj] using he
  have hb := positive_nine_boundary_states x u k hk ha.2.1 hleft hrun
  have hleftState : ∀ j, 1 ≤ j → j ≤ k+1 → ∀ hj : j ≤ N,
      profileState q N ha.2.2.1 hc0 j hj = 5 := by
    intro j hlo hhi hj
    have he := hb.2 (j-1) (by omega)
    have hind : j-1+1 = j := by omega
    simpa only [u, hind, hv j hj] using he
  have hwidth : 2 * (k+1) < N := by
    by_cases hgood : 2 * (k+1) < N
    · exact hgood
    · have hl := hleftState (N-(k+1)) (by omega) (by omega) (by omega)
      have hr := profileState_five_reflect_ten q N ha.2.2.1 hc0
        (k+1) (by omega) (hleftState (k+1) (by omega) (by omega) (by omega))
      rw [hl] at hr
      exact False.elim ((by decide : (5 : ProductState) ≠ 10) hr)
  refine ⟨hb.1, hwidth, ?_⟩
  intro hq hc j hlo hhi hj
  have hl : profileState q N hq hc j hj = 5 := hleftState j hlo hhi hj
  exact ⟨hl, profileState_five_reflect_ten q N hq hc j hj hl⟩

/-- Every original middle edge, with fixed endpoints5 and10. -/
theorem fixed_boundary_core (q : Nat → Nat) (N k : Nat)
    (hq : ∀ j, j < N → q j ≤ 18)
    (hs : ∀ j, j < N → q j = q (N-1-j))
    (hc0 : carry q N = 0) (hc1 : carry (nextColumns q N) N = 0)
    (hsmall : ∀ j, j < N → nextColumns (nextColumns q N) N j ≤ 9)
    (hb : NineBoundary q N k) :
    profileState q N hq hc0 (k+1) (by have := hb.2.1; omega) = 5 ∧
    profileState q N hq hc0 (N-(k+1)) (by omega) = 10 ∧
    ∀ (i : Nat) (_hlo : k+1 ≤ i) (hhi : i < N-(k+1)),
      edgeB ⟨q i, by have h := hq i (by omega); omega⟩
        (profileState q N hq hc0 i (by omega))
        (profileState q N hq hc0 (i+1) (by omega)) = true := by
  have hends := hb.2.2 hq hc0 (k+1) (by omega) (by omega)
    (by have := hb.2.1; omega)
  refine ⟨hends.1, hends.2, ?_⟩
  intro i hlo hhi
  exact profile_edgeB q N hq hs hc0 hc1 i (by omega) (hsmall i (by omega))

/-- The finite middle edge allows15,16,17; actual center parity leaves16. -/
theorem profile_nine_single_center (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+3) q)
    (hc0 : carry q (2*k+3) = 0)
    (hc1 : carry (nextColumns q (2*k+3)) (2*k+3) = 0)
    (hsmall : ∀ j, j < 2*k+3 →
      nextColumns (nextColumns q (2*k+3)) (2*k+3) j ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → q (j+1) = 9) : q (k+1) = 16 := by
  have hb := profile_nine_boundary q (2*k+3) ha hc0 hc1 hsmall k hk (by omega) h9
  have hends := hb.2.2 ha.2.2.1 hc0 (k+1) (by omega) (by omega) (by omega)
  have hr : profileState q (2*k+3) ha.2.2.1 hc0 ((k+1)+1) (by omega) = 10 := by
    simpa only [show (2*k+3)-(k+1) = (k+1)+1 by omega] using hends.2
  have he := profile_edgeB q (2*k+3) ha.2.2.1 ha.2.2.2.1 hc0 hc1
    (k+1) (by omega) (hsmall (k+1) (by omega))
  have hx : edgeB ⟨q (k+1), by have := ha.2.2.1 (k+1) (by omega); omega⟩
      5 10 = true := by
    simpa only [hends.1, hr] using he
  have ht : ∀ x : Symbol, edgeB x 5 10 = true →
      x.val = 15 ∨ x.val = 16 ∨ x.val = 17 := by decide
  have hc : q (k+1) % 2 = 0 := ha.2.2.2.2 (k+1) (by omega) (by omega)
  have hchoices : q (k+1) = 15 ∨ q (k+1) = 16 ∨ q (k+1) = 17 := ht _ hx
  rcases hchoices with h | h | h
  · rw [h] at hc
    exact False.elim ((by decide : (15 : Nat) % 2 ≠ 0) hc)
  · exact h
  · rw [h] at hc
    exact False.elim ((by decide : (17 : Nat) % 2 ≠ 0) hc)

/-- The SAME overflowing predecessor supplies the complete post row. -/
theorem incoming1000_nine_boundary (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns q L (j+1) = 9) :
    q 0 = 10 ∧ NineBoundary (nextColumns q L) (L+1) k := by
  have hw : nextWidth q L = L+1 := by simp [nextWidth, hg]
  have hap := NormalizationBridge.admissible_next q L ha
  rw [hw] at hap
  have hb := profile_nine_boundary (nextColumns q L) (L+1)
    hap h0 h1 hsmall k hk hkL h9
  have hp := Incoming1000Prefix.whole_word_prefix q L ha (by omega) hg h0 h1 hsmall
  have houter : nextColumns q L 0 = q 0 % 10 + 1 := by
    simp [nextColumns, hg, columnSum, reflected, extended, ha.1,
      DecimalDigits.output, carry]
  rcases hp with ⟨h10, _⟩ | ⟨h11, _⟩
  · exact ⟨h10, hb⟩
  · have ho := hb.1
    rw [h11] at houter
    change nextColumns q L 0 = 2 at houter
    omega

theorem incoming1000_nine_single_center (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+2) q) (hg : carry q (2*k+2) = 1)
    (h0 : carry (nextColumns q (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+2)) (2*k+3)) (2*k+3) = 0)
    (hsmall : ∀ i, i < 2*k+3 → nextColumns
      (nextColumns (nextColumns q (2*k+2)) (2*k+3)) (2*k+3) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+2) (j+1) = 9) :
    q 0 = 10 ∧ nextColumns q (2*k+2) (k+1) = 16 := by
  have hb := incoming1000_nine_boundary q (2*k+2) ha hg h0 h1 hsmall
    k hk (by omega) h9
  have hap : Admissible (2*k+3) (nextColumns q (2*k+2)) := by
    have h := NormalizationBridge.admissible_next q (2*k+2) ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false, Nat.add_assoc] using h
  exact ⟨hb.1, profile_nine_single_center (nextColumns q (2*k+2)) k
    hap h0 h1 hsmall hk h9⟩

private theorem canonical_post_small (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    ∀ i, i < L+1 → nextColumns
      (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) i ≤ 9 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L+1) :=
    canonical_next_overflow n d L hcan hg
  have hq1 : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hs := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L+1) hc
    (by simpa only [hq1] using h0)
    (by simpa only [hq1] using h1)
    (by simpa only [hq1] using h2) hpal
  simpa only [hq1] using hs

theorem canonical1000_nine_boundary (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns (columnSum d L) L (j+1) = 9) :
    columnSum d L 0 = 10 ∧ NineBoundary (nextColumns (columnSum d L) L) (L+1) k := by
  exact incoming1000_nine_boundary (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hg h0 h1
    (canonical_post_small n d L hcan hg h0 h1 h2 hpal) k hk hkL h9

theorem actual1961000_nine_boundary (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (k : Nat) (hk : 0 < k) (hkL : k+1 < L+1)
    (h9 : ∀ j, j < k → nextColumns (columnSum d L) L (j+1) = 9) :
    columnSum d L 0 = 10 ∧ NineBoundary (nextColumns (columnSum d L) L) (L+1) k := by
  apply canonical1000_nine_boundary (orbit 196 t) d L hcan hg h0 h1 h2
    ?_ k hk hkL h9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

theorem canonical1000_nine_single_center (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    columnSum d (2*k+2) 0 = 10 ∧
      nextColumns (columnSum d (2*k+2)) (2*k+2) (k+1) = 16 := by
  exact incoming1000_nine_single_center (columnSum d (2*k+2)) k
    (NormalizationBridge.canonical_admissible n d (2*k+2) hcan) hg h0 h1
    (canonical_post_small n d (2*k+2) hcan hg h0 h1 h2 hpal) hk h9

theorem actual1961000_nine_single_center (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+2))
    (hg : carry (columnSum d (2*k+2)) (2*k+2) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+2)) (2*k+2)) (2*k+3) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+2)) (2*k+2))
      (2*k+3)) (2*k+3) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+2))
      (2*k+2)) (2*k+3)) (2*k+3)) (2*k+3) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+2)) (2*k+2) (j+1) = 9) :
    columnSum d (2*k+2) 0 = 10 ∧
      nextColumns (columnSum d (2*k+2)) (2*k+2) (k+1) = 16 := by
  apply canonical1000_nine_single_center (orbit 196 t) d k hcan hg h0 h1 h2
    ?_ hk h9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms zero_start_nine_boundary
#print axioms positive_nine_boundary_states
#print axioms profileState_five_reflect_ten
#print axioms profile_nine_boundary
#print axioms fixed_boundary_core
#print axioms profile_nine_single_center
#print axioms incoming1000_nine_boundary
#print axioms incoming1000_nine_single_center
#print axioms canonical1000_nine_boundary
#print axioms actual1961000_nine_boundary
#print axioms canonical1000_nine_single_center
#print axioms actual1961000_nine_single_center
end P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary
