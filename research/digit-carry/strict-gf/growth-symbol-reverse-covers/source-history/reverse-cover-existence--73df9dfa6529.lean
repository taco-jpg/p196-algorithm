import P196.Foundations.LychrelDigitSums
namespace Fusion196.ReverseCoverExistence
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization LychrelCertificates CarryHistory
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem finite_max_bound (B : Nat) (f : Nat → Nat) :
    ∃ C, ∀ n, n ≤ B → f n ≤ C := by
  induction B with
  | zero =>
    refine ⟨f 0,?_⟩
    intro n hn
    have he : n=0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ B ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨max C (f (B+1)), ?_⟩
    intro n hn
    by_cases he : n = B+1
    · subst n
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hC n (by omega)) (Nat.le_max_left _ _)

theorem finite_bad_bound (B : Nat) (h : ∀ n, ¬ IsLychrel n) :
    ∃ H, ∀ n, n ≤ B → ∃ t, t ≤ H ∧ Palindrome (orbit n t) := by
  classical
  have hit (n : Nat) : ∃ t, Palindrome (orbit n t) := by
    apply Classical.byContradiction
    intro hh
    apply h n
    intro t ht
    exact hh ⟨t,ht⟩
  let f (n : Nat) := Classical.choose (hit n)
  obtain ⟨H,hH⟩ := finite_max_bound B f
  exact ⟨H, fun n hn => ⟨f n,hH n hn,Classical.choose_spec (hit n)⟩⟩

/-- Does not assume a language is forward-closed. Every arbitrarily large
safe target is attained from one of a fixed *finite* set of seed integers. -/
theorem finite_seed_survivor (B : Nat)
    (h : ∀ A : Nat, ∃ n t, n ≤ B ∧ A < orbit n t ∧
      ∀ i, i ≤ t → ¬ Palindrome (orbit n i)) :
    ∃ n, n ≤ B ∧ IsLychrel n := by
  classical
  apply Classical.byContradiction
  intro hn
  have hit (n : Nat) (hnB : n ≤ B) : ∃ t, Palindrome (orbit n t) := by
    apply Classical.byContradiction
    intro hh
    apply hn
    exact ⟨n,hnB,fun i hi => hh ⟨i,hi⟩⟩
  let fc (n : Nat) := if hnB : n ≤ B then Classical.choose (hit n hnB) else 0
  obtain ⟨H,hH⟩ := finite_max_bound B fc
  have hhit (n : Nat) (hnB : n ≤ B) : fc n ≤ H ∧ Palindrome (orbit n (fc n)) := by
    refine ⟨hH n hnB,?_⟩
    simp only [fc, dif_pos hnB]
    exact Classical.choose_spec (hit n hnB)
  have hb (n : Nat) : ∃ C, ∀ t, t ≤ H → orbit n t ≤ C :=
    finite_max_bound H (orbit n)
  obtain ⟨A,hA⟩ := finite_max_bound B (fun n => Classical.choose (hb n))
  obtain ⟨n,t,hnB,ht,hsafe⟩ := h A
  have hh := hhit n hnB
  have htH : t ≤ H := by
    apply Classical.byContradiction
    intro hno
    exact hsafe (fc n) (by omega) hh.2
  have hib := Classical.choose_spec (hb n) t htH
  exact (Nat.not_lt_of_ge (Nat.le_trans hib (hA n hnB))) ht

theorem value_upper (q : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i ≤ 18) : value q L + 2 ≤ 2 * 10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Nat.mul_le_mul_right (10^L) (h L (by omega))
    simp only [value,Nat.pow_succ]
    omega

theorem pow_ten_ge (L : Nat) : L+1 ≤ 10^L := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [Nat.pow_succ]
    omega

theorem value_lower (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    L ≤ value q L := by
  cases L with
  | zero => omega
  | succ L =>
    have hq : 0 < q L := by
      have hs := ha.2.2.2.1 0 ha.1
      simpa using (show 0 < q 0 from ha.2.1) |> (fun h => hs ▸ h)
    have hm := Nat.mul_le_mul_right (10^L) (show 1 ≤ q L by omega)
    have hp := pow_ten_ge L
    simp only [value,Nat.one_mul] at hm ⊢
    omega

theorem physical_iter_value (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) :
    orbit (value q L) t =
      value (iterPairs q L t).2 (iterPairs q L t).1 := by
  obtain ⟨n,d,_,hcan,hrep⟩ := valid_word_realizable q L ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨e,he,hr⟩ := iterPairs_representation n d q L t hcan hrep
  rw [← step_eq_word_value n d q L hcan hrep, orbit_from_step]
  change step (orbit n t) = _
  exact step_eq_word_value _ e _ _ he hr

theorem value_safe (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (h : ¬ BadWord L q) : ¬ Palindrome (value q L) := by
  obtain ⟨n,d,_,hcan,hrep⟩ := valid_word_realizable q L ha.1 ha.2.1
    ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  rw [← step_eq_word_value n d q L hcan hrep]
  exact representedBy_next_not_palindrome
    (fun L' r => L'=L ∧ r=q)
    (by intro L' r hr; obtain ⟨rfl,rfl⟩:=hr; exact h)
    n ⟨L,q,d,hcan,hrep,rfl,rfl⟩

/-- Exact backward-cover condition. The final target need only coincide on
its real width; irrelevant infinite tails do not matter. -/
def ReverseCover (P : Nat → (Nat → Nat) → Prop) (B : Nat) : Prop :=
  ∀ L q, P L q → B < L →
    ∃ l p k, l < L ∧ P l p ∧ 0 < k ∧
      (iterPairs p l k).1 = L ∧
      (∀ i, i < L → (iterPairs p l k).2 i = q i) ∧
      ∀ t, t ≤ k → ¬ BadWord (iterPairs p l t).1 (iterPairs p l t).2

theorem reverse_cover_root (P : Nat → (Nat → Nat) → Prop) (B : Nat)
    (hv : ∀ L q, P L q → Admissible L q)
    (hs : ∀ L q, P L q → ¬ BadWord L q)
    (hb : ReverseCover P B) :
    ∀ L q, P L q →
      ∃ n t, n ≤ 2*10^B ∧ orbit n t = value q L ∧
        ∀ i, i ≤ t → ¬ Palindrome (orbit n i) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro q hP
    have hvalid := hv L q hP
    by_cases hL : L ≤ B
    · have htop := value_upper q L hvalid.2.2.1
      have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hL
      refine ⟨value q L,0,by omega,rfl,?_⟩
      intro i hi
      have : i=0 := by omega
      subst i
      exact value_safe q L hvalid (hs L q hP)
    · obtain ⟨l,p,k,hl,hp,hk,hw,heq,htraj⟩ := hb L q hP (by omega)
      obtain ⟨n,t,hn,he,hsafe⟩ := ih l hl p hp
      have hva := hv l p hp
      refine ⟨n,t+k,hn,?_,?_⟩
      · rw [orbit_add,he,physical_iter_value p l k hva]
        rw [hw]
        exact value_congr _ _ _ heq
      · intro i hi
        by_cases hit : i ≤ t
        · exact hsafe i hit
        · have hd : i = t+(i-t) := by omega
          rw [hd,orbit_add,he,physical_iter_value p l (i-t) hva]
          exact value_safe _ _ (iterPairs_admissible p l (i-t) hva)
            (htraj (i-t) (by omega))

/-- A genuine unbounded reverse cover entails a finite actual decimal
Lychrel seed, not merely arbitrary finite-time survivors at increasing widths. -/
theorem reverse_cover_existence (P : Nat → (Nat → Nat) → Prop) (B : Nat)
    (hv : ∀ L q, P L q → Admissible L q)
    (hs : ∀ L q, P L q → ¬ BadWord L q)
    (hb : ReverseCover P B)
    (hu : ∀ D, ∃ L q, D ≤ L ∧ P L q) :
    ∃ n, n ≤ 2*10^B ∧ IsLychrel n := by
  apply finite_seed_survivor
  intro A
  obtain ⟨L,q,hL,hq⟩ := hu (A+1)
  obtain ⟨n,t,hn,he,ht⟩ := reverse_cover_root P B hv hs hb L q hq
  have hlow := value_lower q L (hv L q hq)
  exact ⟨n,t,hn,by omega,ht⟩

#print axioms finite_seed_survivor
#print axioms reverse_cover_existence
end Fusion196.ReverseCoverExistence
