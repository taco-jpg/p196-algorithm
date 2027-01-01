import Std

/-! Finite literal run labels and simultaneous finite/infinite length profiles.
This is a cofinal selection theorem, not a dynamical recurrence theorem. -/
namespace N152CarrySeparation.CarrySwitchCofinalProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def Live (R : Nat → Nat → Prop) : Prop :=
  ∀ K, ∃ n, K ≤ n ∧ R K n

def Downward (R : Nat → Nat → Prop) : Prop :=
  ∀ A B n, A ≤ B → R B n → R A n

def coordinateMatch (o : Option Nat) (K x : Nat) : Prop :=
  match o with
  | some a => x = a
  | none => K ≤ x

theorem coordinateMatch_downward (o : Option Nat) (A B x : Nat)
    (hAB : A ≤ B) (h : coordinateMatch o B x) :
    coordinateMatch o A x := by
  cases o with
  | none => exact Nat.le_trans hAB h
  | some a => exact h

private theorem live_or (P Q : Nat → Nat → Prop)
    (hP : Downward P) (hQ : Downward Q)
    (h : Live (fun K n => P K n ∨ Q K n)) :
    Live P ∨ Live Q := by
  classical
  by_cases hp : Live P
  · exact Or.inl hp
  · right
    change ¬ (∀ K, ∃ n, K ≤ n ∧ P K n) at hp
    obtain ⟨A,hA⟩ := Classical.not_forall.mp hp
    intro K
    obtain ⟨n,hn,hPQ⟩ := h (max K A)
    have hKn : K ≤ n := Nat.le_trans (Nat.le_max_left K A) hn
    have hAn : A ≤ n := Nat.le_trans (Nat.le_max_right K A) hn
    rcases hPQ with hp | hq
    · exact False.elim (hA ⟨n,hAn,hP A (max K A) n
        (Nat.le_max_right K A) hp⟩)
    · exact ⟨n,hKn,hQ K (max K A) n (Nat.le_max_left K A) hq⟩

/-- A finite union with cofinal simultaneous reserves has one cofinal member. -/
theorem live_finite_choice {α : Type} (as : List α)
    (R : α → Nat → Nat → Prop)
    (hDown : ∀ a, Downward (R a))
    (hLive : Live (fun K n => ∃ a ∈ as, R a K n)) :
    ∃ a ∈ as, Live (R a) := by
  induction as with
  | nil =>
      obtain ⟨n,hn,a,ha,hR⟩ := hLive 0
      exact False.elim (List.not_mem_nil ha)
  | cons a as ih =>
      have hSplit : Live (fun K n => R a K n ∨ ∃ b ∈ as, R b K n) := by
        intro K
        obtain ⟨n,hn,b,hb,hR⟩ := hLive K
        rcases List.mem_cons.mp hb with hba | hb
        · subst b
          exact ⟨n,hn,Or.inl hR⟩
        · exact ⟨n,hn,Or.inr ⟨b,hb,hR⟩⟩
      have hTail : Downward (fun K n => ∃ b ∈ as, R b K n) := by
        intro A B n hAB h
        obtain ⟨b,hb,hR⟩ := h
        exact ⟨b,hb,hDown b A B n hAB hR⟩
      rcases live_or (R a) (fun K n => ∃ b ∈ as, R b K n)
        (hDown a) hTail hSplit with ha | hs
      · exact ⟨a,List.mem_cons_self,ha⟩
      · obtain ⟨b,hb,hR⟩ := ih hs
        exact ⟨b,List.mem_cons_of_mem a hb,hR⟩

/-- Either one exact new length survives every reserve, or the new length
can be made arbitrarily large jointly with all previous reserves. -/
theorem live_coordinate (R : Nat → Nat → Prop) (f : Nat → Nat)
    (hDown : Downward R) (hLive : Live R) :
    ∃ o : Option Nat,
      Live (fun K n => R K n ∧ coordinateMatch o K (f n)) := by
  classical
  by_cases hFixed : ∃ a, Live (fun K n => R K n ∧ f n = a)
  · obtain ⟨a,ha⟩ := hFixed
    exact ⟨some a,ha⟩
  · refine ⟨none,?_⟩
    intro K
    apply Classical.byContradiction
    intro hNo
    have hSmall : Live (fun H n =>
        ∃ a ∈ List.range K, R H n ∧ f n = a) := by
      intro H
      obtain ⟨n,hn,hR⟩ := hLive (max H K)
      have hHn : H ≤ n := Nat.le_trans (Nat.le_max_left H K) hn
      have hKn : K ≤ n := Nat.le_trans (Nat.le_max_right H K) hn
      have hRH : R H n := hDown H (max H K) n (Nat.le_max_left H K) hR
      have hRK : R K n := hDown K (max H K) n (Nat.le_max_right H K) hR
      have hSmallN : f n < K := by
        by_cases hLarge : K ≤ f n
        · exact False.elim (hNo ⟨n,hKn,hRK,hLarge⟩)
        · omega
      exact ⟨n,hHn,f n,List.mem_range.mpr hSmallN,hRH,rfl⟩
    obtain ⟨a,ha,hA⟩ := live_finite_choice (List.range K)
      (fun a H n => R H n ∧ f n = a)
      (fun a A B n hAB h => ⟨hDown A B n hAB h.1,h.2⟩) hSmall
    exact hFixed ⟨a,hA⟩

/-- One finite/infinite profile works for all coordinates simultaneously.
The reserve and actual time are unbounded together. -/
theorem live_vector_profile (d : Nat) (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (hDown : Downward R) (hLive : Live R) :
    ∃ profile : Fin d → Option Nat,
      Live (fun K n => R K n ∧ ∀ i, coordinateMatch (profile i) K (x n i)) := by
  induction d generalizing R with
  | zero =>
      refine ⟨fun i => Fin.elim0 i,?_⟩
      intro K
      obtain ⟨n,hn,hR⟩ := hLive K
      exact ⟨n,hn,hR,fun i => Fin.elim0 i⟩
  | succ d ih =>
      obtain ⟨o,ho⟩ := live_coordinate R (fun n => x n 0) hDown hLive
      let S : Nat → Nat → Prop :=
        fun K n => R K n ∧ coordinateMatch o K (x n 0)
      have hS : Downward S := by
        intro A B n hAB h
        exact ⟨hDown A B n hAB h.1,
          coordinateMatch_downward o A B (x n 0) hAB h.2⟩
      obtain ⟨p,hp⟩ := ih S (fun n i => x n i.succ) hS ho
      refine ⟨Fin.cases o p,?_⟩
      intro K
      obtain ⟨n,hn,hS,hTail⟩ := hp K
      refine ⟨n,hn,hS.1,?_⟩
      intro i
      exact Fin.cases hS.2 hTail i

def labelPatterns (A : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r+1 => [] :: (List.range A).flatMap
      (fun a => (labelPatterns A r).map (fun xs => a::xs))

theorem mem_labelPatterns (A r : Nat) (xs : List Nat)
    (hLen : xs.length ≤ r) (hLetters : ∀ a ∈ xs, a < A) :
    xs ∈ labelPatterns A r := by
  induction r generalizing xs with
  | zero =>
      have hNil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      exact List.mem_cons_self
  | succ r ih =>
      cases xs with
      | nil => exact List.mem_cons_self
      | cons a xs =>
          have hTail : xs ∈ labelPatterns A r :=
            ih xs (by simpa only [List.length_cons] using
              Nat.le_of_succ_le_succ hLen)
              (fun b hb => hLetters b (List.mem_cons_of_mem a hb))
          exact List.mem_cons_of_mem [] (List.mem_flatMap.mpr
            ⟨a,List.mem_range.mpr (hLetters a List.mem_cons_self),
              List.mem_map.mpr ⟨xs,hTail,rfl⟩⟩)

/-- Uniformly bounded literal words over a finite alphabet have one
cofinally recurring exact word, while retaining every prior reserve. -/
theorem live_label_pattern (A r : Nat) (R : Nat → Nat → Prop)
    (labels : Nat → List Nat) (hDown : Downward R) (hLive : Live R)
    (hLen : ∀ K n, R K n → (labels n).length ≤ r)
    (hLetters : ∀ K n, R K n → ∀ a ∈ labels n, a < A) :
    ∃ pattern : List Nat, pattern ∈ labelPatterns A r ∧
      Live (fun K n => R K n ∧ labels n = pattern) := by
  apply live_finite_choice (labelPatterns A r)
    (fun pattern K n => R K n ∧ labels n = pattern)
    (fun pattern A B n hAB h => ⟨hDown A B n hAB h.1,h.2⟩)
  intro K
  obtain ⟨n,hn,hR⟩ := hLive K
  exact ⟨n,hn,labels n,
    mem_labelPatterns A r (labels n) (hLen K n hR) (hLetters K n hR),hR,rfl⟩

#print axioms coordinateMatch_downward
#print axioms live_finite_choice
#print axioms live_coordinate
#print axioms live_vector_profile
#print axioms mem_labelPatterns
#print axioms live_label_pattern
end N152CarrySeparation.CarrySwitchCofinalProfile
