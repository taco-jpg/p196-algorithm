import P196.DigitCarry.Centres.CentreAbstraction.Witnesses

namespace PaperCentreAbstraction

open DecimalDigits FoldedDecimal PaperLowCenters

def Prune (P : State → Prop) (s : State) : Prop :=
  P s ∧ ∀ t : State, Edge s t → P t

instance (P : State → Prop) [DecidablePred P] (s : State) : Decidable (Prune P s) := by
  unfold Prune; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_list_nodup : edges.Nodup := by decide

theorem safe_count : (states.filter fun s => decide (Safe s)).length = 13 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_prune : ∀ s : State,
    Prune Safe s ↔ s.val = 26 ∨ s.val = 27 ∨ s.val = 28 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_prune_count : (states.filter fun s => decide (Prune Safe s)).length = 3 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_prune : ∀ s : State, ¬Prune (Prune Safe) s := by decide

/-- No nonempty collection of these states is both universally safe over
all exterior completions and closed under every actual ordinary addition. -/
theorem no_universal_invariant (P : State → Prop)
    (hsafe : ∀ s, P s → UniversallySafe s)
    (hclosed : ∀ s t, P s → ConcreteEdge s t → P t) : ∀ s, ¬P s := by
  have h0 : ∀ s, P s → Safe s := fun s h => (universally_safe_iff s).mp (hsafe s h)
  have h1 : ∀ s, P s → Prune Safe s := by
    intro s hs
    exact ⟨h0 s hs,fun t he => h0 t (hclosed s t hs (every_edge_realized s t he))⟩
  intro s hs
  apply second_prune s
  exact ⟨h1 s hs,fun t he => h1 t (hclosed s t hs (every_edge_realized s t he))⟩

/-- Same obstruction written directly in terms of canonical positive
integers, without an abstract-edge premise in the user's invariant. -/
theorem no_universal_numeric_invariant (P : State → Prop)
    (hsafe : ∀ s n d L, P s → Canonical n d L → Matches s L (columnSum d L) →
      ¬Lychrel196.Palindrome (Lychrel196.step n))
    (hclosed : ∀ s t n d e L K, P s → Canonical n d L →
      Canonical (Lychrel196.step n) e K → Matches s L (columnSum d L) →
      Matches t K (columnSum e K) → P t) : ∀ s, ¬P s := by
  apply no_universal_invariant P
  · intro s hs n d L hd hm
    exact hsafe s n d L hs hd hm
  · rintro s t hs ⟨n,d,e,L,K,hd,he,hm,hm'⟩
    exact hclosed s t n d e L K hs hd he hm hm'

def oddExit (k : Fin 5) : List Nat := [10,0,9,10+2*k.val,9,0,10]

/-- The paper's explicit safe-odd exit, including its full actual carry
trace and all output digits, is checked for all five high odd states. -/
theorem odd_exit_trace : ∀ k : Fin 5,
    (List.range 8).map (carry (row (oddExit k))) = [0,1,0,0,1,1,0,1] ∧
    (List.range 8).map (extended (row (oddExit k)) 7) = [0,1,9,2*k.val,0,1,0,1] ∧
    center (nextColumns (row (oddExit k)) 7) (nextWidth (row (oddExit k)) 7) = 2*k.val := by
  decide

theorem exceptional_eleven_control :
    Lychrel196.step 29 = 121 ∧ Lychrel196.Palindrome 121 := by decide

end PaperCentreAbstraction
