import PreimageRows
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {K L N : Nat}
def orderInsert (a : PreCell K) : List (PreCell K) → List (PreCell K)
  | [] => [a]
  | b::bs => if a.1.val*K+a.2.val ≤ b.1.val*K+b.2.val then a::b::bs else b::orderInsert a bs
theorem orderInsert_mem (a x : PreCell K) (xs : List (PreCell K)) :
    x ∈ orderInsert a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => simp [orderInsert]
  | cons b bs ih =>
    unfold orderInsert
    split
    · simp
    · simp only [List.mem_cons,ih]
      exact ⟨fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim Or.inl (fun e => Or.inr (Or.inr e))),
        fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim Or.inl (fun e => Or.inr (Or.inr e)))⟩
def orderSort : List (PreCell K) → List (PreCell K)
  | [] => []
  | a::as => orderInsert a (orderSort as)
theorem orderSort_mem (xs : List (PreCell K)) (b : PreCell K) :
    b ∈ orderSort xs ↔ b ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [orderSort,orderInsert_mem,ih,List.mem_cons]
def nextSet (P : DFA K) (s : List (PreCell K)) (q : Nat) : List (PreCell K) :=
  orderSort (s.flatMap fun a => preMove P a q)
theorem nextSet_mem (P : DFA K) (s : List (PreCell K)) (q : Nat) (b : PreCell K) :
    b ∈ nextSet P s q ↔ ∃ a ∈ s, b ∈ preMove P a q := by simp [nextSet,orderSort_mem]
structure TableCert (P : DFA K) (L : Nat) where
  pos : 0<L
  rows : Fin L → List (PreCell K)
  step : Fin L → Nat → Fin L
  initial : rows ⟨0,pos⟩ = [init P]
  exact : ∀ i q, rows (step i q) = nextSet P (rows i) q
def filter (P : DFA K) (T : TableCert P L) : DFA L where
  positive := T.pos
  step := T.step
  final i c := !(T.rows i).any (fun a => preFinal P a c)
theorem filter_reject (P : DFA K) (T : TableCert P L) (i : Fin L) (xs : List Nat) (c : Option Nat) :
    (filter P T).final ((filter P T).run i xs) c = false ↔
      ∃ a ∈ T.rows i, PreTail P a xs c := by
  induction xs generalizing i with
  | nil =>
    change (!(T.rows i).any (fun a => preFinal P a c)) = false ↔ _
    simp [PreTail]
  | cons q qs ih =>
    rw [DFA.run_cons,ih]
    change (∃ b ∈ T.rows (T.step i q), PreTail P b qs c) ↔ _
    rw [T.exact]
    simp only [nextSet_mem,PreTail]
    constructor
    · rintro ⟨b,⟨a,ha,hb⟩,ht⟩
      exact ⟨a,ha,b,hb,ht⟩
    · rintro ⟨a,ha,b,hb,ht⟩
      exact ⟨b,⟨a,ha,hb⟩,ht⟩
theorem filter_reject_iff (P : DFA K) (T : TableCert P L) (w : Word) :
    ¬ (filter P T).accepts w ↔ ∃ v, Link w v ∧ ¬ P.accepts v := by
  have h := filter_reject P T (filter P T).start w.pairs w.center
  have hi : T.rows (filter P T).start = [init P] := T.initial
  rw [hi] at h
  simp only [List.mem_singleton] at h
  change ¬ ((filter P T).final ((filter P T).run (filter P T).start w.pairs) w.center = true) ↔ _
  rw [show (¬ ((filter P T).final ((filter P T).run (filter P T).start w.pairs) w.center = true)) ↔
    (filter P T).final ((filter P T).run (filter P T).start w.pairs) w.center = false from Bool.eq_false_iff.symm]
  rw [h]
  constructor
  · rintro ⟨a,rfl,ht⟩
    exact (preTail_init_iff P w).1 ht
  · intro hv
    exact ⟨_,rfl,(preTail_init_iff P w).2 hv⟩
theorem filter_accepts_iff (P : DFA K) (T : TableCert P L) (w : Word) :
    (filter P T).accepts w ↔ ∀ v, Link w v → P.accepts v := by
  classical
  constructor
  · intro h v hl
    apply Classical.byContradiction
    intro hn
    exact ((filter_reject_iff P T w).2 ⟨v,hl,hn⟩) h
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨v,hl,hv⟩ := (filter_reject_iff P T w).1 hn
    exact hv (h v hl)
theorem image_inclusion_filter (P : DFA K) (T : TableCert P L) (M : DFA N) :
    Includes (image M) P ↔ P.accepts ⟨[7],some 18⟩ ∧ Includes M (filter P T) := by
  constructor
  · intro h
    refine ⟨h _ (seed_image M),?_⟩
    intro w hw
    apply (filter_accepts_iff P T w).2
    intro v hl
    exact h _ ((exact_image M v).2 (Or.inr ⟨w,hw,hl⟩))
  · rintro ⟨hs,h⟩ v hv
    rcases (exact_image M v).1 hv with rfl|⟨w,hw,hl⟩
    · exact hs
    · exact (filter_accepts_iff P T w).1 (h w hw) v hl
theorem safety_filter (T : TableCert safeMonitor L) (M : DFA N) :
    Safe (image M) ↔ Includes M (filter safeMonitor T) := by
  rw [image_safe_iff,image_inclusion_filter]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩
theorem filter_image_safe (T : TableCert safeMonitor L) : Safe (image (filter safeMonitor T)) :=
  (safety_filter T _).2 fun _ h => h
#print axioms orderInsert_mem
#print axioms orderSort_mem
#print axioms nextSet_mem
#print axioms filter_reject
#print axioms filter_reject_iff
#print axioms filter_accepts_iff
#print axioms image_inclusion_filter
#print axioms safety_filter
#print axioms filter_image_safe
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
