import RawAlias
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
theorem seed_actual_link : Link ⟨[7],some 18⟩ ⟨[15],some 16⟩ :=
  ⟨3,seedCols,seedAdmissible,by decide +kernel,by decide +kernel⟩
theorem first_output_profile_distinct :
    (maskFilter learner54).run (maskFilter learner54).start [15] ≠
      (maskFilter learner54).run (maskFilter learner54).start [12,15] := by
  intro he
  have h1 : ((29,4) : PreCell 54) ∈ active learner54 [15] := by decide +kernel
  have h2 : ((29,4) : PreCell 54) ∉ active learner54 [12,15] := by decide +kernel
  have hread := (active_iff learner54 [15] (29,4)).2 h1
  rw [he] at hread
  exact h2 ((active_iff learner54 [12,15] (29,4)).1 hread)
def separateFinal {K : Nat} (P : DFA K) (v : Word) : DFA K where
  positive := P.positive
  step := P.step
  final s _ := decide (s = P.run P.start v.pairs)
theorem separate_accept {K : Nat} (P : DFA K) (v : Word) :
    (separateFinal P v).accepts v := by
  change decide (P.run P.start v.pairs = P.run P.start v.pairs) = true
  exact decide_eq_true rfl
theorem separate_reject {K : Nat} (P : DFA K) (v w : Word)
    (h : P.run P.start v.pairs ≠ P.run P.start w.pairs) :
    ¬ (separateFinal P v).accepts w := by
  intro hw
  change decide (P.run P.start w.pairs = P.run P.start v.pairs) = true at hw
  exact h (of_decide_eq_true hw).symm
theorem second_split_exists {K : Nat} (P : DFA K) (u w v z : Word)
    (hc : u.center = w.center) (hu : Link u v) (hw : Link w z)
    (he : P.run P.start z.pairs ≠ P.run P.start v.pairs) :
    ∃ L, ∃ Q : DFA L, Q.run Q.start u.pairs ≠ Q.run Q.start w.pairs :=
  ⟨count K,maskFilter (separateFinal P z),canonical_output_split (separateFinal P z)
    u w v z hc hu hw (separate_reject P z v he) (separate_accept P z)⟩
theorem concrete_second_split :
    ∃ L, ∃ Q : DFA L, Q.run Q.start [6,7] ≠ Q.run Q.start [7] :=
  second_split_exists (maskFilter learner54) ⟨[6,7],some 18⟩ ⟨[7],some 18⟩ ⟨[12,15],some 16⟩ ⟨[15],some 16⟩ rfl raw_first_link seed_actual_link first_output_profile_distinct
variable {N K : Nat}
def pack (a : Fin N) (b : Fin K) : Fin (N*K) :=
  ⟨a.val*K+b.val,by
    have h1 : a.val*K+b.val < (a.val+1)*K := by rw [Nat.add_mul,Nat.one_mul]; omega
    have h2 : (a.val+1)*K ≤ N*K := Nat.mul_le_mul_right _ (by have := a.isLt; omega)
    exact Nat.lt_of_lt_of_le h1 h2⟩
def unpack (hk : 0<K) (s : Fin (N*K)) : Fin N × Fin K :=
  (⟨s.val/K,(Nat.div_lt_iff_lt_mul hk).2 s.isLt⟩,⟨s.val%K,Nat.mod_lt _ hk⟩)
theorem unpack_pack (hk : 0<K) (a : Fin N) (b : Fin K) :
    unpack hk (pack a b) = (a,b) := by
  apply Prod.ext <;> apply Fin.ext
  · change (a.val*K+b.val)/K = a.val
    have he : a.val*K+b.val=b.val+K*a.val := by rw [Nat.mul_comm,Nat.add_comm]
    rw [he,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt b.isLt,Nat.zero_add]
  · change (a.val*K+b.val)%K = b.val
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt]
def join (S : DFA N) (P : DFA K) : DFA (N*K) where
  positive := Nat.mul_pos S.positive P.positive
  step s q := let (a,b) := unpack P.positive s; pack (S.step a q) (P.step b q)
  final s c := S.final (unpack P.positive s).1 c
theorem join_start (S : DFA N) (P : DFA K) : (join S P).start = pack S.start P.start := by
  apply Fin.ext
  change 0 = 0*K+0
  simp
theorem join_step (S : DFA N) (P : DFA K) (a : Fin N) (b : Fin K) (q : Nat) :
    (join S P).step (pack a b) q = pack (S.step a q) (P.step b q) := by
  simp [join,unpack_pack]
theorem join_run (S : DFA N) (P : DFA K) (a : Fin N) (b : Fin K) (xs : List Nat) :
    (join S P).run (pack a b) xs = pack (S.run a xs) (P.run b xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,join_step,ih]
theorem join_accepts (S : DFA N) (P : DFA K) (w : Word) :
    (join S P).accepts w ↔ S.accepts w := by
  unfold DFA.accepts
  rw [join_start,join_run]
  simp [join,unpack_pack]
theorem join_distinguishes (S : DFA N) (P : DFA K) (xs ys : List Nat)
    (h : P.run P.start xs ≠ P.run P.start ys) :
    (join S P).run (join S P).start xs ≠ (join S P).run (join S P).start ys := by
  intro he
  rw [join_start,join_run,join_run] at he
  have hh := congrArg (unpack P.positive) he
  rw [unpack_pack,unpack_pack] at hh
  exact h (congrArg Prod.snd hh)
theorem canonical_refinement (S : DFA N) (P : DFA K) (u w v z : Word)
    (hc : u.center = w.center) (hu : Link u v) (hw : Link w z)
    (hv : ¬ P.accepts v) (hz : P.accepts z) :
    (join S (maskFilter P)).run (join S (maskFilter P)).start u.pairs ≠
    (join S (maskFilter P)).run (join S (maskFilter P)).start w.pairs :=
  join_distinguishes S _ _ _ (canonical_output_split P u w v z hc hu hw hv hz)
theorem join_safe_image (S : DFA N) (P : DFA K) (hs : Safe (image S)) : Safe (image (join S P)) := by
  intro L q ha hw
  exact hs L q ha (image_mono (fun w h => (join_accepts S P w).1 h) _ hw)
theorem second_layer_refinement :
    ∃ L, ∃ Q : DFA L, Includes Q learner54 ∧
      (∀ w, learner54.accepts w → Q.accepts w) ∧ Q.run Q.start [6,7] ≠ Q.run Q.start [7] := by
  obtain ⟨L,Q,h⟩ := concrete_second_split
  exact ⟨54*L,join learner54 Q,fun w h => (join_accepts learner54 Q w).1 h,
    fun w h => (join_accepts learner54 Q w).2 h,join_distinguishes _ _ _ _ h⟩
#print axioms seed_actual_link
#print axioms first_output_profile_distinct
#print axioms separate_accept
#print axioms separate_reject
#print axioms second_split_exists
#print axioms concrete_second_split
#print axioms unpack_pack
#print axioms join_start
#print axioms join_step
#print axioms join_run
#print axioms join_accepts
#print axioms join_distinguishes
#print axioms canonical_refinement
#print axioms join_safe_image
#print axioms second_layer_refinement
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
