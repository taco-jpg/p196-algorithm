import HCActualParikhNoncommute
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat} {A : Type}

/-- An exact literal path to an original admissible finite bad word.
    No projection gluing or observer-state factorization. -/
inductive LiteralBadPath : Word → Prop
  | stop {w} : Ready w → FiniteBad w → LiteralBadPath w
  | more {u v} : Link u v → LiteralBadPath v → LiteralBadPath u

theorem literalBadPath_rejected (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {w : Word} (hp : LiteralBadPath w) : ¬ M.accepts w := by
  induction hp with
  | stop hready hbad => exact ready_bad_rejected M hsafe hready hbad
  | more hl _ ih =>
    intro ha
    exact ih ((image_inclusion M).2 ⟨hc,hs⟩ _ ((exact_image M _).2 (Or.inr ⟨_,ha,hl⟩)))

/-- Along a permutation path between unequal Boolean observations,
    some adjacent swap changes the observation. The crossing word
    retains the EXACT original multiset. No assumption on F. -/
theorem permutation_bool_crossing {xs ys : List A} (hp : List.Perm xs ys)
    (F : List A → Bool) (hne : F xs≠F ys) :
    ∃ l r : List A, ∃ a b : A,
      List.Perm xs (l++a::b::r) ∧
        F (l++a::b::r)≠F (l++b::a::r) := by
  induction hp generalizing F with
  | nil => exact False.elim (hne rfl)
  | cons z hp ih =>
    obtain ⟨l,r,a,b,hpr,hc⟩ := ih (fun w => F (z::w)) hne
    exact ⟨z::l,r,a,b,List.Perm.cons z hpr,hc⟩
  | swap a b r =>
    exact ⟨[],r,b,a,List.Perm.refl _,hne⟩
  | @trans x y z h1 h2 ih1 ih2 =>
    by_cases hmid : F x = F y
    · obtain ⟨l,r,a,b,hpr,hc⟩ := ih2 F (fun he => hne (hmid.trans he))
      exact ⟨l,r,a,b,h1.trans hpr,hc⟩
    · exact ih1 F hmid

/-- If two literal suffix permutations following the same exact
    prefix have different final labels, there is an adjacent swap
    farther along that preserved prefix at a genuine noncommuting
    state of M. This applies to arbitrary noncommuting finite M. -/
theorem permutation_suffix_action_crossing (M : DFA J) (p xs ys : List Nat) (c : Option Nat)
    (hp : List.Perm xs ys)
    (hne : M.final (M.run M.start (p++xs)) c≠M.final (M.run M.start (p++ys)) c) :
    ∃ l r : List Nat, ∃ a b : Nat,
      List.Perm xs (l++a::b::r) ∧
      M.final (M.run M.start (p++(l++a::b::r))) c≠
        M.final (M.run M.start (p++(l++b::a::r))) c ∧
      M.step (M.step (M.run M.start (p++l)) a) b≠
        M.step (M.step (M.run M.start (p++l)) b) a := by
  obtain ⟨l,r,a,b,hpr,hc⟩ := permutation_bool_crossing hp
    (fun w => M.final (M.run M.start (p++w)) c) hne
  refine ⟨l,r,a,b,hpr,hc,?_⟩
  intro he
  apply hc
  have ha : p++(l++a::b::r)=(p++l)++(a::b::r) := by simp [List.append_assoc]
  have hb : p++(l++b::a::r)=(p++l)++(b::a::r) := by simp [List.append_assoc]
  show M.final (M.run M.start (p++(l++a::b::r))) c=
    M.final (M.run M.start (p++(l++b::a::r))) c
  rw [ha,hb]
  simp only [DFA.run_append,DFA.run_cons] at he ⊢
  rw [he]

/-- Uniform crossing criterion anchored to an ACTUAL accepted orbit
    word and a genuine rejected suffix permutation. The preserved
    prefix is arbitrary, not a selected length or a finite search. -/
theorem actual_suffix_crossing (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (t : Nat) (p xs ys : List Nat) (c : Option Nat)
    (ha : actualWord t=⟨p++xs,c⟩)
    (hp : List.Perm xs ys) (hb : LiteralBadPath ⟨p++ys,c⟩) :
    ∃ l r : List Nat, ∃ a b : Nat,
      List.Perm xs (l++a::b::r) ∧ a<19 ∧ b<19 ∧
      M.final (M.run M.start (p++(l++a::b::r))) c≠
        M.final (M.run M.start (p++(l++b::a::r))) c ∧
      M.step (M.step (M.run M.start (p++l)) a) b≠
        M.step (M.step (M.run M.start (p++l)) b) a := by
  have hacc := actual_accepts_every M hc hs t
  rw [ha] at hacc
  have hbad := literalBadPath_rejected M hc hsafe hs hb
  have hn : M.final (M.run M.start (p++xs)) c≠M.final (M.run M.start (p++ys)) c := by
    intro he
    apply hbad
    change M.final (M.run M.start (p++ys)) c=true
    rwa [←he]
  obtain ⟨l,r,a,b,hperm,hchange,hdefect⟩ := permutation_suffix_action_crossing M p xs ys c hp hn
  have hv := fold_pairs_lt _ _ (actual_admissible t)
  change ∀ x∈(actualWord t).pairs, x<19 at hv
  rw [ha] at hv
  have ha' : a∈xs := (hperm.mem_iff).2 (by simp)
  have hb' : b∈xs := (hperm.mem_iff).2 (by simp)
  exact ⟨l,r,a,b,hperm,hv a (List.mem_append_right _ ha'),hv b (List.mem_append_right _ hb'),hchange,hdefect⟩

#print axioms LiteralBadPath
#print axioms literalBadPath_rejected
#print axioms permutation_bool_crossing
#print axioms permutation_suffix_action_crossing
#print axioms actual_suffix_crossing
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
