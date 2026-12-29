import HCCompact87Action
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K : Nat}

/-- Exact finite reachability criterion. Only the five compact cone
    states can occur, crossed with the auxiliary finite state and
    original two width parities. Edges use the verified original
    compact transition AND the literal labelled core grammar. -/
inductive Core87Reach (G : DFA K) : Fin 223 → Fin K → Fin 2 → Prop where
  | start : Core87Reach G compact.start G.start (parityOf 0)
  | more {a b : Fin 223} {s : Fin K} {r : Fin 2} {q : Nat} :
      Core87Reach G a s r → q<19 → Compact87Edge a q b → compact.step a q=b →
      Core87Reach G b (G.step s q) (parityOf (r.val+1))

theorem core87_reach_core (G : DFA K) {a : Fin 223} {s : Fin K} {r : Fin 2}
    (h : Core87Reach G a s r) : Compact87Core a := by
  cases h with
  | start => decide
  | more hp hq he hs =>
    rw [←hs]
    exact (compact87_gate _ ⟨_,hq⟩).2 (hs ▸ he)

/-- The graph is sound for the entire original compact input word. -/
theorem core87_reach_word (G : DFA K) {a : Fin 223} {s : Fin K} {r : Fin 2}
    (h : Core87Reach G a s r) :
    ∃ xs : List Nat, (∀ q∈xs,q<19) ∧ compact.run compact.start xs=a ∧
      G.run G.start xs=s ∧ parityOf xs.length=r := by
  induction h with
  | start => exact ⟨[],by simp,rfl,rfl,rfl⟩
  | @more a b s r q hp hq he hs ih =>
    obtain ⟨xs,hv,hc,hg,hr⟩ := ih
    refine ⟨xs++[q],?_,?_,?_,?_⟩
    · intro t ht
      rw [List.mem_append,List.mem_singleton] at ht
      rcases ht with h|h
      · exact hv t h
      · rwa [h]
    · rw [DFA.run_append,hc,DFA.run_singleton,hs]
    · rw [DFA.run_append,hg,DFA.run_singleton]
    · apply Fin.ext
      change (xs++[q]).length%2=(r.val+1)%2
      have hr' : xs.length%2=r.val := congrArg Fin.val hr
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      omega

/-- Completeness for all alphabet-valid words into the backward cone,
    not just any selected group-state or selected paired SCC loop. -/
theorem core87_word_reach_reverse (G : DFA K) (zs : List Nat)
    (hv : ∀ q∈zs.reverse,q<19)
    (hc : Compact87Core (compact.run compact.start zs.reverse)) :
    Core87Reach G (compact.run compact.start zs.reverse) (G.run G.start zs.reverse) (parityOf zs.reverse.length) := by
  induction zs with
  | nil => exact Core87Reach.start
  | cons q qs ih =>
    have hq : q<19 := hv q (by simp)
    have hp : ∀ t∈qs.reverse,t<19 := fun t ht => hv t (by simp [ht])
    have hstep : Compact87Core (compact.step (compact.run compact.start qs.reverse) q) := by
      simpa only [List.reverse_cons,DFA.run_append,DFA.run_singleton] using hc
    have he := (compact87_gate (compact.run compact.start qs.reverse) ⟨q,hq⟩).1 hstep
    obtain ⟨hprev,_⟩ := compact87_edge_source _ _ q he
    have h := Core87Reach.more (ih hp hprev) hq he rfl
    have hr : parityOf ((parityOf qs.reverse.length).val+1)=parityOf (qs.reverse++[q]).length := by
      apply Fin.ext
      change (qs.reverse.length%2+1)%2=(qs.reverse++[q]).length%2
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      omega
    rw [hr] at h
    simpa only [List.reverse_cons,DFA.run_append,DFA.run_singleton] using h

theorem core87_word_reach (G : DFA K) (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : Compact87Core (compact.run compact.start xs)) :
    Core87Reach G (compact.run compact.start xs) (G.run G.start xs) (parityOf xs.length) := by
  simpa only [List.reverse_reverse] using core87_word_reach_reverse G xs.reverse
    (by simpa only [List.reverse_reverse] using hv) (by simpa only [List.reverse_reverse] using hc)

/-- EXACT iff: the finite five-state core graph crossed with the
    auxiliary finite state and physical parity recognizes precisely
    the cofinally realizable pair (group state, parity) in this ONE HC
    source cell. The only permutation premise is injective zero. -/
theorem core87_reach_iff_cofinal_fiber (G : DFA K)
    (h0 : ∀ a b, G.step a 0=G.step b 0 → a=b) (r : Fin 2) (g : Fin K) :
    Core87Reach G 87 g r ↔ CofinalActionPhys G core87CX r g := by
  constructor
  · intro h B
    obtain ⟨xs,hv,hc,hg,hr⟩ := core87_reach_word G h
    obtain ⟨u,w,hu,hur,hact,hlink,hq,huc,_,_,_⟩ := core87_action_matching G h0 B xs hv hc
    have hr' : xs.length%2=r.val := congrArg Fin.val hr
    exact ⟨u,⟨hu,hq,huc,w,hlink⟩,hur.trans hr',(hact G.start).trans hg⟩
  · intro h
    obtain ⟨u,⟨_,hq,_,w,hl⟩,hr,hg⟩ := h 0
    rw [hc_run_pack,core87_packed] at hq
    obtain ⟨hc,_,_⟩ := hc_pack_injective hq
    have hcore : Compact87Core (compact.run compact.start u.pairs) := by rw [hc]; decide
    have hre := core87_word_reach G u.pairs (link_source_alphabet hl) hcore
    have hr' : parityOf u.pairs.length=r := Fin.ext hr
    rwa [hc,hg,hr'] at hre

#print axioms core87_reach_core
#print axioms core87_reach_word
#print axioms core87_word_reach_reverse
#print axioms core87_word_reach
#print axioms core87_reach_iff_cofinal_fiber
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
