import HC28CrossPumpSafety
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem gc28Body_append (as bs : List (Fin 4)) :
    gc28Body (as++bs)=gc28Body as++gc28Body bs := by
  induction as with
  | nil => rfl
  | cons b as ih => simp only [List.cons_append,gc28Body,ih,List.append_assoc]

theorem gc28Body_length (bs : List (Fin 4)) : (gc28Body bs).length=2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [gc28Body,List.length_append,List.length_cons,List.length_nil,ih]; omega

def gc28Repeat (bs : List (Fin 4)) : Nat → List (Fin 4)
  | 0 => []
  | k+1 => bs++gc28Repeat bs k

theorem gc28Repeat_length_lower (bs : List (Fin 4)) (hb : bs≠[]) (k : Nat) :
    k≤(gc28Repeat bs k).length := by
  have hpos : 0<bs.length := by cases bs <;> simp_all
  induction k with
  | zero => omega
  | succ k ih => simp only [gc28Repeat,List.length_append]; omega

def gc28Start (M : DFA J) : Fin J := M.run M.start [6,14,14,10]

theorem gc28Repeat_run (M : DFA J) (bs : List (Fin 4))
    (hret : M.run (gc28Start M) (gc28Body bs)=gc28Start M) (k : Nat) :
    M.run (gc28Start M) (gc28Body (gc28Repeat bs k))=gc28Start M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gc28Repeat,gc28Body_append,DFA.run_append,hret,ih]

/-- A genuine return in the unknown M at the true t28 prefix state
    preserves that prefix state at every repeated positive block
    body. It need not preserve the state trajectory of another M. -/
theorem gc28Repeat_prefix_state (M : DFA J) (bs : List (Fin 4))
    (hret : M.run (gc28Start M) (gc28Body bs)=gc28Start M) (k : Nat) :
    M.run M.start (gc28Prefix (gc28Repeat bs k))=gc28Start M := by
  unfold gc28Prefix
  rw [DFA.run_append]
  exact gc28Repeat_run M bs hret k

/-- Cofinal DFA-accepted VIRTUAL suffix crossing witnesses, derived
    from a real accepted t28 word and a positive state return.
    The pumped accepted words are NOT claimed to be actual orbit
    words. The swapped family has genuine original rejection. -/
theorem gc28_positive_return_cofinal_crossing (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (bs : List (Fin 4)) (hb : bs≠[])
    (hret : M.run (gc28Start M) (gc28Body bs)=gc28Start M) :
    ∀ B, ∃ cs : List (Fin 4), B≤(gc28Prefix cs).length ∧
      M.run M.start (gc28Prefix cs)=gc28Start M ∧
      M.accepts (gc28Unswapped cs) ∧ ¬M.accepts (gc28Swapped cs) ∧
      M.step (M.step (gc28Start M) 11) 16≠M.step (M.step (gc28Start M) 16) 11 := by
  intro B
  let cs := gc28Repeat bs B
  have hcs : B≤cs.length := gc28Repeat_length_lower bs hb B
  have hlen : B≤(gc28Prefix cs).length := by
    unfold gc28Prefix
    simp only [List.length_append,gc28Body_length,List.length_cons,List.length_nil]
    omega
  have hstate : M.run M.start (gc28Prefix cs)=gc28Start M := gc28Repeat_prefix_state M bs hret B
  have ha := actual_accepts_every M hc hs 28
  rw [gcActual28_word] at ha
  have hac : M.accepts (gc28Unswapped cs) := by
    change M.final (M.run M.start (gc28Prefix []++[11,16,16])) (some 14)=true at ha
    change M.final (M.run M.start (gc28Prefix cs++[11,16,16])) (some 14)=true
    rw [DFA.run_append] at ha ⊢
    rw [hstate]
    exact ha
  have hd := gc28_cross_if_accepts M hc hsafe hs cs hac
  rw [hstate] at hd
  exact ⟨cs,hlen,hstate,hac,gc28Swapped_rejected M hc hsafe hs cs,hd⟩

/-- Sharp parameter-uniform dichotomy for the arbitrary unknown
    original M: the positive four-block semigroup has NO return
    at the actual t28 prefix state, OR accepted/rejected literal
    crossings exist at every preserved-prefix bound, with FIXED
    state-action defect. Neither branch alone excludes all M. -/
theorem gc28_original_return_crossing_dichotomy (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    (∀ bs : List (Fin 4), bs≠[] → M.run (gc28Start M) (gc28Body bs)≠gc28Start M) ∨
    (∀ B, ∃ cs : List (Fin 4), B≤(gc28Prefix cs).length ∧
      M.run M.start (gc28Prefix cs)=gc28Start M ∧
      M.accepts (gc28Unswapped cs) ∧ ¬M.accepts (gc28Swapped cs) ∧
      M.step (M.step (gc28Start M) 11) 16≠M.step (M.step (gc28Start M) 16) 11) := by
  classical
  by_cases h : ∃ bs : List (Fin 4), bs≠[] ∧ M.run (gc28Start M) (gc28Body bs)=gc28Start M
  · obtain ⟨bs,hb,hr⟩ := h
    exact Or.inr (gc28_positive_return_cofinal_crossing M hc hsafe hs bs hb hr)
  · exact Or.inl (fun bs hb hr => h ⟨bs,hb,hr⟩)

#print axioms gc28Body_append
#print axioms gc28Body_length
#print axioms gc28Repeat
#print axioms gc28Repeat_length_lower
#print axioms gc28Start
#print axioms gc28Repeat_run
#print axioms gc28Repeat_prefix_state
#print axioms gc28_positive_return_cofinal_crossing
#print axioms gc28_original_return_crossing_dichotomy
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
