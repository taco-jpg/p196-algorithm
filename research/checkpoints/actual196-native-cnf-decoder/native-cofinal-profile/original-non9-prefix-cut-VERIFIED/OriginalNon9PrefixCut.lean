import HC28CompleteActualPrefixObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- A literal consumed-prefix segment of the ORIGINAL transducer.
    No terminal-extra emission is counted in this trace. -/
inductive LiteralCarryPrefix : State → State → List Nat → List Nat → Prop
  | stop (s : State) : LiteralCarryPrefix s s [] []
  | more {s t e : State} {q : Nat} {xs ys : List Nat}
      (he : Transition s q t) (ht : LiteralCarryPrefix t e xs ys) :
      LiteralCarryPrefix s e (q::xs) (emit s q t.high::ys)

theorem literalCarryPrefix_length {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) : xs.length=ys.length := by
  induction h with
  | stop s => rfl
  | more he ht ih => simp [ih]

/-- Exact decomposition of an original physical complete Walk at
    any consumed input-prefix cut. Its residual Walk retains the
    actual original input and output terminal centers. -/
theorem literalCarryPrefix_consume (p : List Nat) {s : State} {u v : Word}
    (h : Walk s u v) (r : List Nat) (hp : u.pairs=p++r) :
    ∃ e : State, ∃ ys tail : List Nat,
      v.pairs=ys++tail ∧ LiteralCarryPrefix s e p ys ∧
      Walk e ⟨r,u.center⟩ ⟨tail,v.center⟩ := by
  induction p generalizing s u v r with
  | nil =>
    simp only [List.nil_append] at hp
    refine ⟨s,[],v.pairs,rfl,LiteralCarryPrefix.stop s,?_⟩
    rw [←hp]
    cases u
    cases v
    exact h
  | cons a p ih =>
    cases h with
    | stop s c ht => simp at hp
    | more s t q u v he hw =>
      have hcons : q::u.pairs=a::(p++r) := hp
      obtain ⟨hq,hr⟩ := List.cons.inj hcons
      subst q
      obtain ⟨e,ys,tail,hout,htr,hres⟩ := ih hw r hr
      refine ⟨e,emit s a t.high::ys,tail,?_,LiteralCarryPrefix.more he htr,hres⟩
      change emit s a t.high::v.pairs=(emit s a t.high::ys)++tail
      rw [hout]
      rfl

/-- Equal reflected carry at the cut propagates backward through
    any equal literal input prefix. This uses exactly the original
    Transition carry equation, not an approximate local model. -/
theorem literalCarryPrefix_high_back {s e s' e' : State}
    {xs ys ys' : List Nat} (h : LiteralCarryPrefix s e xs ys)
    (h' : LiteralCarryPrefix s' e' xs ys') (hc : e.high=e'.high) :
    s.high=s'.high := by
  induction h generalizing s' e' ys' with
  | stop s =>
    cases h'
    exact hc
  | more he ht ih =>
    cases h' with
    | more he' ht' =>
      have hh := ih ht' hc
      rw [←he.2.2.2.1,←he'.2.2.2.1,hh]

/-- Original state update is deterministic once the reflected carry
    choice is fixed. With equal initial states and equal reflected
    cut carry, all literal emitted prefix coefficients agree. -/
theorem literalCarryPrefix_output_eq {s e e' : State} {xs ys ys' : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (h' : LiteralCarryPrefix s e' xs ys')
    (hc : e.high=e'.high) : ys=ys' := by
  induction h generalizing e' ys' with
  | stop s => cases h'; rfl
  | more he ht ih =>
    cases h' with
    | more he' ht' =>
      have hh := literalCarryPrefix_high_back ht ht' hc
      have htEq := he.2.2.2.2.trans (by rw [hh,←he'.2.2.2.2])
      subst htEq
      have htail := ih ht' hc
      rw [htail]

/-- A non9 consumed coefficient is a literal reflected-carry barrier:
    its incoming choice at the far side cannot affect the outgoing
    carry toward the prefix. -/
theorem original_non9_head_high {s : State} {a : Nat} {r : List Nat}
    {c : Option Nat} {v : Word} (hw : Walk s ⟨a::r,c⟩ v) (ha : a≠9) :
    s.high=a/10 := by
  cases hw with
  | more s t q u v he hw =>
    have hq := he.1
    have hb := he.2.2.1
    rw [←he.2.2.2.1]
    omega

/-- Two genuine original folded dynamics with the same literal
    input prefix followed by ONE non9 barrier have identical
    output prefixes strictly before that barrier, regardless of
    the remaining input, terminal centers or total widths.
    Moreover the original initial overflow choice agrees.
    No claim is made about output at/after the barrier itself. -/
theorem original_link_common_non9_prefix {u u' v v' : Word}
    (h : Link u v) (h' : Link u' v') (p r r' : List Nat) (a : Nat)
    (hp : u.pairs=p++a::r) (hp' : u'.pairs=p++a::r') (ha : a≠9) :
    ∃ k : Nat, k≤1 ∧ Walk (initial k) u v ∧ Walk (initial k) u' v' ∧
      ∃ ys tail tail' : List Nat, ys.length=p.length ∧
        v.pairs=ys++tail ∧ v'.pairs=ys++tail' := by
  obtain ⟨k,hk,hw⟩ := (link_iff _ _).mp h
  obtain ⟨k',hk',hw'⟩ := (link_iff _ _).mp h'
  obtain ⟨e,ys,tail,hout,htr,hres⟩ := literalCarryPrefix_consume p hw (a::r) hp
  obtain ⟨e',ys',tail',hout',htr',hres'⟩ := literalCarryPrefix_consume p hw' (a::r') hp'
  have hc : e.high=e'.high := (original_non9_head_high hres ha).trans
    (original_non9_head_high hres' ha).symm
  have hkk : k=k' := literalCarryPrefix_high_back htr htr' hc
  subst k'
  have he := literalCarryPrefix_output_eq htr htr' hc
  exact ⟨k,hk,hw,hw',ys,tail,tail',(literalCarryPrefix_length htr).symm,hout,by rw [he]; exact hout'⟩

#print axioms LiteralCarryPrefix
#print axioms literalCarryPrefix_length
#print axioms literalCarryPrefix_consume
#print axioms literalCarryPrefix_high_back
#print axioms literalCarryPrefix_output_eq
#print axioms original_non9_head_high
#print axioms original_link_common_non9_prefix
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
