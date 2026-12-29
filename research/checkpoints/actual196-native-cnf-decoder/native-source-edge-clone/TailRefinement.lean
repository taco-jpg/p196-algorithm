import CofinalTrace
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

/-- Beyond a finite exceptional prefix length, the refined prefix state
    is determined by the original selected skeleton state. In particular,
    exact-prefix trie clones that expire after the last cloned prefix
    satisfy this. Persistent prefix/ordered observers need not satisfy it. -/
def TailRefines (S : DFA N) (M : DFA K) (B : Nat) : Prop :=
  ∀ xs ys : List Nat, B≤xs.length → B≤ys.length →
    S.run S.start xs = S.run S.start ys → M.run M.start xs = M.run M.start ys

theorem eventual_state_refines (S : DFA N) (M : DFA K) (B : Nat) (f : Fin N → Fin K)
    (h : ∀ xs : List Nat, B≤xs.length → M.run M.start xs = f (S.run S.start xs)) :
    TailRefines S M B := by
  intro xs ys hx hy he
  rw [h xs hx,h ys hy,he]

/-- Weaker semantic form: only terminal language, not the representation
    of the refined state, must forget finite exceptions. -/
def TailLanguageRefines (S : DFA N) (M : DFA K) (B : Nat) : Prop :=
  ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
    S.run S.start u.pairs = S.run S.start v.pairs → u.center=v.center →
    (M.accepts u ↔ M.accepts v)

theorem tail_state_language (S : DFA N) (M : DFA K) (B : Nat)
    (h : TailRefines S M B) : TailLanguageRefines S M B := by
  intro u v hu hv he hc
  have hs := h u.pairs v.pairs hu hv he
  unfold DFA.accepts
  rw [hs]
  change M.final (M.run M.start v.pairs) u.center = true ↔ _
  rw [hc]

def LongAccepted (S : DFA N) (M : DFA K) (B : Nat) (a : FinalCell N) : Prop :=
  ∃ w : Word, B≤w.pairs.length ∧ S.run S.start w.pairs = a.1 ∧
    w.center = slotCenter a.2.val ∧ M.accepts w

theorem long_allowed (S : DFA N) (M : DFA K) (B : Nat) (a : FinalCell N)
    (hsub : Includes M S) (ha : LongAccepted S M B a) : allowed S a = true := by
  obtain ⟨w,_,hp,hc,hw⟩ := ha
  have h := hsub w hw
  change S.final (S.run S.start w.pairs) w.center = true at h
  rwa [hp,hc] at h

theorem long_accepts_any (S : DFA N) (M : DFA K) (B : Nat) (a : FinalCell N)
    (hobs : TailLanguageRefines S M B) (ha : LongAccepted S M B a)
    (u : Word) (hu : B≤u.pairs.length) (hs : S.run S.start u.pairs = a.1)
    (hc : u.center = slotCenter a.2.val) : M.accepts u := by
  obtain ⟨w,hw,hp,hc',hacc⟩ := ha
  exact (hobs u w hu hw (hs.trans hp.symm) (hc.trans hc'.symm)).2 hacc

theorem long_propagate (S : DFA N) (M : DFA K) (B : Nat)
    (hc : Closed M) (hseed : M.accepts ⟨[7],some 18⟩) (hobs : TailLanguageRefines S M B)
    (a b : FinalCell N) (he : CofinalLink S a b)
    (ha : LongAccepted S M B a) : LongAccepted S M B b := by
  obtain ⟨u,v,hl,hu,hv,hua,huc,hvb,hvc⟩ := he B
  have hacc := long_accepts_any S M B a hobs ha u hu hua huc
  have hn : M.accepts v := ((image_inclusion M).2 ⟨hc,hseed⟩) _
    ((exact_image M _).2 (Or.inr ⟨u,hacc,hl⟩))
  exact ⟨v,hv,hvb,hvc,hn⟩

/-- Rank certificate over COFINAL physical edges. Only the chosen
    descending links matter: no exhaustive edge-set correctness assumed.
    This obstruction is uniform in exceptional prefix length and in the
    refined state budget. -/
theorem cofinal_rank_blocks (S : DFA N) (M : DFA K) (B : Nat)
    (r : FinalCell N → Nat) (limit : Nat)
    (hc : Closed M) (hseed : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M S) (hobs : TailLanguageRefines S M B)
    (hr : ∀ a, r a < limit →
      allowed S a = false ∨ ∃ b, CofinalLink S a b ∧ r b < r a) :
    ∀ a, r a < limit → ¬ LongAccepted S M B a := by
  have H : ∀ n : Nat, ∀ a, r a=n → n<limit → ¬ LongAccepted S M B a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he hn ha
      rcases hr a (by omega) with hb|⟨b,hl,hlt⟩
      · exact Bool.false_ne_true (hb.symm.trans (long_allowed S M B a hsub ha))
      · have hnb : r b < n := by omega
        exact ih (r b) hnb b rfl (by omega) (long_propagate S M B hc hseed hobs a b hl ha)
  intro a ha
  exact H (r a) a rfl ha

#print axioms eventual_state_refines
#print axioms tail_state_language
#print axioms long_allowed
#print axioms long_accepts_any
#print axioms long_propagate
#print axioms cofinal_rank_blocks
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
