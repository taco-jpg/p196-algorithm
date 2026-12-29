import MixedProfileRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate FoldedDecimal
open Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {K : Nat}

theorem link_source_alphabet {u v : Word} (h : Link u v) : ∀ q∈u.pairs, q<19 := by
  obtain ⟨L,p,ha,rfl,_⟩ := h
  exact fold_pairs_lt L p ha

/-- Transient prefix upper bound. A finite predecessor rank only checks
    edges entering transient states: any prefix reaching such a state has
    bounded length. No reachability-exhaustion oracle is needed. -/
theorem transient_run_bound (R : DFA K) (t : Fin K → Option Nat)
    (hpred : ∀ a q n, q<19 → t (R.step a q)=some n → ∃ m, t a=some m ∧ m<n)
    (a : Fin K) (xs : List Nat) (n : Nat) (hxs : ∀ q∈xs, q<19)
    (ht : t (R.run a xs)=some n) : ∃ m, t a=some m ∧ m+xs.length≤n := by
  induction xs generalizing a n with
  | nil => exact ⟨n,ht,by simp⟩
  | cons q qs ih =>
    rw [DFA.run_cons] at ht
    obtain ⟨j,hj,hjle⟩ := ih (R.step a q) n (fun q hq => hxs q (by simp [hq])) ht
    obtain ⟨m,hm,hmlt⟩ := hpred a q j (hxs q (by simp)) hj
    exact ⟨m,hm,by simp; omega⟩

theorem transient_not_cofinal (R : DFA K) (t : Fin K → Option Nat)
    (hpred : ∀ a q n, q<19 → t (R.step a q)=some n → ∃ m, t a=some m ∧ m<n)
    (x : FinalCell K) (n : Nat) (ht : t x.1=some n) : ¬ CofinalPhysical R x := by
  intro h
  obtain ⟨u,v,hl,hu,hstate,_⟩ := h (n+1)
  have ht' : t (R.run R.start u.pairs)=some n := by rw [hstate]; exact ht
  obtain ⟨m,_,hm⟩ := transient_run_bound R t hpred _ _ _ (link_source_alphabet hl) ht'
  omega

/-- Semantic nonempty next-output profile is necessary for physical
    cofinality. The Boolean exactness may be supplied by any finite
    multivalued output observer, not merely one head mask. -/
theorem cofinal_physical_nonempty (R : DFA K) (Q : Fin K → Option Nat → Bool)
    (hn : ∀ u v : Word, Link u v → Q (R.run R.start u.pairs) u.center=true)
    (x : FinalCell K) (hx : CofinalPhysical R x) : Q x.1 (slotCenter x.2.val)=true := by
  obtain ⟨u,v,hl,_,hr,hc⟩ := hx 0
  have H := hn u v hl
  rwa [hr,hc] at H

#print axioms link_source_alphabet
#print axioms transient_run_bound
#print axioms transient_not_cofinal
#print axioms cofinal_physical_nonempty
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
