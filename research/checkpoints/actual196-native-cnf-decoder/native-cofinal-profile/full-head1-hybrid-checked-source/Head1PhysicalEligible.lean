import Head1FullExact
import Head1FiberExact
import Head1AllTransient
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

def fullProject (x : Fin (223*29)) : Fin 223 := (unpack fullHead29.positive x).1

theorem full_pack_unpack (x : Fin (223*29)) : pack (unpack fullHead29.positive x).1 (unpack fullHead29.positive x).2=x := by
  apply Fin.ext
  change x.val/29*29+x.val%29=x.val
  have hh := Nat.div_add_mod x.val 29
  omega

def FullEligible (a : Fin 223) (b : Fin 29) (z : Fin 11) : Prop :=
  b∈fullFiber a ∧ (a,b)∉fullTransientPairs ∧ fullHeadSignature b (slotCenter z.val)≠[]
instance decFullEligible (a : Fin 223) (b : Fin 29) (z : Fin 11) : Decidable (FullEligible a b z) :=
  inferInstanceAs (Decidable (b∈fullFiber a ∧ (a,b)∉fullTransientPairs ∧ fullHeadSignature b (slotCenter z.val)≠[]))

/-- Exact necessary predicate for physically cofinal source fibers.
    Pruning uses only proved reachable-pair invariant, direct 8-transient
    exclusion, and exact nonempty physical next-head semantics. -/
theorem full_physical_eligible (a : Fin 223) (b : Fin 29) (z : Fin 11)
    (h : CofinalPhysical fullProfile (pack a b,z)) : FullEligible a b z := by
  obtain ⟨u,v,hl,_,hstate,hc⟩ := h 2
  have he := congrArg (unpack fullHead29.positive) hstate
  change unpack fullHead29.positive ((join compact fullHead29).run (join compact fullHead29).start u.pairs)=unpack fullHead29.positive (pack a b) at he
  rw [join_start,join_run,unpack_pack,unpack_pack] at he
  have ha : compact.run compact.start u.pairs=a := congrArg Prod.fst he
  have hb : fullHead29.run fullHead29.start u.pairs=b := congrArg Prod.snd he
  have hf := full_fiber_reached u.pairs
  have hn := full_head1_nonempty u v hl
  rw [ha,hb] at hf
  rw [hb,hc] at hn
  exact ⟨hf,fun ht => full_all_transient_not_cofinal a b z ht h,hn⟩

/-- Recover the specific old selected terminal edge (rather than only
    existential descent), used for zero-cost reuse when a new source
    cell is the unique physically cofinal fiber of its old cell. -/
theorem exact_old_witness_link (x : FinalCell 223) (h : rankCell x<rankLimit)
    (ha : allowed compact x=true) : CofinalLink compact x (witTarget x) := by
  rcases rank_cert x.1 x.2 h with hb|⟨hm,hi,hr,hs,_⟩
  · exact False.elim (Bool.false_ne_true (hb.symm.trans ha))
  · rw [fastMark_eq] at hm
    rw [fastNode_eq] at hi hr
    have hh := cofinal_terminal compact (node (wit x).1) (node_cofinal (wit x).1 hm) x.2 (witRow x) hr hs
    change CofinalLink compact ((node (wit x).1).2.1,x.2)
      (compact.run (node (wit x).1).2.2 (witRow x).extra.toList,⟨(witRow x).slot,hs⟩) at hh
    rw [hi] at hh
    have he : (⟨(witRow x).slot%11,Nat.mod_lt _ (by decide)⟩ : Fin 11)=⟨(witRow x).slot,hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)
    unfold witTarget
    rw [fastNode_eq,he]
    exact hh

#print axioms full_pack_unpack
#print axioms full_physical_eligible
#print axioms exact_old_witness_link
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
