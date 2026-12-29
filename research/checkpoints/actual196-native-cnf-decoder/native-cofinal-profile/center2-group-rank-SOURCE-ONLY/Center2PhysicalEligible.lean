import Center2Exact
import Center2FiberExact
import Center2GroupRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def center2Project (x : Fin (223*145)) : Fin 223 := (unpack c2Min.positive x).1

theorem center2_pack_unpack (x : Fin (223*145)) : pack (unpack c2Min.positive x).1 (unpack c2Min.positive x).2=x := by
  apply Fin.ext
  change x.val/145*145+x.val%145=x.val
  have hh := Nat.div_add_mod x.val 145
  omega

theorem center2_cell_decomp (x : FinalCell (223*145)) : ∃ a : Fin 223, ∃ b : Fin 145, ∃ z : Fin 11, x=(pack a b,z) :=
  ⟨(unpack c2Min.positive x.1).1,(unpack c2Min.positive x.1).2,x.2,Prod.ext (center2_pack_unpack x.1).symm rfl⟩

theorem center2_cell_project (a : Fin 223) (b : Fin 145) (z : Fin 11) : cellProject center2Project (pack a b,z)=(a,z) := by
  apply Prod.ext
  · change (unpack c2Min.positive (pack a b)).1=a
    exact congrArg Prod.fst (unpack_pack c2Min.positive a b)
  · rfl

def Center2Eligible (a : Fin 223) (b : Fin 145) (z : Fin 11) : Prop :=
  b∈center2Fiber a ∧ ¬ exceptional a ∧ c2Signature b (slotCenter z.val)≠[]
instance decCenter2Eligible (a : Fin 223) (b : Fin 145) (z : Fin 11) : Decidable (Center2Eligible a b z) :=
  inferInstanceAs (Decidable (b∈center2Fiber a ∧ ¬ exceptional a ∧ c2Signature b (slotCenter z.val)≠[]))

/-- Necessary physical eligibility uses only exact reachable pair
    invariant, previous old exceptional-state theorem for long linked
    words, and existence of two genuine arithmetic successor links. -/
theorem center2_physical_eligible (a : Fin 223) (b : Fin 145) (z : Fin 11)
    (h : CofinalPhysical center2Profile (pack a b,z)) : Center2Eligible a b z := by
  obtain ⟨u,v,hl,hu,hstate,hc⟩ := h 2
  have he := congrArg (unpack c2Min.positive) hstate
  change unpack c2Min.positive ((join compact c2Min).run (join compact c2Min).start u.pairs)=unpack c2Min.positive (pack a b) at he
  rw [join_start,join_run,unpack_pack,unpack_pack] at he
  have ha : compact.run compact.start u.pairs=a := congrArg Prod.fst he
  have hb : c2Min.run c2Min.start u.pairs=b := congrArg Prod.snd he
  have hf := center2_fiber_reached u.pairs
  rw [ha,hb] at hf
  have hn := link_long_old_nonexceptional hl hu
  rw [ha] at hn
  obtain ⟨w,hw⟩ := next_link_exists hl
  have hm := (c2_exact u w.center).2 ⟨v,w,hl,hw,rfl⟩
  change w.center∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start u.pairs) u.center at hm
  rw [observed_run,hb,hc] at hm
  refine ⟨hf,hn,?_⟩
  intro hem
  rw [hem] at hm
  simp at hm

#print axioms center2_pack_unpack
#print axioms center2_cell_decomp
#print axioms center2_cell_project
#print axioms center2_physical_eligible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
