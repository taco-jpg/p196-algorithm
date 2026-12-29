import Head1MissingCells
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def fullTransientPairs : List (Fin 223 × Fin 29) := [(0,0),(2,2),(3,3),(4,4),(3,5),(5,6),(7,8),(11,13)]
def fullSpecialOld : List (Fin 223) := [2,3,4,5,7]
def fullSpecialNew : List (Fin 29) := [2,3,4,5,6,8]

theorem full_head_special_predecessor_all : ∀ (a : Fin 29) (q : Fin 19), a≠0 →
    fullHead29.step a q.val∈fullSpecialNew → q.val=9 := by decide +kernel

theorem compact_nine_not_transient : ∀ a : Fin 223, compact.step a 9∉fullSpecialOld := by decide +kernel

theorem transient_pair_cases : ∀ (a : Fin 223) (b : Fin 29), (a,b)∈fullTransientPairs →
    a=0 ∨ a=11 ∨ (a∈fullSpecialOld ∧ b∈fullSpecialNew) := by
  intro a b h
  simp [fullTransientPairs] at h
  rcases h with h|h|h|h|h|h|h|h <;> simp_all [fullSpecialOld,fullSpecialNew]

theorem full_head_not_special_long (xs : List Nat) (hL : 2≤xs.length) (hxs : ∀ q∈xs, q<19) :
    ¬ (compact.run compact.start xs∈fullSpecialOld ∧ fullHead29.run fullHead29.start xs∈fullSpecialNew) := by
  obtain ⟨pre,q,rfl⟩ := exists_append_last xs (by intro h; rw [h] at hL; simp at hL)
  have hp : 0<pre.length := by simp at hL; omega
  have hq : q<19 := hxs q (by simp)
  have hpre : ∀ r∈pre, r<19 := fun r hr => hxs r (by simp [hr])
  have h0 := full_head_nonempty_run pre hp hpre
  rw [DFA.run_append,DFA.run_append]
  change ¬ (compact.step (compact.run compact.start pre) q∈fullSpecialOld ∧ fullHead29.step (fullHead29.run fullHead29.start pre) q∈fullSpecialNew)
  rintro ⟨ha,hb⟩
  have h9 := full_head_special_predecessor_all _ ⟨q,hq⟩ h0 hb
  change q=9 at h9
  rw [h9] at ha
  exact compact_nine_not_transient _ ha

theorem link_long_old_nonexceptional {u v : Word} (h : Link u v) (hL : 2≤u.pairs.length) :
    ¬ exceptional (compact.run compact.start u.pairs) := by
  obtain ⟨L,p,ha,rfl,_⟩ := h
  have hcoeff := fold_pairs_lt L p ha
  obtain ⟨x,xs,hxs,hx⟩ := fold_head_positive L p ha (show 0<(foldPrefix L p).pairs.length from by omega)
  have hp : (foldPrefix L p).pairs=x::xs := hxs
  rw [hp]
  apply valid_long_run_nonexceptional _ _ hx
  · rw [←hp]; omega
  · rw [←hp]; exact hcoeff

theorem full_all_transient_not_cofinal (a : Fin 223) (b : Fin 29) (z : Fin 11)
    (ht : (a,b)∈fullTransientPairs) : ¬ CofinalPhysical (join compact fullHead29) (pack a b,z) := by
  intro hc
  obtain ⟨u,v,hl,hu,hstate,_⟩ := hc 2
  have he := congrArg (unpack fullHead29.positive) hstate
  rw [join_start,join_run,unpack_pack,unpack_pack] at he
  have ha : compact.run compact.start u.pairs=a := congrArg Prod.fst he
  have hb : fullHead29.run fullHead29.start u.pairs=b := congrArg Prod.snd he
  have hn := link_long_old_nonexceptional hl hu
  rw [ha] at hn
  rcases transient_pair_cases a b ht with h|h|h
  · exact hn (Or.inl h)
  · exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact full_head_not_special_long u.pairs hu (link_source_alphabet hl) (by rw [ha,hb]; exact h)

#print axioms full_head_special_predecessor_all
#print axioms compact_nine_not_transient
#print axioms transient_pair_cases
#print axioms full_head_not_special_long
#print axioms link_long_old_nonexceptional
#print axioms full_all_transient_not_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
