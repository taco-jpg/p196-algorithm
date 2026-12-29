import HCHMark3Walk
import HCHMark3Family
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

/-- Actual abelian two-element transition group: letter3 flips, all
    other letters (including zero) act by identity. This is auxiliary
    finite memory, NOT a candidate Closed/Safe DFA. -/
def h3Group : DFA 2 where
  positive := by decide
  step s q := if q=3 then parityOf (s.val+1) else s
  final _ _ := false

theorem h3_group_abelian : AbelianLetterAction h3Group := by
  refine ⟨?_,?_⟩
  · intro q hq a b he
    by_cases h : q=3
    · have hf : ∀ a b : Fin 2, parityOf (a.val+1)=parityOf (b.val+1) → a=b := by decide
      apply hf a b
      simpa [h3Group,h] using he
    · simpa [h3Group,h] using he
  · intro q r hq hr s
    by_cases h : q=3 <;> by_cases h' : r=3 <;> simp [h3Group,h,h']

theorem h3_group_unmarked (xs : List Nat) (s : Fin 2) (h : 3∉xs) :
    h3Group.run s xs=s := by
  induction xs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have hq : q≠3 := fun he => h (by simp [he])
    have ht : 3∉qs := fun he => h (by simp [he])
    rw [DFA.run_cons,ih _ ht]
    simp [h3Group,hq]

theorem h3_group_one_has3 (xs : List Nat) (h : h3Group.run h3Group.start xs=1) : 3∈xs := by
  by_cases hm : 3∈xs
  · exact hm
  · rw [h3_group_unmarked xs h3Group.start hm] at h
    exact False.elim ((by decide : h3Group.start≠1) h)

theorem h3_group_family_state (b : Bool) (n : Nat) :
    h3Group.run h3Group.start (h3U b n).pairs=if b then 1 else 0 := by
  change h3Group.run h3Group.start ([1,h3In b]++List.replicate n 0)=_
  rw [DFA.run_append,h3_group_unmarked (List.replicate n 0) _ (by simp)]
  cases b <;> decide

theorem h3_group_cofinal (r : Fin 2) (g : Fin 2) :
    CofinalActionPhys h3Group h3X r g := by
  intro B
  let b : Bool := decide (g=1)
  let n := 2*B+r.val
  obtain ⟨hl,hq,hc,_,_⟩ := h3_family_link b n
  refine ⟨h3U b n,⟨?_,hq,hc,h3V b n,hl⟩,?_,?_⟩
  · change B≤([1,h3In b]++List.replicate n 0).length
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    dsimp [n]; omega
  · change ([1,h3In b]++List.replicate n 0).length%2=r.val
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    dsimp [n]; have := r.isLt; omega
  · rw [h3_group_family_state]
    have hg : g=0 ∨ g=1 := by have := g.isLt; omega
    rcases hg with rfl|rfl <;> decide

theorem h3_slot_unique (z : Fin 11) (h : slotCenter z.val=slotCenter 7) : z=7 := by
  have h' : ∀ z : Fin 11, slotCenter z.val=slotCenter 7 → z=7 := by decide
  exact h' z h

/-- All cofinally physical marked group-state1 fibers have no X→H
    STRICT rank descent, for either source parity. Not just a failed
    choice of append path; every original Link is covered by the
    direct original-Walk invariant. C-side exits are not excluded. -/
theorem h3_group_no_H_exit (r : Fin 2) :
    ¬ ∃ y, CofinalActionMixed h3Group fullProfile h3X y r 1 ∧
      hcRankHP y (cellParity r h3X.2 y.2)<hcMinRankP h3X r := by
  intro h
  obtain ⟨y,hy,hrank⟩ := h
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,hg⟩ := hy 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨hvo,hvz⟩ := h3_original_target hl hcomp hhead hm hc
  have h1 : y.1=188 := hv.symm.trans hvo
  have h2 : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hy' : y=h3Y true := Prod.ext h1 h2
  rw [hy',h3_bad_rank,h3_rank_one] at hrank
  omega

theorem h3_group_zero_H_exit (r : Fin 2) :
    CofinalActionMixed h3Group fullProfile h3X (h3Y false) r 0 ∧
      hcRankHP (h3Y false) (cellParity r h3X.2 (h3Y false).2)<hcMinRankP h3X r := by
  refine ⟨?_,?_⟩
  · intro B
    let n := 2*B+r.val
    obtain ⟨hl,hq,hc,hv,hw⟩ := h3_family_link false n
    have hlen : B≤(h3U false n).pairs.length := by
      change B≤([1,h3In false]++List.replicate n 0).length
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
      dsimp [n]; omega
    refine ⟨h3U false n,h3V false n,hl,hlen,Nat.le_trans hlen (link_pairs_mono hl),hq,hc,hv,hw,?_,h3_group_family_state false n⟩
    change ([1,h3In false]++List.replicate n 0).length%2=r.val
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    dsimp [n]; have := r.isLt; omega
  · rw [h3_good_rank,h3_rank_one]; decide

/-- Exact finite H-side group-fiber criterion at this one original
    source cell: both finite group states and both parities are
    cofinally physically realizable, but H descent occurs iff g=0.
    In particular a full H-only lift would be false even for a
    two-element abelian group with zero permutation. -/
theorem h3_group_H_exit_iff (r : Fin 2) (g : Fin 2) :
    (∃ y, CofinalActionMixed h3Group fullProfile h3X y r g ∧
      hcRankHP y (cellParity r h3X.2 y.2)<hcMinRankP h3X r) ↔ g=0 := by
  have hg : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases hg with rfl|rfl
  · exact ⟨fun _ => rfl,fun _ => ⟨_,h3_group_zero_H_exit r⟩⟩
  · exact ⟨fun h => False.elim (h3_group_no_H_exit r h),fun h => False.elim ((by decide : (1 : Fin 2)≠0) h)⟩

#print axioms h3_group_abelian
#print axioms h3_group_unmarked
#print axioms h3_group_one_has3
#print axioms h3_group_family_state
#print axioms h3_group_cofinal
#print axioms h3_slot_unique
#print axioms h3_group_no_H_exit
#print axioms h3_group_zero_H_exit
#print axioms h3_group_H_exit_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
