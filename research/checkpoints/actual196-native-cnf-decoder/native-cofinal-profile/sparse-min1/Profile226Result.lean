import ProfileFiberExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem profile_actual_bad : ∃ a, CofinalActual profile226 a ∧ CofinalBad profile226 a := by
  obtain ⟨a,ha⟩ := actual_profile_exists profile226
  obtain ⟨t,ht,hstate,_⟩ := ha 2
  let w := actualWord t
  have hL : 1<w.pairs.length := by change 1<(actualWord t).pairs.length; omega
  have hcoeff : ∀ q∈w.pairs, q<19 := fold_pairs_lt _ _ (actual_admissible t)
  obtain ⟨x,xs,hxs,hx⟩ := fold_head_positive _ _ (actual_admissible t) (show 0<w.pairs.length from Nat.lt_trans (by decide : 0<1) hL)
  have hxs' : w.pairs=x::xs := hxs
  have hex : ¬ exceptional (compact.run compact.start w.pairs) := by
    rw [hxs']
    apply valid_long_run_nonexceptional _ _ hx
    · rw [←hxs']; exact hL
    · rw [←hxs']; exact hcoeff
  have hp : profileProject a.1=compact.run compact.start w.pairs := by
    rw [←hstate]
    exact join_projects compact min1 w.pairs
  have hC : rankCell (cellProject profileProject a)<rankLimit := by
    apply cover_cert _ _
    change ¬ exceptional (profileProject a.1)
    rw [hp]
    exact hex
  have hb := sparse_fiber_rank_lift profile226 compact profileProject (join_projects compact min1)
    rankCell rankLimit exact_rank_condition (join_denial compact min1) profileSpecial
    profile_special_bad profile_unique a ⟨w.pairs,hstate⟩ hC
  exact ⟨a,ha,hb⟩

/-- Any state budget, arbitrary finite exceptions; eventual terminal
    language may now use the extra first-layer head12 semantic mask.
    The proof needs only two split fibers, not a full recomputed graph. -/
theorem no_extended_profile_repair {K : Nat} (M : DFA K) (B : Nat)
    (hobs : TailLanguageRefines profile226 M B) : checkSparseRepair M=false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hsub : Includes M profile226 := fun w hw => (join_accepts compact min1 w).2
      ((compact_language w).2 ((learner_maximal M).1 h.2.2 w hw))
    obtain ⟨a,ha,hb⟩ := profile_actual_bad
    exact False.elim (actual_profile_blocks profile226 M B h.1 h.2.1 hsub hobs a ha hb)

theorem no_eventual_extended_profile_repair {K : Nat} (M : DFA K) (B : Nat)
    (F : Fin 223 → Fin 4 → Option Nat → Bool)
    (h : ∀ w : Word, B≤w.pairs.length → (M.accepts w ↔
      F (compact.run compact.start w.pairs) (min1.run min1.start w.pairs) w.center=true)) :
    checkSparseRepair M=false := by
  apply no_extended_profile_repair M B
  intro u v hu hv he hc
  change (join compact min1).run (join compact min1).start u.pairs = (join compact min1).run (join compact min1).start v.pairs at he
  rw [join_start,join_run,join_run] at he
  have hh := congrArg (unpack min1.positive) he
  rw [unpack_pack,unpack_pack] at hh
  have hA : compact.run compact.start u.pairs=compact.run compact.start v.pairs := congrArg Prod.fst hh
  have hB : min1.run min1.start u.pairs=min1.run min1.start v.pairs := congrArg Prod.snd hh
  rw [h u hu,h v hv,hA,hB,hc]

#print axioms profile_actual_bad
#print axioms no_extended_profile_repair
#print axioms no_eventual_extended_profile_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
