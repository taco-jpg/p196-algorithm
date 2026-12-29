import ProfileSpecialPaths
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem profile_path_has_link (i : Fin ProfileCells) (h : allowed profile226 (profileCell i)=true) :
    ∃ y, CofinalLink profile226 (profileCell i) y := by
  rcases profile_path_cert i with hb|⟨_,hm,hin,hfin,hout⟩
  · exact False.elim (Bool.false_ne_true (hb.symm.trans h))
  · have hco := cofinal_terminal profile226 (profileNode (profileTermNode i))
          (profile_node_cofinal (profileTermNode i) hm) (profileCell i).2
          ⟨profileExtra i,(profileSlot i).val⟩ hfin (profileSlot i).isLt
    change CofinalLink profile226 ((profileNode (profileTermNode i)).2.1,(profileCell i).2)
       (profile226.run (profileNode (profileTermNode i)).2.2 (profileExtra i).toList,profileSlot i) at hco
    rw [hin,hout] at hco
    exact ⟨_,hco⟩

/-- The additional four-state first-step semantic mask is not simply a
    finite prefix edit. Two old-state-6 fibers remain distinguishable on
    arbitrarily long *physical* inputs with the same valid center. -/
theorem profile_persistent_difference (B : Nat) :
    ∃ u v : Word, (∃ u',Link u u') ∧ (∃ v',Link v v') ∧
      B≤u.pairs.length ∧ B≤v.pairs.length ∧
      compact.run compact.start u.pairs=compact.run compact.start v.pairs ∧ u.center=v.center ∧
      min1.run min1.start u.pairs≠min1.run min1.start v.pairs := by
  have h25 : ∃ y, CofinalLink profile226 (25,0) y := by
    rw [←profile_special25_cell 0]
    apply profile_path_has_link
    rw [profile_special25_cell]
    decide +kernel
  have h26 : ∃ y, CofinalLink profile226 (26,0) y := by
    rw [←profile_special26_cell 0]
    apply profile_path_has_link
    rw [profile_special26_cell]
    decide +kernel
  obtain ⟨_,h25⟩ := h25
  obtain ⟨_,h26⟩ := h26
  obtain ⟨u,u',hlu,hu,_,hu25,huc,_,_⟩ := h25 B
  obtain ⟨v,v',hlv,hv,_,hv26,hvc,_,_⟩ := h26 B
  refine ⟨u,v,⟨u',hlu⟩,⟨v',hlv⟩,hu,hv,?_,huc.trans hvc.symm,?_⟩
  · rw [←join_projects compact min1 u.pairs,←join_projects compact min1 v.pairs]
    change profileProject (profile226.run profile226.start u.pairs)=profileProject (profile226.run profile226.start v.pairs)
    rw [hu25,hv26]
    decide +kernel
  · have hU : min1.run min1.start u.pairs=1 := by
      have he := congrArg (unpack min1.positive) hu25
      change unpack min1.positive ((join compact min1).run (join compact min1).start u.pairs)=unpack min1.positive 25 at he
      rw [join_start,join_run,unpack_pack] at he
      exact (congrArg Prod.snd he).trans (by decide +kernel)
    have hV : min1.run min1.start v.pairs=2 := by
      have he := congrArg (unpack min1.positive) hv26
      change unpack min1.positive ((join compact min1).run (join compact min1).start v.pairs)=unpack min1.positive 26 at he
      rw [join_start,join_run,unpack_pack] at he
      exact (congrArg Prod.snd he).trans (by decide +kernel)
    rw [hU,hV]
    decide +kernel

theorem profile_not_eventual_state_overlay (B : Nat) : ¬ TailRefines compact profile226 B := by
  intro h
  obtain ⟨u,v,_,_,hu,hv,he,_,hne⟩ := profile_persistent_difference B
  exact join_distinguishes compact min1 u.pairs v.pairs hne (h u.pairs v.pairs hu hv he)

#print axioms profile_path_has_link
#print axioms profile_persistent_difference
#print axioms profile_not_eventual_state_overlay
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
