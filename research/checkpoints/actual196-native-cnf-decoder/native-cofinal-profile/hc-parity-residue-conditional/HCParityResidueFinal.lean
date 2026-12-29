import HCParityMaskConsumer
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
variable {K N J : Nat}

/-- Use the even refinement 2*p; its residue determines physical parity
    even when p is odd. No independent CRT assumption is needed. -/
theorem twice_mod_parity (n p : Nat) : n%(2*p)%2=n%2 :=
  Nat.mod_mod_of_dvd n ⟨p,rfl⟩

theorem twice_mod_original (n p : Nat) : n%(2*p)%p=n%p :=
  Nat.mod_mod_of_dvd n ⟨2,Nat.mul_comm _ _⟩

theorem cofinal_twice_to_parity (R : DFA K) (x : FinalCell K) (p k : Nat)
    (h : CofinalPhysRes R x (2*p) k) : CofinalPhysRes R x 2 (k%2) := by
  intro B
  obtain ⟨u,v,hl,hu,hq,hc,hr⟩ := h B
  exact ⟨u,v,hl,hu,hq,hc,by rw [←twice_mod_parity u.pairs.length p,hr]⟩

/-- Actual cofinal source lengths provide arbitrarily large numbers of the
    exact source residue. Dense terminal witnesses can use those lengths,
    not a guessed arithmetic progression. -/
theorem dense_to_even_res (R : DFA K) (S : DFA N) (x : FinalCell K) (y : FinalCell N)
    (p k : Nat) (hphys : CofinalPhysRes R x (2*p) k)
    (hd : MixedParityLengthExit R S x y (parityOf k)) :
    CofinalBetweenRes R S x y (2*p) k := by
  obtain ⟨D,hD⟩ := hd
  intro B
  obtain ⟨a,b,_,ha,_,_,hr⟩ := hphys (max B D)
  have hp : a.pairs.length%2=(parityOf k).val := by
    change a.pairs.length%2=k%2
    rw [←twice_mod_parity a.pairs.length p,hr]
  obtain ⟨u,v,hl,hlen,hq,hc,hv,hw⟩ := hD a.pairs.length (Nat.le_trans (Nat.le_max_right B D) ha) hp
  have hu : B≤u.pairs.length := by rw [hlen]; exact Nat.le_trans (Nat.le_max_left B D) ha
  exact ⟨u,v,hl,hu,Nat.le_trans hu (link_pairs_mono hl),hq,hc,hv,hw,by rwa [hlen]⟩

theorem even_target_cell_parity (p k : Nat) (z w : Fin 11) :
    parityOf ((k+linkPairDelta (slotCenter z.val) (slotCenter w.val))%(2*p))=cellParity (parityOf k) z w := by
  apply Fin.ext
  change (k+linkPairDelta (slotCenter z.val) (slotCenter w.val))%(2*p)%2=
    (k%2+linkPairDelta (slotCenter z.val) (slotCenter w.val))%2
  rw [twice_mod_parity]
  omega

theorem hc_parity_cover_blocks_even (M : DFA J) (B p : Nat) (hp : 0<p)
    (hcover : HCParityCover) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M hcProfile) (hobs : TailResidueRefines hcProfile M B (2*p)) : False := by
  have H : ∀ n : Nat, ∀ x k, hcMinRankP x (parityOf k)=n →
      ¬ CofinalAcceptRes hcProfile M x (2*p) k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x k hx ha
      have hphys := cofinal_res_phys hcProfile M x (2*p) k ha
      have hp2 := cofinal_twice_to_parity hcProfile x p k hphys
      obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
      have he := hc_physical_parity_eligible a h c z (parityOf k) hp2
      by_cases hd : allowed compact (a,z)=false
      · have hn := hc_denial_from_compact a h c z hd
        obtain ⟨u,⟨hu,hq,hc',_⟩,_,hacc⟩ := ha 0
        exact Bool.false_ne_true (hn.symm.trans (long_allowed hcProfile M 0 _ hsub ⟨u,hu,hq,hc',hacc⟩))
      have hall : allowed compact (a,z)=true := by
        cases hb : allowed compact (a,z) with
        | false => exact False.elim (hd hb)
        | true => rfl
      rcases hcover a h c z (parityOf k) he hall with ⟨b,hb,hr⟩|⟨b,hb,hr⟩
      · obtain ⟨y,hy,he'⟩ := cofinal_between_res_lift hcProfile fullProfile hcProjH hc_run_projectsH
          (hcPack a h c,z) b (2*p) k (dense_to_even_res hcProfile fullProfile _ b p k hphys hb)
        let k' := (k+linkPairDelta (slotCenter z.val) (slotCenter y.2.val))%(2*p)
        have hys : y.2=b.2 := congrArg Prod.snd hy
        have hpk : parityOf k'=cellParity (parityOf k) z b.2 := by
          dsimp [k']
          rw [even_target_cell_parity,hys]
        have hlt : hcMinRankP y (parityOf k')<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leH y _)
          rwa [hy,hpk,←hx]
        exact ih _ hlt y k' rfl (cofinal_res_advance hcProfile M B (2*p) k hc hs hobs _ y ha he')
      · obtain ⟨y,hy,he'⟩ := cofinal_between_res_lift hcProfile center2Profile hcProjC hc_run_projectsC
          (hcPack a h c,z) b (2*p) k (dense_to_even_res hcProfile center2Profile _ b p k hphys hb)
        let k' := (k+linkPairDelta (slotCenter z.val) (slotCenter y.2.val))%(2*p)
        have hlt : hcMinRankP y (parityOf k')<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leC y _)
          rwa [hy,←hx]
        exact ih _ hlt y k' rfl (cofinal_res_advance hcProfile M B (2*p) k hc hs hobs _ y ha he')
  obtain ⟨x,k,ha⟩ := cofinal_actual_res_exists hcProfile M hc hs (2*p) (by omega)
  exact H _ x k rfl ha

/-- Conditional on verified parity-dense cover (still separate finite
    arithmetic certificate), ANY positive modulus p is excluded.
    Original Safe/Closed/seed unchanged; not an unrestricted DFA result. -/
theorem no_original_hc_parity_dense_residue_profile {J : Nat} (M : DFA J) (B p : Nat) (hp : 0<p)
    (hcover : HCParityCover)
    (hobs : ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
      compact.run compact.start u.pairs=compact.run compact.start v.pairs →
      HeadResidual obs1 u.pairs v.pairs → HeadResidual centerObs2 u.pairs v.pairs →
      OutputTerminalResidual u.pairs v.pairs → u.center=v.center →
      u.pairs.length%p=v.pairs.length%p → (M.accepts u ↔ M.accepts v)) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q ha hw => hsafe L q ha (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  have H : TailResidueRefines hcProfile M B (2*p) := by
    intro u v hu hv he hcent hr
    rw [hc_run_pack,hc_run_pack] at he
    obtain ⟨ha,hh,hz⟩ := hc_pack_injective he
    have hr' : u.pairs.length%p=v.pairs.length%p := by
      rw [←twice_mod_original u.pairs.length p,←twice_mod_original v.pairs.length p,hr]
    exact hobs u v hu hv ha (full_head1_residual hh) (c2_residual hz)
      (output_terminal_compact_factor ha) hcent hr'
  exact hc_parity_cover_blocks_even M B p hp hcover hc hs hsub H

#print axioms twice_mod_parity
#print axioms twice_mod_original
#print axioms cofinal_twice_to_parity
#print axioms dense_to_even_res
#print axioms even_target_cell_parity
#print axioms hc_parity_cover_blocks_even
#print axioms no_original_hc_parity_dense_residue_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
