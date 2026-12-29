import HCAbelianCover
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {K N J : Nat}

/-- The hypothetical learner is allowed a finite group-state observer (or
    even arbitrary finite memory) in addition to HC and physical parity. -/
def TailActionRefines (G : DFA K) (M : DFA J) (B : Nat) : Prop :=
  ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
    hcProfile.run hcProfile.start u.pairs=hcProfile.run hcProfile.start v.pairs →
    u.center=v.center → u.pairs.length%2=v.pairs.length%2 →
    G.run G.start u.pairs=G.run G.start v.pairs → (M.accepts u ↔ M.accepts v)

def CofinalActionAccept (G : DFA K) (M : DFA J) (x : FinalCell HCStates) (r : Fin 2) (g : Fin K) : Prop :=
  ∀ B, ∃ u : Word, PhysicalAt hcProfile x B u ∧ u.pairs.length%2=r.val ∧
    G.run G.start u.pairs=g ∧ M.accepts u

theorem cofinal_action_phys (G : DFA K) (M : DFA J) (x : FinalCell HCStates) (r : Fin 2) (g : Fin K)
    (h : CofinalActionAccept G M x r g) : CofinalActionPhys G x r g := by
  intro B
  obtain ⟨u,hu,hr,hg,_⟩ := h B
  exact ⟨u,hu,hr,hg⟩

theorem cofinal_action_exists (G : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ x r g, CofinalActionAccept G M x r g := by
  obtain ⟨x,hx⟩ := actual_profile_exists hcProfile
  have hphys := cofinal_actual_phys_accepted hcProfile M hc hs x hx
  let L := (List.finRange 2).flatMap (fun r => (List.finRange K).map (fun g => (r,g)))
  let P (a : Fin 2 × Fin K) (B : Nat) := ∃ u : Word, PhysicalAt hcProfile x B u ∧
    u.pairs.length%2=a.1.val ∧ G.run G.start u.pairs=a.2 ∧ M.accepts u
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle h
    obtain ⟨u,⟨hu,hq,hc',hl⟩,hr,hg,hacc⟩ := h
    exact ⟨u,⟨Nat.le_trans hle hu,hq,hc',hl⟩,hr,hg,hacc⟩
  have H : ∀ B, ∃ a∈L, P a B := by
    intro B
    obtain ⟨u,hu,hacc⟩ := hphys B
    let r : Fin 2 := parityOf u.pairs.length
    let g := G.run G.start u.pairs
    refine ⟨(r,g),?_,u,hu,rfl,rfl,hacc⟩
    exact List.mem_flatMap.mpr ⟨r,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨g,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
  obtain ⟨a,_,ha⟩ := finite_cofinal_fiber L P hm H
  exact ⟨x,a.1,a.2,ha⟩

/-- Exact group-state mixed-edge descent: the target group state is NOT
    required to be known in advance; finite cofinal pigeonhole chooses it
    along with the full target HC cell. The target parity is forced by
    the original terminal-center delta. -/
theorem cofinal_action_advance (G : DFA K) (M : DFA J) (S : DFA N)
    (f : Fin HCStates → Fin N) (hf : RunProjects hcProfile S f)
    (B : Nat) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (hobs : TailActionRefines G M B)
    (x : FinalCell HCStates) (y : FinalCell N) (r : Fin 2) (g : Fin K)
    (ha : CofinalActionAccept G M x r g) (he : CofinalActionMixed G S x y r g) :
    ∃ z g', cellProject f z=y ∧ CofinalActionAccept G M z (cellParity r x.2 y.2) g' := by
  obtain ⟨a,⟨hal,haq,hac,_⟩,har,hag,hacc⟩ := ha B
  let L := (List.finRange HCStates).flatMap (fun z => (List.finRange K).map (fun g' => (z,g')))
  let P (b : Fin HCStates × Fin K) (D : Nat) :=
    ∃ v : Word, PhysicalAt hcProfile (b.1,y.2) D v ∧
      v.pairs.length%2=(cellParity r x.2 y.2).val ∧ G.run G.start v.pairs=b.2 ∧
      M.accepts v ∧ f b.1=y.1
  have hm : ∀ b l m, l≤m → P b m → P b l := by
    intro b l m hle h
    obtain ⟨u,⟨hu,hq,hc',hl⟩,hr,hg,hacc',hf'⟩ := h
    exact ⟨u,⟨Nat.le_trans hle hu,hq,hc',hl⟩,hr,hg,hacc',hf'⟩
  have H : ∀ D, ∃ b∈L, P b D := by
    intro D
    obtain ⟨u,v,hl,hu,hv,huq,huc,hvq,hvc,hur,hug⟩ := he (max B D)
    have huacc := (hobs a u hal (Nat.le_trans (Nat.le_max_left B D) hu)
      (haq.trans huq.symm) (hac.trans huc.symm) (har.trans hur.symm) (hag.trans hug.symm)).1 hacc
    have hvacc := ((image_inclusion M).2 ⟨hc,hs⟩) _ ((exact_image M _).2 (Or.inr ⟨u,huacc,hl⟩))
    obtain ⟨w,hw⟩ := next_link_exists hl
    let z := hcProfile.run hcProfile.start v.pairs
    let g' := G.run G.start v.pairs
    have hpar := link_mod_delta hl 2 r.val hur
    rw [huc,hvc] at hpar
    refine ⟨(z,g'),?_,v,⟨Nat.le_trans (Nat.le_max_right B D) hv,rfl,hvc,w,hw⟩,hpar,rfl,hvacc,?_⟩
    · exact List.mem_flatMap.mpr ⟨z,List.mem_ofFn.mpr ⟨_,rfl⟩,List.mem_map.mpr ⟨g',List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
    · change f (hcProfile.run hcProfile.start v.pairs)=y.1
      rw [hf v.pairs,hvq]
  obtain ⟨b,_,hb⟩ := finite_cofinal_fiber L P hm H
  obtain ⟨_,_,_,_,_,hproj⟩ := hb 0
  refine ⟨(b.1,y.2),b.2,Prod.ext hproj rfl,?_⟩
  intro D
  obtain ⟨v,hv,hr,hg,hacc',_⟩ := hb D
  exact ⟨v,hv,hr,hg,hacc'⟩

/-- Conditional global consequence. HCActionCover is the missing
    original mixed-witness condition; it is NOT assumed proved for
    all cells, even when G is abelian. -/
theorem hc_action_cover_blocks (G : DFA K) (M : DFA J) (B : Nat)
    (hcover : HCActionCover G) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M hcProfile) (hobs : TailActionRefines G M B) : False := by
  have H : ∀ n : Nat, ∀ x r g, hcMinRankP x r=n → ¬ CofinalActionAccept G M x r g := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x r g hx ha
      rcases hcover x r g (cofinal_action_phys G M x r g ha) with hd|⟨b,hb,hr⟩|⟨b,hb,hr⟩
      · obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
        rw [hc_projectO_cell] at hd
        have hn := hc_denial_from_compact a h c z hd
        obtain ⟨u,⟨hu,hq,hc',_⟩,_,_,hacc⟩ := ha 0
        exact Bool.false_ne_true (hn.symm.trans (long_allowed hcProfile M 0 _ hsub ⟨u,hu,hq,hc',hacc⟩))
      · obtain ⟨y,g',hy,he⟩ := cofinal_action_advance G M fullProfile hcProjH hc_run_projectsH B hc hs hobs x b r g ha hb
        let r' := cellParity r x.2 b.2
        have hlt : hcMinRankP y r'<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leH y _)
          rwa [hy,←hx]
        exact ih _ hlt y r' g' rfl he
      · obtain ⟨y,g',hy,he⟩ := cofinal_action_advance G M center2Profile hcProjC hc_run_projectsC B hc hs hobs x b r g ha hb
        let r' := cellParity r x.2 b.2
        have hlt : hcMinRankP y r'<n := by
          apply Nat.lt_of_le_of_lt (hc_parity_min_leC y _)
          rwa [hy,←hx]
        exact ih _ hlt y r' g' rfl he
  obtain ⟨x,r,g,ha⟩ := cofinal_action_exists G M hc hs
  exact H _ x r g rfl ha

theorem no_original_hc_action_profile (G : DFA K) (M : DFA J) (B : Nat)
    (hcover : HCActionCover G) (hobs : TailActionRefines G M B) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q ha hw => hsafe L q ha (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  exact hc_action_cover_blocks G M B hcover hc hs hsub hobs

#print axioms cofinal_action_phys
#print axioms cofinal_action_exists
#print axioms cofinal_action_advance
#print axioms hc_action_cover_blocks
#print axioms no_original_hc_action_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
