import HCHiddenTwoColorControl
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {K N J : Nat}

/-- Width growth is at most one decimal position. The paired-prefix
    length increases by one exactly in the odd-to-even growth case,
    detected solely by the original literal terminal centers. -/
def linkPairDelta (u v : Option Nat) : Nat := if u.isSome && v.isNone then 1 else 0

theorem link_pairs_delta {u v : Word} (h : Link u v) :
    v.pairs.length=u.pairs.length+linkPairDelta u.center v.center := by
  obtain ⟨L,q,ha,rfl,rfl⟩ := h
  unfold foldPrefix inputCenter linkPairDelta
  simp only [List.length_ofFn]
  unfold nextWidth
  split
  · rename_i hflat
    by_cases he : L%2=0 <;> simp [he]
  · rename_i hgrow
    by_cases he : L%2=0
    · have he' : (L+1)%2≠0 := by omega
      simp [he,he']
      omega
    · have he' : (L+1)%2=0 := by omega
      simp [he,he']
      omega

theorem link_pairs_mono {u v : Word} (h : Link u v) : u.pairs.length≤v.pairs.length := by
  rw [link_pairs_delta h]
  exact Nat.le_add_right _ _

theorem link_mod_delta {u v : Word} (h : Link u v) (p r : Nat)
    (hr : u.pairs.length%p=r) :
    v.pairs.length%p=(r+linkPairDelta u.center v.center)%p := by
  have hr' : r%p=r := by rw [←hr,Nat.mod_mod]
  rw [link_pairs_delta h,Nat.add_mod,hr]
  have hf := Nat.add_mod r (linkPairDelta u.center v.center) p
  rw [hr'] at hf
  exact hf.symm

/-- Cofinality at one fixed source length residue. The target residue
    is forced by the literal center pair, not chosen independently. -/
def CofinalBetweenRes (R : DFA K) (S : DFA N)
    (x : FinalCell K) (y : FinalCell N) (p r : Nat) : Prop :=
  ∀ B, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    S.run S.start v.pairs=y.1 ∧ v.center=slotCenter y.2.val ∧ u.pairs.length%p=r

def CofinalPhysRes (R : DFA K) (x : FinalCell K) (p r : Nat) : Prop :=
  ∀ B, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧ u.pairs.length%p=r

def CofinalAcceptRes (R : DFA K) (M : DFA J) (x : FinalCell K) (p r : Nat) : Prop :=
  ∀ B, ∃ u, PhysicalAt R x B u ∧ u.pairs.length%p=r ∧ M.accepts u

def TailResidueRefines (R : DFA K) (M : DFA J) (B p : Nat) : Prop :=
  ∀ u v : Word, B≤u.pairs.length → B≤v.pairs.length →
    R.run R.start u.pairs=R.run R.start v.pairs →
    u.center=v.center → u.pairs.length%p=v.pairs.length%p →
    (M.accepts u ↔ M.accepts v)

theorem cofinal_res_phys (R : DFA K) (M : DFA J) (x : FinalCell K) (p r : Nat)
    (h : CofinalAcceptRes R M x p r) : CofinalPhysRes R x p r := by
  intro B
  obtain ⟨u,⟨hu,hq,hc,v,hl⟩,hr,_⟩ := h B
  exact ⟨u,v,hl,hu,hq,hc,hr⟩

/-- A residue-respecting mixed edge lifts to one cofinal exact target
    fiber with the SAME source residue. No product with p is enumerated. -/
theorem cofinal_between_res_lift (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (x : FinalCell K) (b : FinalCell N)
    (p r : Nat) (h : CofinalBetweenRes R S x b p r) :
    ∃ y, cellProject f y=b ∧ CofinalBetweenRes R R x y p r := by
  let P (j : Fin K) (B : Nat) : Prop := ∃ u v : Word,
    Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    R.run R.start u.pairs=x.1 ∧ u.center=slotCenter x.2.val ∧
    R.run R.start v.pairs=j ∧ v.center=slotCenter b.2.val ∧ u.pairs.length%p=r ∧ f j=b.1
  have hm : ∀ j l m, l≤m → P j m → P j l := by
    intro j l m hle hp
    obtain ⟨u,v,hl,hu,hv,hui,huc,hvj,hvc,hr,hproj'⟩ := hp
    exact ⟨u,v,hl,Nat.le_trans hle hu,Nat.le_trans hle hv,hui,huc,hvj,hvc,hr,hproj'⟩
  have H : ∀ B, ∃ j∈List.finRange K, P j B := by
    intro B
    obtain ⟨u,v,hl,hu,hv,hux,huc,hvb,hvc,hr⟩ := h B
    refine ⟨R.run R.start v.pairs,List.mem_ofFn.mpr ⟨_,rfl⟩,u,v,hl,hu,hv,
      hux,huc,rfl,hvc,hr,?_⟩
    rw [hproj v.pairs,hvb]
  obtain ⟨j,_,hj⟩ := finite_cofinal_fiber (List.finRange K) P hm H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hjb⟩ := hj 0
  refine ⟨(j,b.2),Prod.ext hjb rfl,?_⟩
  intro B
  obtain ⟨u,v,hl,hu,hv,hux,huc,hvj,hvc,hr,_⟩ := hj B
  exact ⟨u,v,hl,hu,hv,hux,huc,hvj,hvc,hr⟩

theorem cofinal_res_advance (R : DFA K) (M : DFA J)
    (B p r : Nat) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailResidueRefines R M B p) (x y : FinalCell K)
    (ha : CofinalAcceptRes R M x p r) (he : CofinalBetweenRes R R x y p r) :
    CofinalAcceptRes R M y p ((r+linkPairDelta (slotCenter x.2.val) (slotCenter y.2.val))%p) := by
  intro D
  obtain ⟨a,⟨hal,har,hac,_⟩,ham,haacc⟩ := ha B
  obtain ⟨u,v,hl,hu,hv,hur,huc,hvr,hvc,hum⟩ := he (max D B)
  have huacc := (hobs a u hal (Nat.le_trans (Nat.le_max_right D B) hu)
    (har.trans hur.symm) (hac.trans huc.symm) (ham.trans hum.symm)).1 haacc
  have hvacc := ((image_inclusion M).2 ⟨hc,hs⟩) _
    ((exact_image M _).2 (Or.inr ⟨u,huacc,hl⟩))
  obtain ⟨w,hw⟩ := next_link_exists hl
  have hmod := link_mod_delta hl p r hum
  rw [huc,hvc] at hmod
  exact ⟨v,⟨Nat.le_trans (Nat.le_max_left D B) hv,hvr,hvc,w,hw⟩,hmod,hvacc⟩

/-- Arbitrary p>0: finite pigeonhole supplies one actual cofinal residue
    of one actual cofinal profile cell. No uniform residue assumption. -/
theorem cofinal_actual_res_exists (R : DFA K) (M : DFA J)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (p : Nat) (hp : 0<p) :
    ∃ x r, CofinalAcceptRes R M x p r := by
  obtain ⟨x,hx⟩ := actual_profile_exists R
  let P (r : Fin p) (B : Nat) := ∃ t, B≤(actualWord t).pairs.length ∧
    R.run R.start (actualWord t).pairs=x.1 ∧ (actualWord t).center=slotCenter x.2.val ∧
    (actualWord t).pairs.length%p=r.val
  have hm : ∀ r l m, l≤m → P r m → P r l := by
    intro r l m hle ha
    obtain ⟨t,ht,hq,hc',hr⟩ := ha
    exact ⟨t,Nat.le_trans hle ht,hq,hc',hr⟩
  have H : ∀ B, ∃ r∈List.finRange p, P r B := by
    intro B
    obtain ⟨t,ht,hq,hc'⟩ := hx B
    let r : Fin p := ⟨(actualWord t).pairs.length%p,Nat.mod_lt _ hp⟩
    exact ⟨r,List.mem_ofFn.mpr ⟨_,rfl⟩,t,ht,hq,hc',rfl⟩
  obtain ⟨r,_,hr⟩ := finite_cofinal_fiber (List.finRange p) P hm H
  refine ⟨x,r.val,?_⟩
  intro B
  obtain ⟨t,ht,hq,hc',hm⟩ := hr B
  exact ⟨actualWord t,⟨ht,hq,hc',_,actual_link t⟩,hm,actual_accepts_every M hc hs t⟩

/-- Exactly the missing residue lifting condition for this HC rank:
    each cofinally PHYSICAL source residue, not every abstract residue,
    must have a descending mixed exit. Denied cells need no witness. -/
def HCResidueCover (p : Nat) : Prop :=
  ∀ (x : FinalCell HCStates) (r : Nat), CofinalPhysRes hcProfile x p r →
    allowed compact (cellProject hcProjO x)=false ∨
    (∃ b, CofinalBetweenRes hcProfile fullProfile x b p r ∧ hcRankH b<hcMinRank x) ∨
    (∃ b, CofinalBetweenRes hcProfile center2Profile x b p r ∧ hcRankC b<hcMinRank x)

theorem hc_residue_cover_blocks (M : DFA J) (B p : Nat) (hp : 0<p)
    (hcover : HCResidueCover p) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M hcProfile) (hobs : TailResidueRefines hcProfile M B p) : False := by
  have H : ∀ n : Nat, ∀ x r, hcMinRank x=n → ¬ CofinalAcceptRes hcProfile M x p r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x r hx ha
      rcases hcover x r (cofinal_res_phys hcProfile M x p r ha) with hd|⟨b,hb,hr⟩|⟨b,hb,hr⟩
      · obtain ⟨a,h,c,z,rfl⟩ := hc_cell_decomp x
        rw [hc_projectO_cell] at hd
        have hn := hc_denial_from_compact a h c z hd
        obtain ⟨u,⟨hu,hq,hc',_⟩,_,hacc⟩ := ha 0
        exact Bool.false_ne_true (hn.symm.trans (long_allowed hcProfile M 0 _ hsub ⟨u,hu,hq,hc',hacc⟩))
      · obtain ⟨y,hy,he⟩ := cofinal_between_res_lift hcProfile fullProfile hcProjH hc_run_projectsH x b p r hb
        have hlt : hcMinRank y<n := by
          apply Nat.lt_of_le_of_lt (hc_min_leH y)
          rwa [hy,←hx]
        exact ih _ hlt y _ rfl (cofinal_res_advance hcProfile M B p r hc hs hobs x y ha he)
      · obtain ⟨y,hy,he⟩ := cofinal_between_res_lift hcProfile center2Profile hcProjC hc_run_projectsC x b p r hb
        have hlt : hcMinRank y<n := by
          apply Nat.lt_of_le_of_lt (hc_min_leC y)
          rwa [hy,←hx]
        exact ih _ hlt y _ rfl (cofinal_res_advance hcProfile M B p r hc hs hobs x y ha he)
  obtain ⟨x,r,ha⟩ := cofinal_actual_res_exists hcProfile M hc hs p hp
  exact H _ x r rfl ha

/-- Conditional exact arbitrary modulus obstruction, using the original
    original Closed/Safe/seed unchanged. HCResidueCover p is an extra
    arithmetic certificate obligation, NOT established here. -/
theorem no_original_hc_residue_profile {J : Nat} (M : DFA J) (B p : Nat) (hp : 0<p)
    (hcover : HCResidueCover p)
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
  have H : TailResidueRefines hcProfile M B p := by
    intro u v hu hv he hcent hr
    rw [hc_run_pack,hc_run_pack] at he
    obtain ⟨ha,hh,hz⟩ := hc_pack_injective he
    exact hobs u v hu hv ha (full_head1_residual hh) (c2_residual hz)
      (output_terminal_compact_factor ha) hcent hr
  exact hc_residue_cover_blocks M B p hp hcover hc hs hsub H

/-- A single exact unit loop supports every positive modulus residue.
    This is sufficient, not necessary: several cycle lengths can combine. -/
def MixedAllLengths (R : DFA K) (S : DFA N) (a : MixedNode K N) : Prop :=
  ∃ B, ∀ n, B≤n → ∃ xs ys, xs.length=n ∧ MixedTrace R S a xs ys

theorem mixed_unit_all_lengths (R : DFA K) (S : DFA N) (a : MixedNode K N)
    (hr : MixedReach R S a) (q o : Nat) (he : MixedArc R S a a q o) :
    MixedAllLengths R S a := by
  obtain ⟨xs,ys,ht⟩ := hr
  refine ⟨xs.length,?_⟩
  have H : ∀ k, ∃ us vs, us.length=xs.length+k ∧ MixedTrace R S a us vs := by
    intro k
    induction k with
    | zero => exact ⟨xs,ys,by simp,ht⟩
    | succ k ih =>
      obtain ⟨us,vs,hl,htr⟩ := ih
      exact ⟨us++[q],vs++[o],by simp [hl]; omega,mixed_trace_more R S htr he⟩
  intro n hn
  obtain ⟨us,vs,hln,htr⟩ := H (n-xs.length)
  exact ⟨us,vs,by omega,htr⟩

theorem mixed_all_lengths_more (R : DFA K) (S : DFA N) (a b : MixedNode K N)
    (q o : Nat) (he : MixedArc R S a b q o) (h : MixedAllLengths R S a) :
    MixedAllLengths R S b := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+1,?_⟩
  intro n hn
  obtain ⟨xs,ys,hl,ht⟩ := hB (n-1) (by omega)
  exact ⟨xs++[q],ys++[o],by simp [hl]; omega,mixed_trace_more R S ht he⟩

/-- Transport exact terminal rows along any cofinally dense length
    witness. Both output length and literal center are still original. -/
theorem mixed_all_lengths_res_terminal (R : DFA K) (S : DFA N) (a : MixedNode K N)
    (h : MixedAllLengths R S a) (z : Fin 11) (r : FinishRow)
    (hr : r∈finishRows a.1.val z.val) (hs : r.slot<11)
    (p k : Nat) (hp : 0<p) (hk : k<p) :
    CofinalBetweenRes R S (a.2.1,z) (S.run a.2.2 r.extra.toList,⟨r.slot,hs⟩) p k := by
  intro B
  obtain ⟨D,hD⟩ := h
  let n := k+p*(max B D+1)
  have hn : max B D≤n := by
    dsimp [n]
    have h := Nat.mul_le_mul_right (max B D+1) (show 1≤p by omega)
    simp only [Nat.one_mul] at h
    omega
  have hmod : n%p=k := by
    dsimp [n]
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hk]
  obtain ⟨xs,ys,hlen,htr⟩ := hD n (Nat.le_trans (Nat.le_max_right B D) hn)
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ := native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt r hr
  let u : Word := ⟨xs,slotCenter z.val⟩
  let v : Word := ⟨ys++r.extra.toList,slotCenter r.slot⟩
  obtain ⟨g,hg,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter z.val) ht)
  have hwalk : Walk (initial g) u v := by
    dsimp [u,v]
    simpa only [List.append_nil,hExtra,hCenter] using hw
  have hl : Link u v := (link_iff _ _).2 ⟨g,hg,hwalk⟩
  have hB : B≤u.pairs.length := by change B≤xs.length; rw [hlen]; omega
  refine ⟨u,v,hl,hB,Nat.le_trans hB (link_pairs_mono hl),htr.2.1,rfl,?_,rfl,?_⟩
  · change S.run S.start (ys++r.extra.toList)=_
    rw [DFA.run_append,htr.2.2]
  · change xs.length%p=k
    rw [hlen,hmod]

#print axioms link_pairs_delta
#print axioms link_pairs_mono
#print axioms link_mod_delta
#print axioms cofinal_res_phys
#print axioms cofinal_between_res_lift
#print axioms cofinal_res_advance
#print axioms cofinal_actual_res_exists
#print axioms hc_residue_cover_blocks
#print axioms no_original_hc_residue_profile
#print axioms mixed_unit_all_lengths
#print axioms mixed_all_lengths_more
#print axioms mixed_all_lengths_res_terminal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
