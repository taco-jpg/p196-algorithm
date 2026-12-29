import HC28ActualGrowthFiber
import HC28BareCenterCoverage
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Exact original arithmetic: positive folded-pair growth implies
    overflow, whose new outer coefficient is q(0)%10+1. Thus every
    true actual growth target has head 1..10. -/
theorem actual_growth_target_head_small (t : Nat)
    (hg : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length) :
    ∃ a : Nat, ∃ xs : List Nat, (actualWord (t+1)).pairs=a::xs ∧ 0<a ∧ a≤10 := by
  obtain ⟨L,q,ha,hu,hv⟩ := actual_link t
  have hnonzero : carry q L≠0 := by
    intro hzero
    have hsame : (foldPrefix (nextWidth q L) (nextColumns q L)).pairs.length=
        (foldPrefix L q).pairs.length := by simp [foldPrefix,nextWidth,hzero]
    rw [hu,hv] at hsame
    omega
  have hc : carry q L=1 := by
    have hb := carry_bounded q L ha.2.2.1 L (by omega)
    omega
  have he := next_column_overflow_outer q L ha.1 hc
  have hf : carry q 1=q 0/10 := by simp [carry]
  rw [hf] at he
  have hmod := Nat.mod_lt (q 0) (by decide : 0<10)
  have hdiv := Nat.mod_add_div (q 0) 10
  have hpos : 0<nextColumns q L 0 := by omega
  have hub : nextColumns q L 0≤10 := by omega
  have hlen : 0<(foldPrefix (nextWidth q L) (nextColumns q L)).pairs.length := by
    rw [hv]
    omega
  cases hp : (foldPrefix (nextWidth q L) (nextColumns q L)).pairs with
  | nil => simp [hp] at hlen
  | cons a xs =>
    have hget : ((foldPrefix (nextWidth q L) (nextColumns q L)).pairs)[0]'hlen=a := by simp [hp]
    have heq : ((foldPrefix (nextWidth q L) (nextColumns q L)).pairs)[0]'hlen=nextColumns q L 0 := by
      change (List.ofFn (fun i : Fin ((nextWidth q L)/2) => nextColumns q L i.val))[0]'hlen=_
      rw [List.getElem_ofFn]
    have hh := hget.symm.trans heq
    exact ⟨a,xs,hv ▸ hp,by omega,by omega⟩

/-- Every possible actual growth head as a bare even singleton is
    genuinely rejected, independently of N. The low heads are
    immediate BadWord; the exceptional head10 has one true step. -/
theorem singleton_growth_head_rejected (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (a : Nat) (ha : 0<a) (h10 : a≤10) :
    ¬M.accepts ⟨[a],none⟩ := by
  by_cases h9 : a≤9
  · have hchecked : ∀ i : Fin 10, 0<i.val →
        Ready ⟨[i.val],none⟩ ∧ FiniteBad ⟨[i.val],none⟩ := by decide +kernel
    obtain ⟨hr,hb⟩ := hchecked ⟨a,by omega⟩ ha
    exact ready_bad_rejected M hsafe hr hb
  · have he : a=10 := by omega
    subst a
    have hr : Ready (⟨[10],none⟩ : Word) := by decide +kernel
    have hl : Link ⟨[10],none⟩ ⟨[1],some 2⟩ :=
      ⟨width ⟨[10],none⟩,columns ⟨[10],none⟩,ready_admissible hr,ready_fold hr,by decide +kernel⟩
    have hp : LiteralBadPath ⟨[10],none⟩ :=
      LiteralBadPath.more hl (LiteralBadPath.stop (by decide +kernel) (by decide +kernel))
    exact literalBadPath_rejected M hc hsafe hs hp

/-- Genuine actual first-prefix state versus actual full target
    state, distinguished by original absent-center terminal label. -/
theorem actual_growth_head_state_disjoint (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) (t : Nat)
    (hg : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length) :
    ∃ a : Nat, ∃ xs : List Nat, (actualWord (t+1)).pairs=a::xs ∧ 0<a ∧ a≤10 ∧
      M.final (M.step M.start a) none=false ∧
      M.final (M.run M.start (actualWord (t+1)).pairs) none=true ∧
      M.step M.start a≠M.run M.start (actualWord (t+1)).pairs := by
  obtain ⟨a,xs,hhead,hpos,ha⟩ := actual_growth_target_head_small t hg
  have hcen := actual_growth_target_none t hg
  have hacc := actual_accepts_every M hc hs (t+1)
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at hacc
  rw [hcen] at hacc
  have hr : M.final (M.step M.start a) none=false := by
    cases he : M.final (M.step M.start a) none
    · rfl
    · exact False.elim (singleton_growth_head_rejected M hc hsafe hs a hpos ha he)
  exact ⟨a,xs,hhead,hpos,ha,hr,hacc,fun he => by rw [he,hacc] at hr; contradiction⟩

abbrev GrowthHeadIndex (J : Nat) := Fin 11 × Fin J

/-- Fixed head and full-word state on an actual growth target.
    The first-prefix width is one, while the full target width is
    cofinal; no unbounded-prefix claim is made. -/
def ActualGrowthHeadFiber (M : DFA J) (i : GrowthHeadIndex J) (B : Nat) : Prop :=
  ∃ t : Nat, ∃ xs : List Nat,
    B≤(actualWord t).pairs.length ∧
    (actualWord (t+1)).pairs.length=(actualWord t).pairs.length+1 ∧
    (actualWord (t+1)).center=none ∧
    (actualWord (t+1)).pairs=i.1.val::xs ∧ 0<i.1.val ∧
    M.run M.start (actualWord (t+1)).pairs=i.2

theorem actualGrowthHeadFiber_mono (M : DFA J) (i : GrowthHeadIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualGrowthHeadFiber M i C) : ActualGrowthHeadFiber M i B := by
  obtain ⟨t,xs,hC,hrest⟩ := h
  exact ⟨t,xs,Nat.le_trans hBC hC,hrest⟩

/-- Fixed pair of DISTINCT cofinal actual state classes: the first
    literal coefficient prefix on growth targets, and the complete
    actual even growth-target word. Their final none labels differ.
    The full state is also outside the entire t28 block orbit. -/
theorem original_cofinal_growth_head_distinct (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : GrowthHeadIndex J, (∀ B, ActualGrowthHeadFiber M i B) ∧
      M.final (M.step M.start i.1.val) none=false ∧
      M.final i.2 none=true ∧ M.step M.start i.1.val≠i.2 ∧
      ¬gc28BlockOrbit M i.2 := by
  let L := (List.finRange 11).flatMap (fun a => (List.finRange J).map (fun s => (a,s)))
  have hH : ∀ B, ∃ i∈L, ActualGrowthHeadFiber M i B := by
    intro B
    obtain ⟨T,hT⟩ := actual_long_pairs B
    obtain ⟨t,ht,hg⟩ := actual_pair_growth_after T
    obtain ⟨a,xs,hhead,hpos,hsmall⟩ := actual_growth_target_head_small t hg
    obtain ⟨hd,_,hcen⟩ := actual_growth_exact t hg
    have hB := Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T t ht)
    let i : GrowthHeadIndex J := (⟨a,by omega⟩,M.run M.start (actualWord (t+1)).pairs)
    refine ⟨i,?_,t,xs,hB,hd,hcen,hhead,hpos,rfl⟩
    exact List.mem_flatMap.mpr ⟨i.1,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_map.mpr ⟨i.2,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber L (ActualGrowthHeadFiber M) (actualGrowthHeadFiber_mono M) hH
  obtain ⟨t,xs,_,hg,hcen,hhead,hpos,hq⟩ := hi 0
  have hsmall : i.1.val≤10 := by have := i.1.isLt; omega
  have hr : M.final (M.step M.start i.1.val) none=false := by
    cases he : M.final (M.step M.start i.1.val) none
    · rfl
    · exact False.elim (singleton_growth_head_rejected M hc hsafe hs i.1.val hpos hsmall he)
  have ha := actual_accepts_every M hc hs (t+1)
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at ha
  rw [hcen,hq] at ha
  have hout : ¬gc28BlockOrbit M i.2 := by rw [←hq]; exact gc28Actual_even_outside M hc hsafe hs (t+1) hcen
  exact ⟨i,hi,hr,ha,fun he => by rw [he,ha] at hr; contradiction,hout⟩

/-- Sharpened genuine growth-edge interaction: if the fixed source
    state on the cofinal actual growth fiber is in the t28 block
    orbit, its literal center must be 8 or18 and it is distinct
    from the fixed target state. No unproved source membership. -/
theorem original_cofinal_growth_orbit_center_constraint (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : GrowthFiberIndex J,
      (∀ B, ActualGrowthFiber M i B) ∧
      ¬gc28BlockOrbit M i.2.1 ∧
      (gc28BlockOrbit M i.1 → (i.2.2.val=5 ∨ i.2.2.val=10) ∧ i.1≠i.2.1) := by
  obtain ⟨i,hi,_,hsource,_,houtside,hdist⟩ := original_cofinal_growth_fiber_constraints M hc hsafe hs
  exact ⟨i,hi,houtside,fun hmem => ⟨gc28BlockOrbit_center_only8or18 M hc hsafe hs hmem i.2.2 hsource,hdist hmem⟩⟩

#print axioms actual_growth_target_head_small
#print axioms singleton_growth_head_rejected
#print axioms actual_growth_head_state_disjoint
#print axioms ActualGrowthHeadFiber
#print axioms actualGrowthHeadFiber_mono
#print axioms original_cofinal_growth_head_distinct
#print axioms original_cofinal_growth_orbit_center_constraint
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
