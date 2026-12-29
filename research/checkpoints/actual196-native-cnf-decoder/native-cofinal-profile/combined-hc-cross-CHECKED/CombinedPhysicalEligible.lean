import CombinedCrossExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

abbrev HCStates := (223*29)*145
def hcProfile : DFA HCStates := join fullProfile c2Min
def hcPack (a : Fin 223) (h : Fin 29) (c : Fin 145) : Fin HCStates := pack (pack a h) c
def hcProjH (x : Fin HCStates) : Fin (223*29) := (unpack c2Min.positive x).1
def hcProjO (x : Fin HCStates) : Fin 223 := (unpack fullHead29.positive (hcProjH x)).1
def hcProjC (x : Fin HCStates) : Fin (223*145) := pack (hcProjO x) (unpack c2Min.positive x).2

theorem hc_projH_pack (a : Fin 223) (h : Fin 29) (c : Fin 145) : hcProjH (hcPack a h c)=pack a h := by
  unfold hcProjH hcPack
  rw [unpack_pack]

theorem hc_projO_pack (a : Fin 223) (h : Fin 29) (c : Fin 145) : hcProjO (hcPack a h c)=a := by
  unfold hcProjO
  rw [hc_projH_pack,unpack_pack]

theorem hc_projC_pack (a : Fin 223) (h : Fin 29) (c : Fin 145) : hcProjC (hcPack a h c)=pack a c := by
  unfold hcProjC
  rw [hc_projO_pack]
  unfold hcPack
  rw [unpack_pack]

theorem hc_pack_unpack (x : Fin HCStates) :
    hcPack (unpack fullHead29.positive (hcProjH x)).1 (unpack fullHead29.positive (hcProjH x)).2 (unpack c2Min.positive x).2=x := by
  unfold hcPack
  rw [full_pack_unpack]
  apply Fin.ext
  change x.val/145*145+x.val%145=x.val
  have hh := Nat.div_add_mod x.val 145
  omega

theorem hc_cell_decomp (x : FinalCell HCStates) :
    ∃ a : Fin 223, ∃ h : Fin 29, ∃ c : Fin 145, ∃ z : Fin 11, x=(hcPack a h c,z) :=
  ⟨(unpack fullHead29.positive (hcProjH x.1)).1,(unpack fullHead29.positive (hcProjH x.1)).2,
   (unpack c2Min.positive x.1).2,x.2,Prod.ext (hc_pack_unpack x.1).symm rfl⟩

theorem hc_projectH_cell (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) :
    cellProject hcProjH (hcPack a h c,z)=(pack a h,z) := by
  unfold cellProject
  rw [hc_projH_pack]

theorem hc_projectC_cell (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) :
    cellProject hcProjC (hcPack a h c,z)=(pack a c,z) := by
  unfold cellProject
  rw [hc_projC_pack]

theorem hc_projectO_cell (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) :
    cellProject hcProjO (hcPack a h c,z)=(a,z) := by
  unfold cellProject
  rw [hc_projO_pack]

theorem hc_run_pack (xs : List Nat) :
    hcProfile.run hcProfile.start xs=hcPack (compact.run compact.start xs)
      (fullHead29.run fullHead29.start xs) (c2Min.run c2Min.start xs) := by
  unfold hcProfile hcPack fullProfile
  rw [join_start,join_run,join_start,join_run]

theorem hc_run_projectsH : RunProjects hcProfile fullProfile hcProjH := join_projects fullProfile c2Min

theorem hc_run_projectsO : RunProjects hcProfile compact hcProjO := by
  intro xs
  rw [hc_run_pack,hc_projO_pack]

theorem hc_run_projectsC : RunProjects hcProfile center2Profile hcProjC := by
  intro xs
  rw [hc_run_pack,hc_projC_pack]
  change pack (compact.run compact.start xs) (c2Min.run c2Min.start xs)=(join compact c2Min).run (join compact c2Min).start xs
  rw [join_start,join_run]

theorem hc_pack_injective {a a' : Fin 223} {h h' : Fin 29} {c c' : Fin 145}
    (he : hcPack a h c=hcPack a' h' c') : a=a' ∧ h=h' ∧ c=c' := by
  have he' := congrArg (unpack c2Min.positive) he
  change unpack c2Min.positive (pack (pack a h) c)=unpack c2Min.positive (pack (pack a' h') c') at he'
  rw [unpack_pack,unpack_pack] at he'
  have hh := congrArg (unpack fullHead29.positive) (congrArg Prod.fst he')
  rw [unpack_pack,unpack_pack] at hh
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh,congrArg Prod.snd he'⟩

/-- Computable cross-filtered old fiber, using previously checked old-H
    and old-C fibers plus the new 14-class exact cross invariant. -/
def hcFiber (a : Fin 223) : List (Fin 29 × Fin 145) :=
  (fullFiber a).flatMap (fun h => ((center2Fiber a).filter (crossAllowed (crossClassMap h))).map (fun c => (h,c)))

theorem hc_fiber_mem (a : Fin 223) (h : Fin 29) (c : Fin 145) :
    (h,c)∈hcFiber a ↔ h∈fullFiber a ∧ c∈center2Fiber a ∧ crossAllowed (crossClassMap h) c=true := by
  simp only [hcFiber,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨h',hh,c',⟨hc,hm⟩,he⟩
    have heh : h'=h := congrArg Prod.fst he
    have hec : c'=c := congrArg Prod.snd he
    subst h'; subst c'
    exact ⟨hh,hc,hm⟩
  · rintro ⟨hh,hc,hm⟩
    exact ⟨h,hh,c,⟨hc,hm⟩,rfl⟩

theorem hc_fiber_reached (xs : List Nat) :
    (fullHead29.run fullHead29.start xs,c2Min.run c2Min.start xs)∈hcFiber (compact.run compact.start xs) :=
  (hc_fiber_mem _ _ _).2 ⟨full_fiber_reached xs,center2_fiber_reached xs,cross_allowed_reached xs⟩

def hcHeadOneOnly : List (Fin 29) := [6,7,9]
def hcCenterOneOnly : List (Fin 145) := [4,5,7]

theorem hc_head_targets_from_nonstart : ∀ (a : Fin 29) (q : Fin 19), a≠0 →
    fullHead29.step a q.val∈hcHeadOneOnly → q.val=9 := by decide +kernel

theorem hc_center_nine_not_special : ∀ (c : Fin 145), c2Min.step c 9∉hcCenterOneOnly := by decide +kernel

theorem hc_not_special_long (xs : List Nat) (hL : 2≤xs.length) (hxs : ∀ q∈xs, q<19) :
    ¬ (fullHead29.run fullHead29.start xs∈hcHeadOneOnly ∧ c2Min.run c2Min.start xs∈hcCenterOneOnly) := by
  obtain ⟨pre,q,rfl⟩ := exists_append_last xs (by intro h; rw [h] at hL; simp at hL)
  have hp : 0<pre.length := by simp at hL; omega
  have hq : q<19 := hxs q (by simp)
  have hpre : ∀ r∈pre, r<19 := fun r hr => hxs r (by simp [hr])
  have h0 := full_head_nonempty_run pre hp hpre
  rw [DFA.run_append,DFA.run_append]
  change ¬ (fullHead29.step (fullHead29.run fullHead29.start pre) q∈hcHeadOneOnly ∧ c2Min.step (c2Min.run c2Min.start pre) q∈hcCenterOneOnly)
  rintro ⟨ha,hc⟩
  have h9 := hc_head_targets_from_nonstart _ ⟨q,hq⟩ h0 ha
  change q=9 at h9
  rw [h9] at hc
  exact hc_center_nine_not_special _ hc

/-- The extra one-step-only pair exclusions are exact for every long
    physically linked word, including the cross-fiber extra triple. -/
def HCEligible (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) : Prop :=
  (h,c)∈hcFiber a ∧ ¬ exceptional a ∧ (a,h)∉fullTransientPairs ∧
  ¬ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly) ∧
  fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[]
instance decHCEligible (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) : Decidable (HCEligible a h c z) :=
  inferInstanceAs (Decidable ((h,c)∈hcFiber a ∧ ¬ exceptional a ∧ (a,h)∉fullTransientPairs ∧ ¬ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly) ∧ fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[]))

/-- Cofinal physical eligibility projects along any exact prefix run map. -/
theorem hc_physical_project {K N : Nat} (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (hproj : RunProjects R S f) (x : FinalCell K) (hp : CofinalPhysical R x) :
    CofinalPhysical S (cellProject f x) := by
  intro B
  obtain ⟨u,v,hl,hu,hs,hc⟩ := hp B
  refine ⟨u,v,hl,hu,?_,hc⟩
  rw [←hproj u.pairs,hs]
  rfl

theorem hc_physical_eligible (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (hp : CofinalPhysical hcProfile (hcPack a h c,z)) : HCEligible a h c z := by
  have hH := hc_physical_project hcProfile fullProfile hcProjH hc_run_projectsH _ hp
  rw [hc_projectH_cell] at hH
  have hC := hc_physical_project hcProfile center2Profile hcProjC hc_run_projectsC _ hp
  rw [hc_projectC_cell] at hC
  have heH := full_physical_eligible a h z hH
  have heC := center2_physical_eligible a c z hC
  obtain ⟨u,v,hl,hu,hstate,hcenter⟩ := hp 2
  rw [hc_run_pack] at hstate
  obtain ⟨ha,hh,hc⟩ := hc_pack_injective hstate
  have hf := hc_fiber_reached u.pairs
  rw [ha,hh,hc] at hf
  have hn := hc_not_special_long u.pairs hu (link_source_alphabet hl)
  rw [hh,hc] at hn
  exact ⟨hf,heC.2.1,heH.2.1,hn,heH.2.2,heC.2.2⟩

#print axioms hc_projH_pack
#print axioms hc_projO_pack
#print axioms hc_projC_pack
#print axioms hc_pack_unpack
#print axioms hc_cell_decomp
#print axioms hc_projectH_cell
#print axioms hc_projectC_cell
#print axioms hc_projectO_cell
#print axioms hc_run_pack
#print axioms hc_run_projectsH
#print axioms hc_run_projectsO
#print axioms hc_run_projectsC
#print axioms hc_pack_injective
#print axioms hc_fiber_mem
#print axioms hc_fiber_reached
#print axioms hc_head_targets_from_nonstart
#print axioms hc_center_nine_not_special
#print axioms hc_not_special_long
#print axioms hc_physical_project
#print axioms hc_physical_eligible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
