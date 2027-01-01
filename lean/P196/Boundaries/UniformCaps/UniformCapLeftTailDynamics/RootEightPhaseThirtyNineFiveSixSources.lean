import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
import Lean.PrivateName

/-! Correlate the actual Q39 second cell5/6 with the same Q41/Q43 cells
and following carries, keeping the complete accepted source traces. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources PhaseThirtyNineSecondSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyNineFiveSixSources

macro "ffba_five_six_phase40_second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
    `UniformCapLeftTailDynamics.PhaseThirtyNineSecondSources.phase40_second_cell))
macro "ffba_five_six_phase42_second" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
    `UniformCapLeftTailDynamics.PhaseThirtyNineSecondSources.phase42_second_cell))
macro "ffba_five_six_late_row" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
    `UniformCapLeftTailDynamics.PhaseThirtyNineSecondSources.six_late_row))
macro "ffba_five_six_word_of_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources
    `UniformCapLeftTailDynamics.PhaseThirtyNineSecondSources.word_of_nonzero_head))

abbrev FiveSixSecondRows (p t y u k : Nat) : Prop :=
  (p=5 ∧ t=0 ∧ y=4 ∧ u=1 ∧ k=2) ∨
  (p=5 ∧ t=1 ∧ y=5 ∧ u=0 ∧ k=3) ∨
  (p=5 ∧ t=1 ∧ y=5 ∧ u=1 ∧ k=4) ∨
  (p=6 ∧ t=0 ∧ y=6 ∧ u=0 ∧ k=5) ∨
  (p=6 ∧ t=0 ∧ y=6 ∧ u=1 ∧ k=6) ∨
  (p=6 ∧ t=1 ∧ y=7 ∧ u=0 ∧ k=7)

private theorem five_six_second_scalar
    (p t x r y u z v k : Nat)
    (hp : p=5 ∨ p=6) (ht : t≤1) (hr : r≤1) (hu : u≤1) (hv : v≤1)
    (hx : x=(p+1)%10+(p+t)%10)
    (hy : y=x%10+2+(x+r)/10)
    (hz : z=(y+1)%10+(y+u)%10)
    (hk : k=z%10+1+(z+v)/10) (hkbound : k≤7) :
    FiveSixSecondRows p t y u k := by
  have htbit : t=0 ∨ t=1 := by omega
  have hrbit : r=0 ∨ r=1 := by omega
  have hubit : u=0 ∨ u=1 := by omega
  have hvbit : v=0 ∨ v=1 := by omega
  rcases hp with rfl|rfl <;>
    rcases htbit with rfl|rfl <;>
    rcases hrbit with rfl|rfl <;>
    rcases hubit with rfl|rfl <;>
    rcases hvbit with rfl|rfl <;>
    subst x <;> subst y <;> subst z <;> subst k <;>
    simp_all [FiveSixSecondRows,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- The same terminal10/4 producers determine all six rows. The previous
allowed-cell theorem is reused physically; its restriction is not reproved. -/
theorem phase40_phase42_five_six_rows
    (W D Y F K : List Nat)
    (hW : bounded W) (hD : bounded D) (hY : bounded Y) (hF : bounded F)
    (hWr : exitCarry W.reverse 1=0) (hYr : exitCarry Y.reverse 1=0)
    (hDword : D=aligned (11::W) 0 1)
    (hmap40 : phase40Prefix D=(10::Y)++[10])
    (hFword : F=aligned (10::Y) 1 1)
    (hmap42 : phase42Prefix F=(6::K)++[4])
    (hKne : K≠[]) (hKb : K.headD 0≤7)
    (hp : W.headD 0=5 ∨ W.headD 0=6) :
    FiveSixSecondRows (W.headD 0) (exitCarry W.tail.reverse 1)
      (Y.headD 0) (exitCarry Y.tail.reverse 1) (K.headD 0) := by
  cases W with
  | nil =>
    have hbad : (0:Nat)=5 ∨ (0:Nat)=6 := hp
    exact False.elim ((by decide : ¬((0:Nat)=5 ∨ (0:Nat)=6)) hbad)
  | cons p A =>
    have hA : bounded A := by
      intro a ha
      exact hW a (List.mem_cons_of_mem p ha)
    let t := exitCarry A.reverse 1
    have ht : t≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    let x := (p+1)%10+(p+t)%10
    let B := aligned A ((p+1)/10) 1
    have hWal : aligned (p::A) 1 1=x::B := by
      simpa only [x,B,t] using aligned_cons p A 1 1
    have hDwhole : D=2::x::B := by
      simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,hWr,
        Nat.reduceAdd,hWal] using hDword.trans (aligned_cons 11 (p::A) 0 1)
    have hB : bounded B := by
      intro a ha
      apply hD a
      rw [hDwhole]
      exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem x ha)
    have hxB : bounded (x::B) := by
      intro a ha
      apply hD a
      rw [hDwhole]
      exact List.mem_cons_of_mem 2 ha
    let r := exitCarry B.reverse 1
    have hr : r≤1 := exit_bound B.reverse 1 (by decide)
      (fun a ha => hB a (List.mem_reverse.mp ha))
    have hxr : (x+r)/10≤1 := by
      have hh := exit_bound (x::B).reverse 1 (by decide)
        (fun a ha => hxB a (List.mem_reverse.mp ha))
      simpa only [r,List.reverse_cons,exit_append,exitCarry] using hh
    have hmod2 : (2+(x+r)/10)%10=2+(x+r)/10 :=
      Nat.mod_eq_of_lt (by omega)
    cases Y with
    | nil =>
      have hz : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hYr
      exact False.elim ((by decide : (1:Nat)≠0) hz)
    | cons y C =>
      have h40second := ffba_five_six_phase40_second 2 x B
      have hh40 := congrArg (fun X : List Nat => X.tail.headD 0) hmap40
      simp only [hDwhole,h40second,List.cons_append,
        List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
        Nat.add_zero,List.reverse_cons,exit_append,exitCarry] at hh40
      change x%10+(2+(x+r)/10)%10=y at hh40
      rw [hmod2] at hh40
      have hy : y=x%10+2+(x+r)/10 := by
        simpa only [Nat.add_assoc] using hh40.symm
      have hC : bounded C := by
        intro a ha
        exact hY a (List.mem_cons_of_mem y ha)
      let u := exitCarry C.reverse 1
      have hu : u≤1 := exit_bound C.reverse 1 (by decide)
        (fun a ha => hC a (List.mem_reverse.mp ha))
      let z := (y+1)%10+(y+u)%10
      let N := aligned C ((y+1)/10) 1
      have hYal : aligned (y::C) 1 1=z::N := by
        simpa only [z,N,u] using aligned_cons y C 1 1
      have hFwhole : F=1::z::N := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hYr,
          Nat.add_zero,hYal] using hFword.trans (aligned_cons 10 (y::C) 1 1)
      have hN : bounded N := by
        intro a ha
        apply hF a
        rw [hFwhole]
        exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem z ha)
      have hzN : bounded (z::N) := by
        intro a ha
        apply hF a
        rw [hFwhole]
        exact List.mem_cons_of_mem 1 ha
      let v := exitCarry N.reverse 0
      have hv : v≤1 := exit_bound N.reverse 0 (by decide)
        (fun a ha => hN a (List.mem_reverse.mp ha))
      have hzv : (z+v)/10≤1 := by
        have hh := exit_bound (z::N).reverse 0 (by decide)
          (fun a ha => hzN a (List.mem_reverse.mp ha))
        simpa only [v,List.reverse_cons,exit_append,exitCarry] using hh
      have hmod1 : (1+(z+v)/10)%10=1+(z+v)/10 :=
        Nat.mod_eq_of_lt (by omega)
      cases K with
      | nil => exact False.elim (hKne rfl)
      | cons k T =>
        have h42second := ffba_five_six_phase42_second 1 z N
        have hh42 := congrArg (fun X : List Nat => X.tail.headD 0) hmap42
        simp only [hFwhole,h42second,List.cons_append,
          List.tail_cons,List.headD_cons,Nat.reduceDiv,Nat.add_zero,
          List.reverse_cons,exit_append,exitCarry] at hh42
        change z%10+(1+(z+v)/10)%10=k at hh42
        rw [hmod1] at hh42
        have hk : k=z%10+1+(z+v)/10 := by
          simpa only [Nat.add_assoc] using hh42.symm
        exact five_six_second_scalar p t x r y u z v k hp ht hr hu hv rfl hy rfl hk hKb

/-- Head12CompleteTrace and the entire same-K phase43 source remain
available together with the new actual-cell correlation. -/
theorem returning_phase39_five_six_second_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) := by
  have hprior := returning_phase37_six_phase39_second_sources Q h hsix
  have hkeep := hprior.1
  have h43 := hprior.2.1
  have h43Saved := h43
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hrows,_,_,_,_,h43word,_⟩ := hlate
  have hrow := ffba_five_six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hrows hsix
  have h39word := ffba_five_six_word_of_head (Q 39) 11 hrow.1 (by decide)
  have h41word := ffba_five_six_word_of_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h3740 := hkeep.2.2.1
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLdef,hL,
    h39,hLf,hLr,h40word,hrest⟩ := h3740
  have hb39 : bounded (Q 39) := by simpa only [h39] using hL
  have hDword : Q 40=aligned (11::(Q 39).tail) 0 1 := by
    exact h40word.trans (congrArg (fun X : List Nat => aligned X 0 1)
      (h39.symm.trans h39word))
  have h40 := hkeep.2.2.2.1
  obtain ⟨hb40,hb41,hmap40,hrest40⟩ := h40
  have h4145 := hkeep.2.2.2.2.1
  obtain ⟨hEdges,U,hb42,hb43,hb44,hb45,h41f,h42word,hmap42,hrest42⟩ := h4145
  have hW : bounded (Q 39).tail := by
    intro a ha
    apply hb39 a
    rw [h39word]
    exact List.mem_cons_of_mem 11 ha
  have hY : bounded (Q 41).tail := by
    intro a ha
    apply hb41 a
    rw [h41word]
    exact List.mem_cons_of_mem 10 ha
  obtain ⟨hKf,U45,h45word,hU45,hU45ne,hU45r,hsource⟩ := h43
  obtain ⟨k,A,hKword,hA,hk7,hsourceRest⟩ := hsource
  have hKne : (Q 43).tail≠[] := by
    intro hn
    have hbad : (k::A)=[] := hKword.symm.trans hn
    cases hbad
  have hKb : (Q 43).tail.headD 0≤7 := by
    simpa only [hKword,List.headD_cons] using hk7
  have hm40 : phase40Prefix (Q 40)=(10::(Q 41).tail)++[10] := by
    exact hmap40.trans (congrArg (fun X : List Nat => X++[10]) h41word)
  have hFword : Q 42=aligned (10::(Q 41).tail) 1 1 := by
    exact h42word.trans (congrArg (fun X : List Nat => aligned X 1 1) h41word)
  have hm42 : phase42Prefix (Q 42)=(6::(Q 43).tail)++[4] := by
    exact hmap42.trans (congrArg (fun X : List Nat => X++[4]) h43word)
  have hnew := phase40_phase42_five_six_rows
    (Q 39).tail (Q 40) (Q 41).tail (Q 42) (Q 43).tail
    hW hb40 hY hb42 hrow.2.1 hrow.2.2.2 hDword hm40 hFword hm42 hKne hKb hp
  exact ⟨hkeep,h43Saved,hnew⟩

#print axioms phase40_phase42_five_six_rows
#print axioms returning_phase39_five_six_second_sources
end PhaseThirtyNineFiveSixSources
end UniformCapLeftTailDynamics
