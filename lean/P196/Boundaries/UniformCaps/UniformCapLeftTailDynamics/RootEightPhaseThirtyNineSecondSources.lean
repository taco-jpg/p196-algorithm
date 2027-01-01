import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! Actual phase39 second-cell restrictions from complete later words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSixSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyNineSecondSources

private theorem phase39_second_scalar_restriction
    (p t x r y u z v k : Nat)
    (hp : p≤9) (ht : t≤1) (hr : r≤1) (hu : u≤1) (hv : v≤1)
    (hpout : (p+t)/10=0)
    (hx : x=(p+1)%10+(p+t)%10)
    (hy : y=x%10+2+(x+r)/10)
    (hyout : (y+u)/10=0)
    (hz : z=(y+1)%10+(y+u)%10)
    (hk : k=z%10+1+(z+v)/10)
    (hkbound : k≤7) :
    p=0 ∨ p=1 ∨ p=2 ∨ p=5 ∨ p=6 := by
  by_cases hgood : p=0 ∨ p=1 ∨ p=2 ∨ p=5 ∨ p=6
  · exact hgood
  · have hbad : p=3 ∨ p=4 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
    have htbit : t=0 ∨ t=1 := by omega
    have hrbit : r=0 ∨ r=1 := by omega
    have hubit : u=0 ∨ u=1 := by omega
    have hvbit : v=0 ∨ v=1 := by omega
    rcases hbad with rfl|rfl|rfl|rfl|rfl <;>
      rcases htbit with rfl|rfl <;>
      rcases hrbit with rfl|rfl <;>
      rcases hubit with rfl|rfl <;>
      rcases hvbit with rfl|rfl <;>
      subst x <;> subst y <;> subst z <;> subst k <;>
      simp_all [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    all_goals
      first
      | decide
      | omega

private theorem phase39_two_next_port_scalar
    (t x r y u z v k : Nat)
    (ht : t≤1) (hr : r≤1) (hu : u≤1) (hv : v≤1)
    (hx : x=(2+1)%10+(2+t)%10)
    (hy : y=x%10+2+(x+r)/10)
    (hz : z=(y+1)%10+(y+u)%10)
    (hk : k=z%10+1+(z+v)/10) (hkbound : k≤7) :
    t=0 := by
  by_cases ht0 : t=0
  · exact ht0
  · have ht1 : t=1 := by omega
    subst t
    have hrbit : r=0 ∨ r=1 := by omega
    have hubit : u=0 ∨ u=1 := by omega
    have hvbit : v=0 ∨ v=1 := by omega
    rcases hrbit with rfl|rfl <;>
      rcases hubit with rfl|rfl <;>
      rcases hvbit with rfl|rfl <;>
      subst x <;> subst y <;> subst z <;> subst k <;>
      simp_all [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase40_second_cell (a b : Nat) (A : List Nat) :
    (phase40Prefix (a::b::A)).tail.headD 0=
      (b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 1)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 1
  unfold phase40Prefix
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem phase42_second_cell (a b : Nat) (A : List Nat) :
    (phase42Prefix (a::b::A)).tail.headD 0=
      (b+a/10)%10+(a+exitCarry (b::A).reverse 0)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 0
  unfold phase42Prefix
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons,Nat.add_zero]

/-- Both terminal equations retain the same actual D,Y,F,K words. -/
theorem phase40_phase42_same_word_sources
    (W D Y F K : List Nat)
    (hW : bounded W) (hD : bounded D)
    (hY : bounded Y) (hF : bounded F)
    (hWr : exitCarry W.reverse 1=0)
    (hYr : exitCarry Y.reverse 1=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned (11::W) 0 1)
    (hmap40 : phase40Prefix D=(10::Y)++[10])
    (hFword : F=N152CarrySeparation.NeutralRunInverse.aligned (10::Y) 1 1)
    (hmap42 : phase42Prefix F=(6::K)++[4])
    (hKne : K≠[]) (hKb : K.headD 0≤7) :
    (W.headD 0=0 ∨ W.headD 0=1 ∨ W.headD 0=2 ∨
      W.headD 0=5 ∨ W.headD 0=6) ∧
      (W.headD 0=2 → exitCarry W.tail.reverse 1=0) := by
  cases W with
  | nil => exact ⟨Or.inl rfl,by decide⟩
  | cons p A =>
    have hA : bounded A := by
      intro a ha
      exact hW a (List.mem_cons_of_mem p ha)
    let t := exitCarry A.reverse 1
    have ht : t≤1 := exit_bound A.reverse 1 (by decide)
      (by simpa [bounded] using hA)
    have hpout : (p+t)/10=0 := by
      simpa only [t,List.reverse_cons,exit_append,exitCarry] using hWr
    have hp : p≤9 := by omega
    let x := (p+1)%10+(p+t)%10
    let B := N152CarrySeparation.NeutralRunInverse.aligned A ((p+1)/10) 1
    have hWal : N152CarrySeparation.NeutralRunInverse.aligned (p::A) 1 1=x::B := by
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
      (by simpa [bounded] using hB)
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
      have hh40 := congrArg (fun X : List Nat => X.tail.headD 0) hmap40
      simp only [hDwhole,phase40_second_cell,List.cons_append,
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
        (by simpa [bounded] using hC)
      have hyout : (y+u)/10=0 := by
        simpa only [u,List.reverse_cons,exit_append,exitCarry] using hYr
      let z := (y+1)%10+(y+u)%10
      let N := N152CarrySeparation.NeutralRunInverse.aligned C ((y+1)/10) 1
      have hYal : N152CarrySeparation.NeutralRunInverse.aligned (y::C) 1 1=z::N := by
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
        (by simpa [bounded] using hN)
      have hzv : (z+v)/10≤1 := by
        have hh := exit_bound (z::N).reverse 0 (by decide)
          (fun a ha => hzN a (List.mem_reverse.mp ha))
        simpa only [v,List.reverse_cons,exit_append,exitCarry] using hh
      have hmod1 : (1+(z+v)/10)%10=1+(z+v)/10 :=
        Nat.mod_eq_of_lt (by omega)
      cases K with
      | nil => exact False.elim (hKne rfl)
      | cons k T =>
        have hh42 := congrArg (fun X : List Nat => X.tail.headD 0) hmap42
        simp only [hFwhole,phase42_second_cell,List.cons_append,
          List.tail_cons,List.headD_cons,Nat.reduceDiv,Nat.add_zero,
          List.reverse_cons,exit_append,exitCarry] at hh42
        change z%10+(1+(z+v)/10)%10=k at hh42
        rw [hmod1] at hh42
        have hk : k=z%10+1+(z+v)/10 := by
          simpa only [Nat.add_assoc] using hh42.symm
        have hallowed := phase39_second_scalar_restriction p t x r y u z v k
          hp ht hr hu hv hpout rfl hy hyout rfl hk hKb
        refine ⟨hallowed,?_⟩
        intro hp2
        change p=2 at hp2
        have hx2 : x=(2+1)%10+(2+t)%10 := by
          change (p+1)%10+(p+t)%10=(2+1)%10+(2+t)%10
          rw [hp2]
        exact phase39_two_next_port_scalar t x r y u z v k ht hr hu hv hx2 hy rfl hk hKb

private theorem six_late_row (w a k d qd x f y qy : Nat)
    (hrows : TwelveLateRows w a k d qd x f y qy) (hw6 : w=6) :
    a=11 ∧ k=0 ∧ x=10 ∧ f=0 := by
  rcases hrows with
    ⟨_,ha,hk,_,_,hx,hf,_,_⟩|⟨hw,_⟩|⟨hw,_⟩|⟨hw,_⟩
  · exact ⟨ha,hk,hx,hf⟩
  · exact False.elim ((by decide : (6:Nat)≠7) (hw6.symm.trans hw))
  · exact False.elim ((by decide : (6:Nat)≠8) (hw6.symm.trans hw))
  · exact False.elim ((by decide : (6:Nat)≠9) (hw6.symm.trans hw))

private theorem word_of_nonzero_head (A : List Nat) (a : Nat)
    (ha : A.headD 0=a) (hne : a≠0) : A=a::A.tail := by
  cases A with
  | nil => exact False.elim (hne ha.symm)
  | cons b B =>
    have hb : b=a := ha
    simpa only [List.tail_cons,hb]

/-- All eleven coupled predicates 和 the full phase43 source are retained. -/
theorem returning_phase37_six_phase39_second_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      ((Q 39).tail.headD 0=0 ∨ (Q 39).tail.headD 0=1 ∨
       (Q 39).tail.headD 0=2 ∨ (Q 39).tail.headD 0=5 ∨
       (Q 39).tail.headD 0=6) ∧
      ((Q 39).tail.headD 0=2 → exitCarry (Q 39).tail.tail.reverse 1=0) := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  have h43all := returning_phase33_twelve_phase43_sources Q h hkeep.1
  have h43 : FortyThreeSixSourceTrace Q := h43all.2.2.2.2.2.2
  have h43Saved := h43
  have hlate : TwelveLateTrace Q := hkeep.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,hrows,_,_,_,_,h43word,_⟩ := hlate
  have hrow := six_late_row ((Q 37).tail.headD 0) ((Q 39).headD 0)
    (exitCarry (Q 39).tail.reverse 1) ((Q 40).headD 0)
    (exitCarry (Q 40).reverse 1) ((Q 41).headD 0)
    (exitCarry (Q 41).tail.reverse 1) ((Q 42).headD 0)
    (exitCarry (Q 42).reverse 0) hrows hsix
  have h39word := word_of_nonzero_head (Q 39) 11 hrow.1 (by decide)
  have h41word := word_of_nonzero_head (Q 41) 10 hrow.2.2.1 (by decide)
  have h3740 := hkeep.2.2.1
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLdef,hL,
    h39,hLf,hLr,h40word,hrest⟩ := h3740
  have hb39 : bounded (Q 39) := by simpa only [h39] using hL
  have hDword : Q 40=N152CarrySeparation.NeutralRunInverse.aligned
      (11::(Q 39).tail) 0 1 := by
    exact h40word.trans (congrArg
      (fun X : List Nat => N152CarrySeparation.NeutralRunInverse.aligned X 0 1)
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
  have hFword : Q 42=N152CarrySeparation.NeutralRunInverse.aligned
      (10::(Q 41).tail) 1 1 := by
    exact h42word.trans (congrArg
      (fun X : List Nat => N152CarrySeparation.NeutralRunInverse.aligned X 1 1) h41word)
  have hm42 : phase42Prefix (Q 42)=(6::(Q 43).tail)++[4] := by
    exact hmap42.trans (congrArg (fun X : List Nat => X++[4]) h43word)
  have hnew := phase40_phase42_same_word_sources
    (Q 39).tail (Q 40) (Q 41).tail (Q 42) (Q 43).tail
    hW hb40 hY hb42 hrow.2.1 hrow.2.2.2 hDword hm40 hFword hm42 hKne hKb
  exact ⟨hkeep,h43Saved,hnew⟩

#print axioms phase40_phase42_same_word_sources
#print axioms returning_phase37_six_phase39_second_sources
end PhaseThirtyNineSecondSources
end UniformCapLeftTailDynamics
