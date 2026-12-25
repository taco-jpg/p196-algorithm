import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
import Lean.PrivateName

/-! The remaining head6/second14 early branch has one more forced cell.
All rows, tail guards and reverse inlets belong to the same original family. -/
namespace UniformCapLeftTailDynamics.PhaseTenEighteenThird
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseFourteenHeadTwelveSecond PhaseFifteenTwelveOneSecond
open PhaseTenFiveNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

macro "phase12_third_nine_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.phase12_eleven_fourteen_third_nine))

macro "source_second_upper_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.source_second_upper))

macro "phase10_third_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.third10))

macro "word_six_fourteen_existing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion
    `UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.word_six_fourteen))

/-- The earlier tail-head9 obstruction uses the full phase12 row and
later same-B trace; no particular phase10 predecessor is needed. -/
theorem returning_phase12_eleven_fourteen_tail_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (hT9 : T.headD 0=9)
    (h12 : Q 12=aligned (11::14::T) 1 1++[2])
    (hTr : exitCarry T.reverse 1=0)
    (hUr : exitCarry (aligned T 1 1).reverse 0=1)
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    False := by
  let P := aligned (11::14::T) 1 1
  let V := phase12Prefix P
  have hrow12 : Q 12=P++[2] := h12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hVthird : V.tail.tail.headD 0=9 :=
    phase12_third_nine_existing T hT9 hTr hUr
  have hVhead : V.headD 0=6 := by simpa only [hrow13] using hhead13
  have hVsecond : V.tail.headD 0=14 := by simpa only [hrow13] using hsecond13
  obtain ⟨B,htrace,_,hpaired,hearly,_,_,_,_,hsecond⟩ :=
    returning_phase12_two_twelve_one_second_states Q h P hrow12
  have hB12 : B.headD 0=12 := by
    rcases hearly with ⟨_,hs⟩|⟨hb,_⟩
    · rcases hs with ⟨hv,_⟩|⟨hv,_⟩|⟨_,hv2⟩ <;> omega
    · exact hb
  have hBtrace := hsecond hB12
  have hupper : B.tail.headD 0≤15 :=
    source_second_upper_existing _ _ _ _ _ _ hBtrace.2.2.2.1
  have hphysical : PhaseFifteenHeadTwelveSecond Q V := by
    rcases hpaired with ⟨hb10,_⟩|⟨_,hp⟩
    · omega
    · exact hp
  have hXr : exitCarry V.tail.tail.reverse 0=0 := by
    have hs := hphysical.2
    rcases hs with ⟨hv,_,_,_,_,_⟩|⟨hv,_,_,_,_,_⟩|
      ⟨_,_,hc,_,_,_⟩|⟨_,hv2,_,_,_,_⟩
    · omega
    · omega
    · exact hc
    · omega
  have hVword := word_six_fourteen_existing V hVhead hVsecond
  have hUform : Q 14=aligned (6::14::V.tail.tail) 0 0 := by
    change Q 14=aligned V 0 0 at hrow14
    exact hrow14.trans (congrArg (fun W : List Nat => aligned W 0 0) hVword)
  have ht := htrace
  rcases ht with ⟨hends,h16,_,_,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_,_,_,_,_,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have hactual14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at hactual14
  have hU : bounded (Q 14) := by
    intro y hy
    exact hactual14.1 y (List.mem_append_left _ hy)
  have hlower := phase14_six_fourteen_nine_second_lower
    V.tail.tail (Q 14) B hVthird hXr hU hUform hBtrace.1 hmap
  omega

/-- A remaining [5,18] or [14,18] predecessor has next cell9.
Its actual following reverse outlet is zero at the original z-dependent inlet. -/
theorem phase10_eighteen_third_nine
    (r z : Nat) (hr : r=5 ∨ r=14) (hz : z=5 ∨ z=14)
    (A T : List Nat) (hA : bounded A)
    (hword : phase10Prefix (r::18::A) z=11::14::T)
    (hTr : exitCarry T.reverse 1=0)
    (hT9 : T.headD 0≠9) :
    ∃ D : List Nat, A=9::D ∧
      exitCarry D.reverse ((z+1)/10)=0 ∧ T.headD 0=8 := by
  have hbound : T.headD 0≤9 := by
    cases T with
    | nil => simp
    | cons t E =>
      have he := hTr
      simp only [List.reverse_cons,exit_append,exitCarry] at he
      change t≤9
      omega
  cases A with
  | nil =>
    have hp := congrArg (fun L : List Nat => L.tail.tail.headD 0) hword
    have ht14 : T.headD 0=14 := by
      rcases hr with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simpa [phase10Prefix,digits,exitCarry] using hp.symm
    omega
  | cons a D =>
    have ha : a≤18 := hA a (by simp)
    have hD : bounded D := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hk : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
    let q := exitCarry D.reverse ((z+1)/10)
    let e := exitCarry (a::D).reverse ((z+1)/10)
    have hq : q≤1 := exit_bound D.reverse ((z+1)/10) hk
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have he : e≤1 := exit_bound (a::D).reverse ((z+1)/10) hk
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have heform : e=(a+q)/10 := by
      simp only [e,q,List.reverse_cons,exit_append,exitCarry]
    have hp := congrArg (fun L : List Nat => L.tail.tail.headD 0) hword
    dsimp only at hp
    rw [phase10_third_existing] at hp
    have hthird : T.headD 0=(a+1)%10+(18+e)%10 := by
      rcases hr with rfl|rfl <;>
        simpa only [List.tail_cons,List.headD_cons,Nat.reduceDiv,
          Nat.add_zero,Nat.reduceAdd,e] using hp.symm
    have hem : (18+e)%10=8+e := by omega
    rw [hem] at hthird
    have hT8 : T.headD 0=8 := by omega
    have he0 : e=0 := by omega
    have ha9 : a=9 := by omega
    have hq0 : q=0 := by omega
    exact ⟨D,by simp only [ha9],hq0,hT8⟩

/-- The same earlier full trace now has one of two three-cell prefixes.
The original z-dependent remaining-tail guard is preserved explicitly. -/
theorem returning_phase10_six_fourteen_three_cell_predecessors
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ T D : List Nat, bounded T ∧ bounded D ∧
      phase10Prefix R z=11::14::T ∧
      Q 11=(11::14::T)++[10] ∧
      Q 12=aligned (11::14::T) 1 1++[2] ∧
      exitCarry T.reverse 1=0 ∧
      exitCarry (aligned T 1 1).reverse 0=1 ∧ T.headD 0=8 ∧
      exitCarry D.reverse ((z+1)/10)=0 ∧
      (R=5::18::9::D ∨ R=14::18::9::D) := by
  obtain ⟨T,A,hT,hA,hword,h11,h12,hTr,hUr,hcases⟩ :=
    returning_phase10_six_fourteen_two_predecessors Q h R z hz hrow10 hhead13 hsecond13
  have hT9 : T.headD 0≠9 := by
    intro h9
    exact returning_phase12_eleven_fourteen_tail_nine_rejected
      Q h T h9 h12 hTr hUr hhead13 hsecond13
  have hex : ∃ r : Nat, (r=5 ∨ r=14) ∧ R=r::18::A := by
    rcases hcases with h5|h14
    · exact ⟨5,Or.inl rfl,h5⟩
    · exact ⟨14,Or.inr rfl,h14⟩
  obtain ⟨r,hr,hR⟩ := hex
  have hword' : phase10Prefix (r::18::A) z=11::14::T := by
    simpa only [hR] using hword
  obtain ⟨D,hAD,hDr,hT8⟩ :=
    phase10_eighteen_third_nine r z hr hz A T hA hword' hTr hT9
  have hD : bounded D := by
    intro x hx
    exact hA x (by rw [hAD]; exact List.mem_cons_of_mem 9 hx)
  refine ⟨T,D,hT,hD,hword,h11,h12,hTr,hUr,hT8,hDr,?_⟩
  rcases hr with rfl|rfl
  · exact Or.inl (by simpa only [hAD] using hR)
  · exact Or.inr (by simpa only [hAD] using hR)

#print axioms returning_phase12_eleven_fourteen_tail_nine_rejected
#print axioms phase10_eighteen_third_nine
#print axioms returning_phase10_six_fourteen_three_cell_predecessors
end UniformCapLeftTailDynamics.PhaseTenEighteenThird
