import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineEdges
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical

/-! The same phase29 second cell is large in its nine/fourteen arms.
The complete phase28 map excludes the nine arm while preserving all
earlier actual rows, prefix outlets and the original B witness. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem phase31_head_support (a c s : Nat)
    (hstate : PhaseThirtyOneHeadState a c s) :
    a=2 ∨ a=3 ∨ a=4 ∨ a=7 ∨ a=8 := by
  simp only [PhaseThirtyOneHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hstate
  rcases hstate with ⟨h2,_,_⟩|⟨h7,_,_⟩|⟨h3,_,_⟩|
    ⟨h7,_,_⟩|⟨h4,_,_⟩|⟨h8,_,_⟩ <;> omega

theorem phase29_nine_fourteen_second_lower
    (Q : Nat → List Nat)
    (htrace : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hstate : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0))
    (ha : (Q 29).headD 0=9 ∨ (Q 29).headD 0=14) :
    (Q 29).tail≠[] ∧ 15≤(Q 29).tail.headD 0 := by
  rcases htrace with ⟨_,_,_,_,_,_,_,hA,h30,_,_,hD,hm30,hAne,hcases⟩
  have hports : exitCarry (Q 29).tail.reverse 1=1 ∧
      exitCarry (Q 30).tail.reverse 0=1 := by
    rcases hcases with ⟨_,hc,hd⟩|⟨h10,_⟩|⟨_,hc,hd⟩
    · exact ⟨hc,hd⟩
    · rcases ha with h9|h14
      · exact False.elim ((by decide : (9:Nat)≠10) (h9.symm.trans h10))
      · exact False.elim ((by decide : (14:Nat)≠10) (h14.symm.trans h10))
    · exact ⟨hc,hd⟩
  obtain ⟨a,T,hAword⟩ : ∃ a T, Q 29=a::T := by
    cases he : Q 29 with
    | nil => exact False.elim (hAne he)
    | cons a T => exact ⟨a,T,rfl⟩
  have ha' : a=9 ∨ a=14 := by
    simpa only [hAword,List.headD_cons] using ha
  have hT : bounded T := by
    intro x hx
    exact hA x (by rw [hAword]; exact List.mem_cons_of_mem a hx)
  have hcT : exitCarry T.reverse 1=1 := by
    simpa only [hAword,List.tail_cons] using hports.1
  let R := N152CarrySeparation.NeutralRunInverse.aligned T (a/10) 1
  have hDword : Q 30=9::R := by
    rcases ha' with h9|h14
    · simpa only [hAword,aligned_cons,hcT,R,h9,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using h30
    · simpa only [hAword,aligned_cons,hcT,R,h14,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using h30
  have hR : bounded R := by
    intro x hx
    exact hD x (by rw [hDword]; exact List.mem_cons_of_mem 9 hx)
  have hrR : exitCarry R.reverse 0=1 := by
    simpa only [hDword,List.tail_cons] using hports.2
  have hmR : phase30Prefix (9::R)=6::Q 31 := by
    simpa only [hDword] using hm30
  have hl : a/10≤1 := by
    rcases ha' with rfl|rfl <;> decide
  have hs := phase31_head_support ((Q 31).headD 0)
    (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) hstate
  have hp := phase30_nine_tail_head_lower T R (Q 31) (a/10)
    hT hR hl hcT rfl hrR hmR hs
  simpa only [hAword,List.tail_cons] using hp

theorem phase29_nine_head_excluded
    (Q : Nat → List Nat)
    (htrace : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hstate : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)) :
    (Q 29).headD 0≠9 := by
  intro h9
  have hlow := phase29_nine_fourteen_second_lower Q htrace hstate (Or.inl h9)
  rcases htrace with ⟨_,_,_,_,_,h28,hm28,_,_,_,_,_,_,hAne,_⟩
  obtain ⟨T,hAword⟩ : ∃ T, Q 29=9::T := by
    cases he : Q 29 with
    | nil => exact False.elim (hAne he)
    | cons a T =>
      have ha : a=9 := by simpa only [he,List.headD_cons] using h9
      exact ⟨T,by simpa only [ha] using he⟩
  have hTne : T≠[] := by
    simpa only [hAword,List.tail_cons] using hlow.1
  have hTlo : 15≤T.headD 0 := by
    simpa only [hAword,List.tail_cons] using hlow.2
  have hmap : phase28Prefix (Q 28)=(9::T)++[10] := by
    simpa only [hAword] using hm28
  have hThi := phase28_nine_second_upper (Q 28) T h28 hTne hmap
  omega

theorem returning_phase12_two_phase29_nine_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
          ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) ∧
        PhaseThirtyOneThirtyEightTrace Q ∧
        PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
          ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
        ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1) ∧
        Q 31≠[] ∧
        PhaseThirtyOneHeadState ((Q 31).headD 0) (exitCarry (Q 31).tail.reverse 0)
          ((Q 33).headD 0) ∧
        (Q 29).headD 0≠9 ∧
        ((Q 29).headD 0=10 ∨ (Q 29).headD 0=14) := by
  obtain ⟨hends,B,h16,h19,h23,h27,h25,h31,h33,hq34,h31ne,hs31⟩ :=
    returning_phase12_two_phase31_head_states Q h U hrow12
  have hnine := phase29_nine_head_excluded Q h27 hs31
  have hremaining : (Q 29).headD 0=10 ∨ (Q 29).headD 0=14 := by
    rcases h27 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcases⟩
    rcases hcases with ⟨h9,_,_⟩|⟨h10,_⟩|⟨h14,_,_⟩
    · exact False.elim (hnine h9)
    · exact Or.inl h10
    · exact Or.inr h14
  exact ⟨hends,B,h16,h19,h23,h27,h25,h31,h33,hq34,h31ne,hs31,
    hnine,hremaining⟩

#print axioms phase29_nine_fourteen_second_lower
#print axioms phase29_nine_head_excluded
#print axioms returning_phase12_two_phase29_nine_excluded
end UniformCapLeftTailDynamics
