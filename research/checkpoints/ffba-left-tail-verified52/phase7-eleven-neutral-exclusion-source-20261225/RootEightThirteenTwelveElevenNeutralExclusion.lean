import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNeutralSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset

/-! The SAME F11 neutral-next branch is incompatible with its complete residual.
The accepted shifted-zero carry theorem is reused through the exact reverse
factor, retaining terminal16 and every old physical witness and equation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveElevenNeutralExclusion

macro "ffba_eleven_neutral_reverse_shifted_tail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset
    `UniformCapLeftTailDynamics.PhaseFourteenHeadFourteenReset.reverse_shifted_tail))

/-- The entire residual reverses to the accepted shifted-zero word. Its
terminal16 supplies inlet1 to the SAME H.reverse; no suffix is discarded. -/
theorem neutral_phase8_reverse_reset
    (M H : List Nat) (hM : bounded M) (hH : bounded H)
    (hMr : exitCarry M.reverse 0=1)
    (hfull : phase8Residual M 0 9=H++[16]) :
    ShiftedZeroPrefix.word M.reverse (8+exitCarry M 0)=(H++[16]).reverse ∧
      exitCarry H.reverse 1=0 := by
  have hfactor : phase8Residual M 0 9=
      List.zipWith (·+·) (digits M 0++[8+exitCarry M 0])
        (0::(digits M.reverse 0).reverse) := by
    simp only [phase8Residual,hMr,Nat.reduceAdd,Nat.reduceMod]
  have hreverse : (phase8Residual M 0 9).reverse=
      ShiftedZeroPrefix.word M.reverse (8+exitCarry M 0) := by
    rw [hfactor]
    exact ffba_eleven_neutral_reverse_shifted_tail M (8+exitCarry M 0)
  have hfullBound : bounded (H++[16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hH x hx
    · have hx16 : x=16 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      subst x
      decide
  have hword : bounded (ShiftedZeroPrefix.word M.reverse (8+exitCarry M 0)) := by
    intro x hx
    rw [← hreverse,hfull] at hx
    exact hfullBound x (List.mem_reverse.mp hx)
  have hreset := ShiftedZeroPrefix.source_one_target_zero M.reverse
    (8+exitCarry M 0)
    (by intro x hx; exact hM x (List.mem_reverse.mp hx)) hMr hword
  rw [← hreverse,hfull,List.reverse_append] at hreset
  change exitCarry H.reverse 1=0 at hreset
  exact ⟨by simpa only [hfull] using hreverse.symm,hreset⟩

/-- The actual high outlet from the previous same-word continuation conflicts
with the terminal16 reset. The existing n4/n9 source alternatives are preserved
inside the supplied predicate; no source realization or nonempty H is assumed. -/
theorem neutral_continuation_impossible
    (F E D : List Nat)
    (hcontinuation : ThirteenTwelveElevenNeutralSources.NeutralContinuation F E D) :
    False := by
  obtain ⟨hDrr,n,S,M,H,hFword,hEword,hDword,hn49,
    hS,hM,hH,hSne,hSr,hSf,hMr,hHr,hMword,hfull⟩ := hcontinuation
  have hzero := (neutral_phase8_reverse_reset M H hM hH hMr hfull).2
  exact (by decide : (0:Nat)≠1) (hzero.symm.trans hHr)

abbrev SevenNextRows (j c g k d : Nat) : Prop :=
  (j=12 ∧ c=1 ∧ g=6 ∧ k=0 ∧ d=10) ∨
  (j=13 ∧ c=0 ∧ g=7 ∧ k=0 ∧ d=11) ∨
  (j=13 ∧ c=1 ∧ g=8 ∧ k=0 ∧ d=12) ∨
  (j=17 ∧ c=0 ∧ g=15 ∧ k=1 ∧ d=10) ∨
  (j=17 ∧ c=1 ∧ g=16 ∧ k=1 ∧ d=11) ∨
  (j=18 ∧ c=0 ∧ g=17 ∧ k=1 ∧ d=12) ∨
  (j=18 ∧ c=1 ∧ g=18 ∧ k=1 ∧ d=13)

private theorem remove_neutral_rows (j c g k d : Nat)
    (hrows : ThirteenTwelveElevenNextHead.NineNextRows j c g k d)
    (hne : j≠14) : SevenNextRows j c g k d := by
  rcases hrows with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact False.elim (hne h.1)
  · exact False.elim (hne h.1)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end ThirteenTwelveElevenNeutralExclusion

/-- Retain all74 prior physical fields and append the conditional exclusion
of next14 with the seven surviving correlated rows of the SAME F/E/D words. -/
theorem returning_phase10_twelve_one_eleven_neutral_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s ∧
        ∃ p b a x E k U u v F l,
          Q 9=p::b::D ∧ bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧
          k=(x+(a+1)/10)/10 ∧
          PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
          phase8Residual E k x=D++[16] ∧
          (x=9 → exitCarry E.reverse 0=1) ∧
          bounded U ∧ U≠[] ∧ Q 7=8::U ∧
          exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
          Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
          exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ U=u::v::F ∧ l=(v+1)/10 ∧
          FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
          SecondAlignedCell x (exitCarry (v::F).reverse 0) v
            (exitCarry F.reverse 0) l ∧
          exitCarry F l=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] ∧
          l=1 ∧
          PhaseSevenTwelveOneJoint.SixFronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseSevenNextFronts.FourB12Fronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenFourthSet (F.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0)
            (exitCarry E.tail.reverse 0) (D.headD 0) ∧
          ThirteenTwelveLateReverseFronts.LateReverseFronts
            (D.headD 0) (exitCarry D.tail.reverse 1) ∧
          ThirteenTwelveLateHeadCorrelations.NineLateRows
            (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
            (T.headD 0) (exitCarry T.tail.reverse 1)
            ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
            ((Q 13).tail.tail.headD 0) ∧
          ThirteenTwelveLateHeadCorrelations.LateBSecond (D.headD 0) (B.tail.headD 0) ∧
           (F.headD 0=11 → ThirteenTwelveElevenNextHead.ElevenBranch F E D) ∧
           (F.headD 0=11 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
             exitCarry D.tail.tail.reverse 1=0) ∧
           (F.headD 0=11 → F.tail.headD 0=14 →
             exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
             exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14) ∧
           (F.headD 0=11 → F.tail.headD 0=14 →
             ThirteenTwelveElevenNeutralSources.NeutralContinuation F E D) ∧
           (F.headD 0=11 → F.tail.headD 0≠14 ∧
             ThirteenTwelveElevenNeutralExclusion.SevenNextRows
               (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
               (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0)) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing,hneutralNext,hcontinuation⟩ :=
    returning_phase10_twelve_one_eleven_neutral_next_sources Q h R z hz hrow10 V B htrace
  have hrestriction : F.headD 0=11 → F.tail.headD 0≠14 ∧
      ThirteenTwelveElevenNeutralExclusion.SevenNextRows
        (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) := by
    intro hF11
    have hne : F.tail.headD 0≠14 := by
      intro h14
      exact ThirteenTwelveElevenNeutralExclusion.neutral_continuation_impossible
        F E D (hcontinuation hF11 h14)
    obtain ⟨_,_,_,_,_,hrows,_⟩ := hbranch hF11
    exact ⟨hne,ThirteenTwelveElevenNeutralExclusion.remove_neutral_rows
      _ _ _ _ _ hrows hne⟩
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing,hneutralNext,hcontinuation,hrestriction⟩

#print axioms ThirteenTwelveElevenNeutralExclusion.neutral_phase8_reverse_reset
#print axioms ThirteenTwelveElevenNeutralExclusion.neutral_continuation_impossible
#print axioms returning_phase10_twelve_one_eleven_neutral_exclusion
end UniformCapLeftTailDynamics
