import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOnePhaseSeven
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenSecondUpper
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront

/-! Correlated B12 predecessor rows. The same first-cell carry appears
in both aligned-cell predicates; the head12/second0 row is impossible.
The guarded neutral-prefix necessity is supplied explicitly here. -/
namespace UniformCapLeftTailDynamics.PhaseSevenTwelveOneJoint
open PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev SixFronts (p b a x k e u v c d l : Nat) : Prop :=
  (p=11 ∧ b=3 ∧
    ((a=3 ∧ x=0 ∧ k=0 ∧ e=0 ∧ u=11 ∧ v=9 ∧ c=1 ∧ d=1 ∧ l=1) ∨
     (a=12 ∧ x=9 ∧ k=1 ∧ e=1 ∧ u=16 ∧ v=9 ∧ c=0 ∧ d=0 ∧ l=1))) ∨
  (p=11 ∧ b=8 ∧ a=3 ∧ u=11 ∧ c=1 ∧ l=1 ∧
    ((x=5 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=0) ∨
     (x=14 ∧ k=1 ∧ e=1 ∧ v=16 ∧ d=1))) ∨
  (p=15 ∧ b=13 ∧ a=7 ∧ u=13 ∧ c=1 ∧ l=1 ∧
    ((x=6 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=1) ∨
     (x=15 ∧ k=1 ∧ e=1 ∧ v=17 ∧ d=0)))

/-- This is a logical reduction of existing correlated predicates.
The two exclusions retain the actual first and second source cells. -/
theorem joint_six_fronts
    (p b a x k e u v c d l : Nat)
    (hfront : PhaseEightTwelveOneFront p b a x k e)
    (hfirst : FirstAlignedCell a u c)
    (hsecond : SecondAlignedCell x c v d l)
    (ha : a≠16) (hneutral : u=16 → v=9) :
    SixFronts p b a x k e u v c d l := by
  rcases hfront with ⟨rfl,rfl,hrows⟩|⟨rfl,rfl,harows,hrows⟩|⟨rfl,rfl,harows,hrows⟩
  · rcases hrows with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · simp only [FirstAlignedCell] at hfirst
      have hu : u=11 ∧ c=1 := by simpa using hfirst
      rcases hu with ⟨rfl,rfl⟩
      have hs : v=9 ∧ d=1 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
      simpa [SixFronts] using hs
    · have hu : u=16 ∧ c=0 := by simpa [FirstAlignedCell] using hfirst
      rcases hu with ⟨rfl,rfl⟩
      simp [SecondAlignedCell] at hsecond
    · have hu : u=16 ∧ c=0 := by simpa [FirstAlignedCell] using hfirst
      rcases hu with ⟨rfl,rfl⟩
      have hv : v=9 := hneutral rfl
      subst v
      have hs : d=0 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
      simpa [SixFronts] using hs
  · rcases harows with rfl|rfl
    · have hu : u=11 ∧ c=1 := by simpa [FirstAlignedCell] using hfirst
      rcases hu with ⟨rfl,rfl⟩
      rcases hrows with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · have hs : v=12 ∧ d=0 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
        simpa [SixFronts] using (show l=1 ∧ v=12 ∧ d=0 from ⟨hs.2.2,hs.1,hs.2.1⟩)
      · have hs : v=16 ∧ d=1 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
        simpa [SixFronts] using (show l=1 ∧ v=16 ∧ d=1 from ⟨hs.2.2,hs.1,hs.2.1⟩)
    · have hu : u=16 ∧ c=0 := by simpa [FirstAlignedCell] using hfirst
      rcases hu with ⟨rfl,rfl⟩
      have hv : v=9 := hneutral rfl
      subst v
      rcases hrows with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        simp [SecondAlignedCell] at hsecond
  · rcases harows with rfl|rfl
    · have hu : u=13 ∧ c=1 := by simpa [FirstAlignedCell] using hfirst
      rcases hu with ⟨rfl,rfl⟩
      rcases hrows with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · have hs : v=12 ∧ d=1 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
        simpa [SixFronts] using (show l=1 ∧ v=12 ∧ d=1 from ⟨hs.2.2,hs.1,hs.2.1⟩)
      · have hs : v=17 ∧ d=0 ∧ l=1 := by simpa [SecondAlignedCell] using hsecond
        simpa [SixFronts] using (show l=1 ∧ v=17 ∧ d=0 from ⟨hs.2.2,hs.1,hs.2.1⟩)
    · exact False.elim (ha rfl)

#print axioms joint_six_fronts
end UniformCapLeftTailDynamics.PhaseSevenTwelveOneJoint

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
open PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- All prior complete words and genuine ports are retained. The joint
six-row reduction also forces the same residual forward inlet to one. -/
theorem returning_phase10_twelve_one_phase7_six_fronts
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
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull⟩ :=
    returning_phase10_twelve_one_phase7_source Q h R z hz hrow10 V B htrace
  have ha16 : a≠16 := by
    intro ha
    apply returning_phase8_head_ne_sixteen Q h
    simpa only [h8word,List.headD_cons] using ha
  have hneutral16 : u=16 → v=9 := by
    intro hu
    have hs16 : (Q 7).tail.headD 0=16 := by
      simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
    have hc0 : exitCarry (v::F).reverse 0=0 := by
      rcases hfirst with h3|h12|h7|h18 <;> omega
    have hr0 : exitCarry (Q 7).tail.tail.reverse 0=0 := by
      simpa only [h7word,hUword,List.tail_cons] using hc0
    have hv9 := returning_phase7_sixteen_reverse_zero_second Q h hs16 hr0
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv9
  have hjoint := PhaseSevenTwelveOneJoint.joint_six_fronts
    p b a x k (exitCarry (x::E).reverse 0) u v
      (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l
      hfront8 hfirst hsecond ha16 hneutral16
  have hl1 : l=1 := by
    rcases hjoint with hc|hc|hc <;> omega
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint⟩

#print axioms returning_phase10_twelve_one_phase7_six_fronts
end UniformCapLeftTailDynamics
