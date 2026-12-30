import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete three-map head cover shared by the U9 phase2 rows.
Every following source port and the three remaining padded frames
are retained. The caller's original exact outer scans are not changed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9ThreeMapHeadCases

def U9ThreeMapHeadCase (d rD z rZ f rF : Nat) : Prop :=
  (d=0 ∧ rD=1 ∧ z=10 ∧ rZ=0 ∧ f=10 ∧ rF=1) ∨
  (d=5 ∧ rD=0 ∧ z=10 ∧ rZ=0 ∧ f=10 ∧ rF=1) ∨
  (d=2 ∧ rD=1 ∧ z=14 ∧ rZ=1 ∧ f=10 ∧ rF=1) ∨
  (d=7 ∧ rD=0 ∧ z=14 ∧ rZ=1 ∧ f=10 ∧ rF=1) ∨
  (d=1 ∧ rD=1 ∧ z=12 ∧ rZ=1 ∧ f=15 ∧ rF=0) ∨
  (d=6 ∧ rD=0 ∧ z=12 ∧ rZ=1 ∧ f=15 ∧ rF=0) ∨
  (d=4 ∧ rD=0 ∧ z=17 ∧ rZ=0 ∧ f=15 ∧ rF=0) ∨
  (d=8 ∧ rD=1 ∧ z=17 ∧ rZ=0 ∧ f=15 ∧ rF=0)

theorem phase4_phase6_phase8_u9_head_cases
    (D Z F E : List Nat)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) :
    ∃ d A z V f K rD rZ rF,
      D=d::A ∧ Z=z::V ∧ F=f::K ∧ K≠[] ∧
      U9ThreeMapHeadCase d rD z rZ f rF ∧
      AlignedPaddedState A (V++[10]) 0 1 1 (z-9) 4 rD ∧
      AlignedPaddedState V K 1 1 0 (f-9) 2 rZ ∧
      AlignedPaddedState K (E++[16]) 1 0 0 2 8 rF := by
  have hENe : E≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (E++[16,16]) 2 hEState).2
    rw [hn] at hh
    change 16≤12 at hh
    omega
  obtain ⟨f,K,rF,kF,hFWord,hf,hrF,hkF,hFCell,hKTail⟩ :=
    aligned_padded_normal_step F (E++[16]) 1 0 0 3 8 1 2
      hFMap (by simp) (by decide) (by decide)
  have hKNe : K≠[] := by
    intro hn
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hKTail.scan
    have hh := congrArg List.length hScan
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hz : E.length=0 := by omega
    exact hENe (List.length_eq_zero.mp hz)
  have hFBounds : 10≤f ∧ f≤15 := by omega
  have hFDelta : 9+(f-9)=f := by omega
  have hZTarget : AlignedPaddedState Z ((9+(f-9))::K) 1 1 0 9 2 1 := by
    simpa only [hFWord,hFDelta] using hZMap
  obtain ⟨z,V,rZ,kZ,hZWord,hz,hrZ,hkZ,hZCell,hVTail⟩ :=
    aligned_padded_normal_step Z K 1 1 0 9 2 1 (f-9)
      hZTarget hKNe (by omega) (by omega)
  have hZBounds : 10≤z ∧ z≤17 := by omega
  have hZDelta : 9+(z-9)=z := by omega
  have hDTarget : AlignedPaddedState D ((9+(z-9))::(V++[10])) 0 1 1 9 4 0 := by
    simpa only [hZWord,hZDelta,List.cons_append] using hDMap
  obtain ⟨d,A,rD,kD,hDWord,hd,hrD,hkD,hDCell,hATail⟩ :=
    aligned_padded_normal_step D (V++[10]) 0 1 1 9 4 0 (z-9)
      hDTarget (by simp) (by omega) (by omega)
  have hCases : U9ThreeMapHeadCase d rD z rZ f rF := by
    unfold U9ThreeMapHeadCase
    omega
  exact ⟨d,A,z,V,f,K,rD,rZ,rF,hDWord,hZWord,hFWord,hKNe,hCases,
    hATail,hVTail,hKTail⟩

#print axioms phase4_phase6_phase8_u9_head_cases
end B581U9ThreeMapHeadCases
end UniformCapLeftTailDynamics
