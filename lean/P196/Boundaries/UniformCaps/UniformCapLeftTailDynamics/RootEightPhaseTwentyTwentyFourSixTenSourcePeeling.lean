import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! SAME-word peeling with the complete terminal16 image.
No search or census. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction PhaseTwentySevenTenTwoCellBounds
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenSourcePeeling

abbrev Terminal16State (U : List Nat) (b : Nat) : Prop :=
  ∃ F i p, bounded F ∧ i≤1 ∧ p+i=b+exitCarry F.reverse 0 ∧
    U++[16]=phase38Scan F i p

private theorem terminal16_nonempty (U : List Nat) : U++[16]≠[] := by
  intro hz
  have hl := congrArg List.length hz
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

theorem phase20_zero_third_state
    (W U : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::3::0::U)++[16]) :
    Terminal16State U 0 := by
  obtain ⟨_,F,i,p,hF,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W U 3 0 hW
      (by decide) (by decide) (by decide) (by decide) h20
  exact ⟨F,i,p,hF,hi,by simpa only [Nat.sub_self] using hs,hm⟩
theorem terminal16_normal_step
    (U : List Nat) (b y : Nat)
    (hstate : Terminal16State (y::U) b) (hlo : b≤y) (hhi : y≤b+9) :
    Terminal16State U (y-b) := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=y::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a,A,_,hA,hi1,hcut,hs1⟩ :=
    o17_scan_normal_step F (U++[16]) i p b y hF hi
      (terminal16_nonempty U) hs hlo hhi hmap
  exact ⟨A,(a+i)/10,(a+exitCarry A.reverse 0)%10,hA,hi1,hs1,hcut⟩

theorem terminal16_head_bounds (U : List Nat) (b : Nat)
    (hstate : Terminal16State U b) :
    b≤(U++[16]).headD 0+1 ∧ (U++[16]).headD 0≤b+10 := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hlo := o17_scan_head_lower F i p
  have hhi := seven_ten_scan_head_upper F i p b hF hs
  have hlower : b≤(phase38Scan F i p).headD 0+1 := by omega
  exact ⟨by simpa only [←hm] using hlower,by simpa only [←hm] using hhi⟩

theorem terminal16_excess_reverse_impossible (U : List Nat) (b : Nat)
    (hstate : Terminal16State ((b+10)::U) b)
    (hU : bounded U) (hUr : exitCarry U.reverse 1=1) : False := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=(b+10)::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨G,hG,hGr,hGmap⟩ :=
    o17_scan_excess_ten_step F (U++[16]) i p b hF hi
      (terminal16_nonempty U) hs hmap
  have hPad : bounded (U++[16]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hU x hx
    · have heq : x=16 := List.mem_singleton.mp hx
      rw [heq]
      decide
  have hPadR : exitCarry (U++[16]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUr
  exact phase38_zero_scan_reverse_one_impossible G hG
    (by simpa only [hGmap] using hPad) hGr
    (by simpa only [hGmap] using hPadR)

theorem scan4_head_bounds (G : List Nat) (i j p : Nat) (hi : i≤1) :
    p≤(paddedScan G i j p 4).headD 0 ∧
      (paddedScan G i j p 4).headD 0≤p+9 := by
  cases G with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    constructor <;> omega
  | cons g A =>
    have hm : (g+i)%10<10 := Nat.mod_lt _ (by decide)
    simp only [padded_scan_cons,List.headD_cons]
    constructor <;> omega

theorem aligned_source_nonempty (B M : List Nat) (l : Nat)
    (hword : M=aligned B l 1) (hMne : M≠[]) : B≠[] := by
  intro hn
  have hnil : M=[] := by
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hword
  exact hMne hnil

theorem aligned_first_cell (B M : List Nat) (l : Nat)
    (hB : bounded B) (hM : bounded M)
    (hword : M=aligned B l 1) (hBne : B≠[]) :
    ∃ b E a N q, B=b::E ∧ b≤18 ∧ bounded E ∧
      q=exitCarry E.reverse 1 ∧ q≤1 ∧
      a=(b+l)%10+(b+q)%10 ∧ M=a::N ∧ a≤18 ∧ bounded N ∧
      N=aligned E ((b+l)/10) 1 := by
  obtain ⟨b,E,hshape⟩ : ∃ b E, B=b::E := by
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b E => exact ⟨b,E,rfl⟩
  have hb : b≤18 := hB b (by rw [hshape]; exact List.mem_cons_self)
  have hE : bounded E := by
    intro x hx
    apply hB x
    rw [hshape]
    exact List.mem_cons_of_mem b hx
  let q := exitCarry E.reverse 1
  have hq : q≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  let a := (b+l)%10+(b+q)%10
  let N := aligned E ((b+l)/10) 1
  have hMshape : M=a::N := by
    simpa only [hshape,aligned_cons,a,N,q] using hword
  have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
  have hN : bounded N := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem a hx
  exact ⟨b,E,a,N,q,hshape,hb,hE,rfl,hq,rfl,hMshape,ha,hN,rfl⟩

#print axioms terminal16_nonempty
#print axioms phase20_zero_third_state
#print axioms terminal16_normal_step
#print axioms terminal16_head_bounds
#print axioms terminal16_excess_reverse_impossible
#print axioms scan4_head_bounds
#print axioms aligned_source_nonempty
#print axioms aligned_first_cell
end PhaseTwentyTwentyFourSixTenSourcePeeling
end UniformCapLeftTailDynamics
