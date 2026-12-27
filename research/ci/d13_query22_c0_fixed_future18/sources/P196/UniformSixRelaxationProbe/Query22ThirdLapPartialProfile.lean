import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules
import P196.UniformSixRelaxationProbe.Query22LeftCarryOrder
import P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity

/-! Partial third-lap ports from existing public second-half profiles.
The valid old24 window starts at global12, not global24. Its SECOND-lap
components give the ports below without requiring rows36..47. The two
left bits remain ordered bits, not selected zero carries. No extra
depth-eleven Boundary, hidden period or new scalar calculation is used. -/
namespace UniformSixRelaxationProbe.Query22ThirdLapPartialProfile
open Query22ThirdObservedLapNinthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure PartialProfile (A L : Nat → Nat → Nat) : Prop where
  fourth :
    A 24 4=0 ∧ A 25 4=10 ∧ A 26 4=0 ∧ A 27 4=6 ∧ A 28 4=13 ∧
    A 29 4=6 ∧ A 30 4=13 ∧ A 31 4=9 ∧ A 32 4=0 ∧ A 33 4=4 ∧ A 34 4=8
  odd_fourth :
    L 25 4=0 ∧ L 27 4=1 ∧ L 29 4=0 ∧ L 31 4=1 ∧ L 33 4=0
  fifth_anchor : A 24 5=9 ∧ L 24 4=1 ∧ L 24 5=1
  left_fifth :
    A 25 5=2+5*L 26 4 ∧ L 25 5+L 26 4=1 ∧
    A 26 5=6+9*L 26 4 ∧
    A 27 5=11+4*L 28 4 ∧ L 27 5=L 28 4 ∧ A 28 5=2+9*L 28 4
  middle_fifth :
    A 29 5=7 ∧ L 29 5=0 ∧ A 30 5=14 ∧ L 30 5=1 ∧
    A 31 5=11 ∧ L 31 5=1 ∧ A 32 5=4
  ordered_left_bits : L 26 4≤L 28 4
  left_bit_bounds : L 26 4≤1 ∧ L 28 4≤1
  middle_sixth :
    L 30 4=1 ∧ L 32 4=0 ∧ A 29 6=7 ∧ L 29 6=1 ∧ A 30 6=15
  left_seam :
    A 24 6=12+5*L 26 4 ∧ A 23 6=6+2*L 26 4 ∧ L 23 6=L 26 4

/-- Every premise comes from the accepted SAME36 observation contracts.
Only existing public theorem projections are used. The analytical
supplier chain retains its own native-pending qualification. -/
theorem third_lap_partial_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    PartialProfile A L := by
  let a : Nat → Nat → Nat := fun i d => A (i+12) d
  let l : Nat → Nat → Nat := fun i d => L (i+12) d
  let h : Nat → Nat → Nat := fun i d => H (i+12) d
  have rules : Query22TwoLapTwentyFourRules.Rules a l h := r.shifted.base
  have vals : Query22TwoLapFiniteModel.Values a := values.2
  have lows : Query22TwoLapFiniteModel.Inlets l := inlets.2

  obtain ⟨fc,fi⟩ :=
    Query22FourthDepthNecessity.fourth_depth_forced a l h rules vals lows
  rcases fc with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34⟩
  rcases fi with ⟨_,_,_,_,_,_,l25,l27,l29,l31,l33⟩

  obtain ⟨ev,od⟩ :=
    Query22FifthDepthProfile.fifth_depth_profile a l h rules vals lows
  rcases ev with ⟨_,_,_,_,_,_,anchor,e26,e28,e30,e32⟩
  rcases od with ⟨_,_,_,_,_,_,o25,o27,o29,o31⟩
  obtain ⟨bits,cs,ls,_⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h rules vals lows
  rcases bits with ⟨_,_,_,b30,b32⟩
  rcases cs with ⟨_,_,_,_,_,_,a296,a306⟩
  rcases ls with ⟨_,_,_,_,_,_,_,l296,l305⟩
  have bit30 : L 30 4=1 := b30
  have bit32 : L 32 4=0 := b32
  have eq29 : A 29 5=2+5*L 30 4 := o29.1
  have low29 : L 29 5+L 30 4=1 := o29.2
  have eq30 : A 30 5=5+9*L 30 4 := e30
  have eq31 : A 31 5=11+5*L 32 4 := o31.1
  have low31 : L 31 5+L 32 4=1 := o31.2
  have eq32 : A 32 5=4+9*L 32 4 := e32
  have fifth29 : A 29 5=7 := by
    simpa only [bit30] using eq29
  have inlet29 : L 29 5=0 := by
    have eq : L 29 5+1=0+1 := by simpa only [bit30] using low29
    exact Nat.add_right_cancel eq
  have fifth30 : A 30 5=14 := by
    simpa only [bit30] using eq30
  have fifth31 : A 31 5=11 := by
    simpa only [bit32,Nat.mul_zero,Nat.add_zero] using eq31
  have inlet31 : L 31 5=1 := by
    simpa only [bit32,Nat.add_zero] using low31
  have fifth32 : A 32 5=4 := by
    simpa only [bit32,Nat.mul_zero,Nat.add_zero] using eq32
  have ordered : L 26 4≤L 28 4 :=
    (Query22LeftCarryOrder.left_carries_ordered a l h rules vals lows).2
  have seam :
      A 24 6=12+5*L 26 4 ∧ A 23 6=6+2*L 26 4 ∧ L 23 6=L 26 4 :=
    Query22SeamSixthRigidity.seam_sixth_profile a l h rules vals lows
  exact {
    fourth := ⟨a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34⟩
    odd_fourth := ⟨l25,l27,l29,l31,l33⟩
    fifth_anchor := anchor
    left_fifth := ⟨o25.1,o25.2,e26,o27.1,o27.2,e28⟩
    middle_fifth := ⟨fifth29,inlet29,fifth30,l305,fifth31,inlet31,fifth32⟩
    ordered_left_bits := ordered
    left_bit_bounds := ⟨(r.bounds 26 (by decide) 4).2.1,(r.bounds 28 (by decide) 4).2.1⟩
    middle_sixth := ⟨bit30,bit32,a296,l296,a306⟩
    left_seam := seam }

#print axioms UniformSixRelaxationProbe.Query22ThirdLapPartialProfile.third_lap_partial_profile
end UniformSixRelaxationProbe.Query22ThirdLapPartialProfile
