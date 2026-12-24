import P196.Boundaries.V3Junctions.PostRefillContinuation.Port

/-! Symbolic source classification of the computed phase-zero tail carry.
The small-quotient branch is derived from actual decimal normalizations;
there is no table of parameter trials or independently selected carry. -/
namespace V3PostRefillContinuation.Carry
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3PostRefillContinuation.Core V3PostRefillContinuation.Port
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def k (a : Nat) : Nat := (4*a+8)/10

private theorem small_parameters (a : Nat) (ha : a≤2) :
    u a=0 ∧ h a=0 ∧ x a=2*a+10 ∧ y a=4*a+4 ∧
    z a=2*a+13 ∧ v a=(4*a+5)/10 := by
  have hu : u a=0 := by dsimp [u]; omega
  have hh : h a=0 := by dsimp [h]; rw [hu]; omega
  have hx : x a=2*a+10 := by dsimp [x]; rw [hh]; omega
  have hy : y a=4*a+4 := by dsimp [y]; rw [hu,hh]; omega
  have hz : z a=2*a+13 := by dsimp [z]; rw [hu]; omega
  refine ⟨hu,hh,hx,hy,hz,?_⟩
  simp only [v,hy,hu,Nat.sub_zero]

private theorem small_coordinates (a : Nat) (ha : a≤2) :
    v a≤1 ∧ k a≤1 ∧ v a≤k a ∧ a=k a+v a := by
  have hv := (small_parameters a ha).2.2.2.2.2
  have hk : k a=(4*a+8)/10 := rfl
  have hvle : v a≤1 := by omega
  have hkle : k a≤1 := by omega
  have hvk : v a≤k a := by omega
  refine ⟨hvle,hkle,hvk,?_⟩
  by_cases hv0 : v a=0
  · by_cases hk0 : k a=0 <;> omega
  · omega

private theorem small_prefix (a : Nat) (ha : a≤2) :
    prefix3 a=[4*a+v a,8*a+10-20*v a,4*a+7+v a] := by
  obtain ⟨hu,hh,hx,hy,hz,hv⟩ := small_parameters a ha
  obtain ⟨hvle,hkle,hvk,hav⟩ := small_coordinates a ha
  have qx : (2*a+10)/10=1 := by omega
  have qxv : (2*a+10+v a)/10=1 := by omega
  have qy : (4*a+4+1)/10=v a := by omega
  have qzv : (2*a+13+v a)/10=1 := by omega
  have qz1 : (2*a+13+1)/10=1 := by omega
  simp only [prefix3,second,hx,hy,hz,hu,hh,Nat.sub_zero,Nat.add_zero,
    List.take_succ_cons,List.take_zero,List.cons.injEq,and_true]
  omega

private theorem small_high4 (a : Nat) (ha : a≤2) : (high4 a).2=0 := by
  have hp := small_prefix a ha
  obtain ⟨hvle,hkle,hvk,hav⟩ := small_coordinates a ha
  simp only [high4,hp,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,norm_cons,norm_nil]
  omega

private theorem small_middle (a : Nat) (ha : a≤2) :
    middle4 a=[4*a+10-9*v a,12*a+1-9*v a,
      12*a+8-9*k a-10*v a,4*a+11+v a-9*k a] := by
  have hp := small_prefix a ha
  have hh := small_high4 a ha
  have hu := (small_parameters a ha).1
  obtain ⟨hvle,hkle,hvk,hav⟩ := small_coordinates a ha
  have hi : inlet4 a=1 := by simp [inlet4,hh]
  have qH2 : (4*a+7+v a)/10=k a := by omega
  have qH1 : (8*a+10-20*v a+k a)/10=1-v a := by omega
  have qH0 : (4*a+v a+(1-v a))/10=0 := by omega
  have qL0 : (4*a+v a+1)/10=v a := by omega
  have qL1 : (8*a+10-20*v a+v a)/10=1-v a := by omega
  have qL2 : (4*a+7+v a+(1-v a))/10=k a := by omega
  simp [middle4,low4,high4,hp,hi,hu,norm_cons,qH2,qH1,qH0,qL0,qL1,qL2]
  omega

private theorem small_high5 (a : Nat) (ha : a≤2) : (high5 a).2=1 := by
  have hm := small_middle a ha
  have hu := (small_parameters a ha).1
  obtain ⟨hvle,hkle,hvk,hav⟩ := small_coordinates a ha
  simp only [high5,hm,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,norm_cons,norm_nil,hu,Nat.add_zero]
  omega

private theorem small_tail_carry (a : Nat) (ha : a≤2) :
    tailCarry a=1+v a-k a := by
  have hm := small_middle a ha
  have hh := small_high5 a ha
  have hu := (small_parameters a ha).1
  obtain ⟨hvle,hkle,hvk,hav⟩ := small_coordinates a ha
  have hi : inlet5 a=0 := by simp [inlet5,hh]
  simp only [tailCarry,hu,Nat.add_zero,low5,hm,hi,norm_cons,norm_nil]
  omega

theorem tail_carry_zero_iff (a : Nat) (ha : a≤7) : tailCarry a=0 ↔ a=1 := by
  by_cases hlo : a≤2
  · rw [small_tail_carry a hlo]
    have hv := (small_parameters a hlo).2.2.2.2.2
    dsimp [k]
    omega
  · have hu : u a=1 := by dsimp [u]; omega
    have hw := (phase5_core_formula 4 a (by decide) ha).2.2.2.2 hu
    rw [hw]
    omega

#print axioms tail_carry_zero_iff
end V3PostRefillContinuation.Carry
