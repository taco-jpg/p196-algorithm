import P196.UniformCapLeftTailDynamics.RootEightOpeningSeed
import P196.UniformCapLeftTailDynamics.RootEightOpeningArithmetic

/-! The root-eight fifth-column restriction uses the same actual
phase-one and phase-two prefixes. No inward carry is chosen independently
of its retained source row, and no cap census is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open RootEightOpeningArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fifth_double_below_ten (v b t : Nat)
    (hc : (v+b)/10=0) (ht : t=(v+b)%10+v%10) :
    t=2*v+b := by omega

private theorem fifth_one_digit_shift (d q : Nat)
    (hd : 10≤d) (hu : d≤18) (hq : q≤1) :
    (d+q)%10=(d-10)+q := by omega

private theorem fifth_last_two_carry (q x : Nat)
    (hq : q≤1) (hx : x=1+q) (hd : x=2 ∨ x=11) : q=1 := by omega

/-- The Q1 fourth coefficient is paired with its own actual preceding
prefix4 exit. The following Q2 fourth and Q3 third use the same words. -/
theorem returning_left_root_eight_opening_fourth_pair
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    FourthPair (tail3 (Q 1))
      (exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn) := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨_,R,_,_,h1⟩ := hshape.2
  have ht1 := opening_append_tails R 8 14 8
  have hw1v : tail2 (Q 1)=8 := by rw [h1]; exact ht1.2.1
  have hz1v : tail1 (Q 1)=14 := by rw [h1]; exact ht1.2.2.1
  have hx1v : tail0 (Q 1)=8 := by rw [h1]; exact ht1.2.2.2
  obtain ⟨hk10,hw2,hz2,hx2,hz3,hx3,ha3,hz4,hx4,hx5⟩ :=
    returning_left_root_eight_opening_seed Q h P0 hroot
  let v1 := tail3 (Q 1)
  let b1 := exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn
  let v2 := tail3 (Q 2)
  let b2 := exitCarry (prefix4 (Q 2)) (tableFrame 2).lowIn
  let w3 := tail2 (Q 3)
  let k3 := exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn
  let w4 := tail2 (Q 4)
  let k4 := exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn
  let z5 := tail1 (Q 5)
  let a5 := (tail2 (Q 5)+
    exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)/10
  let x6 := tail0 (Q 6)
  have hwQ1 : 5≤(Q 1).length := by
    rw [returning_left_constant_width 0 Q h 1 (by decide)]
    exact hwidth
  have hf1 := returning_four_tail 0 Q h hwidth 1 (by decide)
  change FourTailStep false false 4 (tail4 (Q 1)) v1
    (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1))
    (exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn)
    v2 (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at hf1
  rw [hw1v,hz1v,hx1v,hw2,hz2,hx2] at hf1
  dsimp only [FourTailStep] at hf1
  rcases hf1 with ⟨_,_,_,hthree1,hv2eq⟩
  rw [←prefix4_exit (Q 1) hwQ1 (tableFrame 1).lowIn] at hthree1 hv2eq
  have hb1 : b1≤1 := hthree1.2.1
  have hin : (v1+b1)/10=0 := by
    change (tail3 (Q 1)+exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn)/10=0
    rw [←prefix3_exit (Q 1) (by omega) (tableFrame 1).lowIn]
    exact hk10
  change v2=(v1+b1)%10+v1%10 at hv2eq
  have hv2form : v2=2*v1+b1 := fifth_double_below_ten v1 b1 v2 hin hv2eq
  have hthree2 := returning_three_tail 0 Q h hwidth 2 (by decide)
  change ThreeTailStep true false 8 v2
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) b2
    w3 (tail1 (Q 3)) (tail0 (Q 3)) at hthree2
  rw [hw2,hz2,hx2] at hthree2
  dsimp only [ThreeTailStep] at hthree2
  rcases hthree2 with ⟨hv2B,hb2,_,_,hw3eq⟩
  change w3=(17+(v2+b2)/10)%10+(v2+1)%10 at hw3eq
  have hk2B : (v2+b2)/10≤1 := by omega
  have hw3form : w3=7+(v2+b2)/10+(v2+1)%10 := by
    rw [fifth_one_digit_shift 17 _ (by decide) (by decide) hk2B] at hw3eq
    exact hw3eq
  have hwQ3 : 4≤(Q 3).length := by
    rw [returning_left_constant_width 0 Q h 3 (by decide)]
    omega
  have hthree3 := returning_three_tail 0 Q h hwidth 3 (by decide)
  change ThreeTailStep false false 16 (tail3 (Q 3)) w3
    (tail1 (Q 3)) (tail0 (Q 3))
    (exitCarry (prefix4 (Q 3)) (tableFrame 3).lowIn)
    w4 (tail1 (Q 4)) (tail0 (Q 4)) at hthree3
  rw [hz3,hx3] at hthree3
  dsimp only [ThreeTailStep] at hthree3
  rw [←prefix3_exit (Q 3) hwQ3 (tableFrame 3).lowIn] at hthree3
  rcases hthree3 with ⟨_,_,_,hp3,hw4eq⟩
  change w4=(w3+k3)%10+(w3+1)%10 at hw4eq
  dsimp only [TwoTailStep] at hp3
  rcases hp3 with ⟨_,_,_,_,hk3,_,_,_,_,_⟩
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14 (tail1 (Q 4)) (tail0 (Q 4))
    w4 k4 z5 (tail0 (Q 5)) at hp4
  rw [hz4,hx4] at hp4
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,hw4B,hk4,_,_,_,_,hz5eq⟩
  have ha4B : (w4+k4)/10≤1 := by omega
  change z5=(14+(w4+k4)/10)%10+(w4+1)%10 at hz5eq
  have hz5form : z5=4+(w4+k4)/10+(w4+1)%10 := by
    rw [fifth_one_digit_shift 14 _ (by decide) (by decide) ha4B] at hz5eq
    exact hz5eq
  have hp5 := returning_left_two_tail 0 Q h (by omega) 5 (by decide)
  change TwoTailStep false false 10 z5 (tail0 (Q 5))
    (tail2 (Q 5)) (exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn)
    (tail1 (Q 6)) x6 at hp5
  rw [hx5] at hp5
  dsimp only [TwoTailStep] at hp5
  rcases hp5 with ⟨_,hz5B,_,hw5B,hk5,_,_,_,hx6eq,_⟩
  have ha5B : a5≤1 := by dsimp [a5]; omega
  have hb5B : (z5+a5)/10≤1 := by omega
  have hx6eq' := hx6eq rfl
  change x6=(10+(z5+a5)/10)%10+1 at hx6eq'
  have hx6form : x6=1+(z5+a5)/10 := by
    rw [fifth_one_digit_shift 10 _ (by decide) (by decide) hb5B] at hx6eq'
    simpa only [Nat.zero_add,Nat.add_comm] using hx6eq'
  have hD := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨6,by decide⟩ : Fin 228)
  change x6∈UniformCapLeftTailDomains.admissibleLast 0 6 at hD
  have hDv : UniformCapLeftTailDomains.admissibleLast 0 6=[2,11] := by
    decide +kernel
  rw [hDv] at hD
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hD
  have h5out : (z5+a5)/10=1 := fifth_last_two_carry _ x6 hb5B hx6form hD
  exact opening_fourth_pair v1 b1 b2 k3 k4 a5 v2 w3 w4 z5
    hb1 hb2 hk3 hk4 ha5B hin hv2form hw3form ha3 hw4eq hz5form h5out

/-- The fifth coefficient is an actual source cell because the checked
root-eight shape has width at least five. Its own prefix5 exit is kept. -/
theorem returning_left_root_eight_fifth_domain
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0) ∈ [1,2,4,6,7,8,9,10,11,13,15,16,17,18] ∧
      (tail4 (Q 0)=9 →
        exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn=0) := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨P,_,_,h0,_⟩ := hshape.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [h0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  let n := tail4 (Q 0)
  let delta := exitCarry (prefix5 (Q 0)) (tableFrame 0).lowIn
  let v := tail3 (Q 1)
  let b := exitCarry (prefix4 (Q 1)) (tableFrame 1).lowIn
  have hf0 := returning_four_tail 0 Q h hwidth 0 (by decide)
  change FourTailStep true false 2 n
    (tail3 (Q 0)) (tail2 (Q 0)) (tail1 (Q 0)) (tail0 (Q 0)) delta
    v (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1)) at hf0
  rw [hv0,hw0,hz0,hx0] at hf0
  dsimp only [FourTailStep] at hf0
  rcases hf0 with ⟨hn,hd,_,_,hout⟩
  change v=(0+(n+delta)/10)%10+n%10 at hout
  have hquot : (n+delta)/10≤1 := by omega
  have hout' : v=(n+delta)/10+n%10 := by
    have hsmall : (n+delta)/10<10 := Nat.lt_of_le_of_lt hquot (by decide : 1<10)
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hsmall] using hout
  have ht1 := returning_three_tail 0 Q h hwidth 1 (by decide)
  change ThreeTailStep false false 4 v
    (tail2 (Q 1)) (tail1 (Q 1)) (tail0 (Q 1)) b
    (tail2 (Q 2)) (tail1 (Q 2)) (tail0 (Q 2)) at ht1
  have hb : b≤1 := ht1.2.1
  have hp := returning_left_root_eight_opening_fourth_pair Q h P0 hroot
  exact opening_fifth_domain n delta v b hn hd hb hout' hp

theorem checked_left_root_eight_fifth_domain
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[8,6,2]) :
    tail4 (rowFn rows 0) ∈ [1,2,4,6,7,8,9,10,11,13,15,16,17,18] ∧
      (tail4 (rowFn rows 0)=9 →
        exitCarry (prefix5 (rowFn rows 0)) (tableFrame 0).lowIn=0) :=
  returning_left_root_eight_fifth_domain (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_opening_fourth_pair
#print axioms returning_left_root_eight_fifth_domain
#print axioms checked_left_root_eight_fifth_domain
end UniformCapLeftTailDynamics
