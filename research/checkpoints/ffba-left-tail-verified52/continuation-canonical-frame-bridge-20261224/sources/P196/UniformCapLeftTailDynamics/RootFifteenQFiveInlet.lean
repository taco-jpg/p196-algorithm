import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseOne
import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseTwo
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! The q=5 alternative retains the actual phase-one prefix inlet.
Its phase-three and phase-four pair equations force that inlet to zero.
This supplies the missing hypothesis of RootFifteenQFive; no change to
the returning family or freely chosen inward carry is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem qfive_pair_inlet_zero
    (k w3 k3 w4 k4 z4 x4 z5 x5 : Nat) (hk : k≤1)
    (h3 : TwoTailStep false false 16 (6+k) 12 w3 k3 z4 x4)
    (h4 : TwoTailStep true false 14 z4 x4 w4 k4 z5 x5)
    (hd5 : x5=10 ∨ x5=15) : k=0 := by
  dsimp only [TwoTailStep] at h3
  rcases h3 with ⟨_,_,_,hw3,hk3,_,_,_,hx4,hz4⟩
  let a := (w3+k3)/10
  have ha : a≤1 := by dsimp only [a]; omega
  have hb : (6+k+a)/10=0 := by omega
  have hl : 6+k+a<10 := by omega
  have hr : 6+k+1<10 := by omega
  have hx4' := hx4 rfl
  change x4=(12+(6+k+a)/10)%10+3 at hx4'
  rw [hb] at hx4'
  change x4=5 at hx4'
  change z4=(6+k+a)%10+(6+k+1)%10 at hz4
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] at hz4
  have hz4' : z4=13+2*k+a := by omega
  dsimp only [TwoTailStep] at h4
  rcases h4 with ⟨_,_,_,hw4,hk4,_,_,_,hx5,_⟩
  let c := (w4+k4)/10
  have hc : c≤1 := by dsimp only [c]; omega
  have hb4 : (z4+c)/10=1 := by rw [hz4']; omega
  have hm4 : z4%10=3+2*k+a := by rw [hz4']; omega
  have hx5' := hx5 rfl
  change x5=(x4+(z4+c)/10)%10+(z4+(x4+1)/10)%10 at hx5'
  rw [hx4',hb4] at hx5'
  change x5=6+z4%10 at hx5'
  rw [hm4] at hx5'
  omega

/-- For an actual phase-one suffix[5,12,8], the exit of its entire
preceding prefix is zero. Width four is explicit and is sufficient for
the already checked phase-one third-output extraction. -/
theorem returning_phase1_five_inlet_zero (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 4≤(Q 0).length)
    (R : List Nat) (hs1 : Q 1=R++[5,12,8]) :
    exitCarry R (tableFrame 1).lowIn=0 := by
  let k1 := exitCarry R (tableFrame 1).lowIn
  let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
  have hc1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at hc1
  rw [hs1] at hc1
  have hpR : bounded R := by
    intro a ha
    exact hc1.1 a (List.mem_append_left _ (List.mem_append_left _ ha))
  have hk1 : k1≤1 :=
    exit_bound R (tableFrame 1).lowIn (table_shape 1 (by decide)).lowIn hpR
  have htriple := returning_phase1_triple Q h hwidth R 5 hs1
  change tail2 (Q 2)=(5+k1)%10+6 ∧
    tail1 (Q 2)=4+(5+k1)/10 ∧ tail0 (Q 2)=17 at htriple
  have hc : (5+k1)/10=0 := by omega
  have hm : (5+k1)%10=5+k1 := Nat.mod_eq_of_lt (by omega)
  rw [hc,hm] at htriple
  have hw2 : tail2 (Q 2)=11+k1 := by
    have he := htriple.1
    omega
  have hz2 : tail1 (Q 2)=4 := htriple.2.1
  have hx2 : tail0 (Q 2)=17 := htriple.2.2
  have hp2 := returning_phase2_pair_formula Q h (by omega) 0 (by decide)
    (by simpa only [Nat.add_zero] using hz2) hx2
  change k2≤1 ∧ tail0 (Q 3)=12 ∧
    tail1 (Q 3)=4+(tail2 (Q 2)+k2)/10+tail2 (Q 2)%10 at hp2
  obtain ⟨hk2,hx3,hz3⟩ := hp2
  rw [hw2] at hz3
  have hc2 : (11+k1+k2)/10=1 := by omega
  have hm2 : (11+k1)%10=1+k1 := by omega
  rw [hc2,hm2] at hz3
  have hz3' : tail1 (Q 3)=6+k1 := by omega
  have hp3 := returning_left_two_tail 0 Q h (by omega) 3 (by decide)
  change TwoTailStep false false 16
    (tail1 (Q 3)) (tail0 (Q 3)) (tail2 (Q 3))
    (exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)
    (tail1 (Q 4)) (tail0 (Q 4)) at hp3
  rw [hz3',hx3] at hp3
  have hp4 := returning_left_two_tail 0 Q h (by omega) 4 (by decide)
  change TwoTailStep true false 14
    (tail1 (Q 4)) (tail0 (Q 4)) (tail2 (Q 4))
    (exitCarry (prefix3 (Q 4)) (tableFrame 4).lowIn)
    (tail1 (Q 5)) (tail0 (Q 5)) at hp4
  have hD := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨5,by decide⟩ : Fin 228)
  change tail0 (Q 5)∈UniformCapLeftTailDomains.admissibleLast 0 5 at hD
  have hd : UniformCapLeftTailDomains.admissibleLast 0 5=[10,15] := by
    decide +kernel
  rw [hd] at hD
  have hd5 : tail0 (Q 5)=10 ∨ tail0 (Q 5)=15 := by
    simpa only [List.mem_cons,List.mem_singleton,List.mem_nil_iff,or_false] using hD
  exact qfive_pair_inlet_zero k1 _ _ _ _ _ _ _ _ hk1 hp3 hp4 hd5

#print axioms returning_phase1_five_inlet_zero
end UniformCapLeftTailDynamics
