import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningElevenFifthArithmetic
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! Factor the actual phase-four through phase-ten derivation once.
The two contradictory prefix ports belong to the same returning words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningThirdInternal OpeningSixthInternal
open OpeningElevenFifthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem late_actual_ports
    (k6 k7 k8 a9 w7 w8 z9 x10 : Nat)
    (hk6 : k6≤1) (hk7 : k7≤1) (hk8 : k8≤1) (ha9 : a9≤1)
    (hw7 : w7=(9+k6)%10+9)
    (hw8 : w8=6+2*k6+(w7+k7)/10)
    (hz9 : z9=(13+(w8+k8)/10)%10+(w8+1)%10)
    (hx10 : x10=(12+(z9+a9)/10)%10+3)
    (hd10 : x10=5 ∨ x10=14) : k6=1 ∧ k7=1 := by
  have hc6 : k6=0 ∨ k6=1 := by omega
  rcases hc6 with rfl|rfl
  · have h7 : w7=18 := by simpa using hw7
    have hA : (w7+k7)/10=1 := by omega
    have h8 : w8=7 := by omega
    have hB : (w8+k8)/10=0 := by omega
    have hz : z9=11 := by omega
    have hC : (z9+a9)/10=1 := by omega
    have hx : x10=6 := by omega
    omega
  · have h7 : w7=9 := by simpa using hw7
    have hc7 : k7=0 ∨ k7=1 := by omega
    rcases hc7 with rfl|rfl
    · have hA : (w7+0)/10=0 := by omega
      have h8 : w8=8 := by omega
      have hB : (w8+k8)/10=0 := by omega
      have hz : z9=12 := by omega
      have hC : (z9+a9)/10=1 := by omega
      have hx : x10=6 := by omega
      omega
    · exact ⟨rfl,rfl⟩

theorem returning_phase4_eleven_incompatible_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n v : Nat)
    (hrow : Q 4=P++[n,v,11,9,5]) (hv : v=7 ∨ v=16) :
    ∃ P6 P7 : List Nat,
      Q 6=P6++[9,9,4,11] ∧ exitCarry P6 0=1 ∧
      Q 7=P7++[9,14,6] ∧ exitCarry P7 0=1 := by
  have hw4 : 5≤(Q 4).length := by
    rw [hrow]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw : 5≤(Q 0).length := by
    rw [returning_left_constant_width 0 Q h 4 (by decide)] at hw4
    exact hw4
  have hwidth (t : Nat) (ht : t<228) : 5≤(Q t).length := by
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  let a := exitCarry P (tableFrame 4).lowIn
  let v5 := tail3 (Q 5)
  let w5 := tail2 (Q 5)
  let z5 := tail1 (Q 5)
  let x5 := tail0 (Q 5)
  let b5 := exitCarry (prefix4 (Q 5)) (tableFrame 5).lowIn
  let k5 := exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn
  let v6 := tail3 (Q 6)
  let w6 := tail2 (Q 6)
  let z6 := tail1 (Q 6)
  let x6 := tail0 (Q 6)
  let k6 := exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn
  let w7 := tail2 (Q 7)
  let z7 := tail1 (Q 7)
  let x7 := tail0 (Q 7)
  let k7 := exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn
  let w8 := tail2 (Q 8)
  let z8 := tail1 (Q 8)
  let x8 := tail0 (Q 8)
  let k8 := exitCarry (prefix3 (Q 8)) (tableFrame 8).lowIn
  let a7 := (w7+k7)/10
  let a8 := (w8+k8)/10
  let z9 := tail1 (Q 9)
  let x9 := tail0 (Q 9)
  let a9 := (tail2 (Q 9)+exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn)/10
  let x10 := tail0 (Q 10)
  have htail :
      prefix5 (Q 4)=P ∧ tail4 (Q 4)=n ∧ tail3 (Q 4)=v ∧
      tail2 (Q 4)=11 ∧ tail1 (Q 4)=9 ∧ tail0 (Q 4)=5 := by
    rw [hrow]
    simp [prefix5,prefix4,tail4,tail3,prefix3,tail0,tail1,tail2,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have h4 := returning_four_tail 0 Q h hw 4 (by decide)
  change FourTailStep true false 14 (tail4 (Q 4)) (tail3 (Q 4))
    (tail2 (Q 4)) (tail1 (Q 4)) (tail0 (Q 4))
    (exitCarry (prefix5 (Q 4)) (tableFrame 4).lowIn) v5 w5 z5 x5 at h4
  rw [htail.1,htail.2.1,htail.2.2.1,htail.2.2.2.1,
    htail.2.2.2.2.1,htail.2.2.2.2.2] at h4
  dsimp only [FourTailStep] at h4
  rcases h4 with ⟨hn,ha,hv5B,ht4,hv5form⟩
  change v5=(v+(n+a)/10)%10+(n+(v+1)/10)%10 at hv5form
  dsimp only [ThreeTailStep] at ht4
  rcases ht4 with ⟨hvB,hbeta,hw5B,hp4,hw5form⟩
  change w5=(11+(v+(n+a)/10)/10)%10+(v+1)%10 at hw5form
  have hk4 : (v+(n+a)/10)/10≤1 := by omega
  have ha4 : (11+(v+(n+a)/10)/10)/10=1 := by omega
  have hw59 : w5=9 := by
    rcases hv with he|he <;> rw [he] at hw5form <;> omega
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,_,_,_,_,_,hx5,hz5⟩
  have hx5' := hx5 rfl
  change x5=(5+(9+(11+(v+(n+a)/10)/10)/10)/10)%10+9 at hx5'
  change z5=(9+(11+(v+(n+a)/10)/10)/10)%10+1 at hz5
  have hx515 : x5=15 := by omega
  have hz51 : z5=1 := by omega
  have hq5 := hwidth 5 (by decide)
  have hpref45 := prefix4_exit (Q 5) hq5 (tableFrame 5).lowIn
  have hpref35 := prefix3_exit (Q 5) (Nat.le_trans (by decide : 4≤5) hq5)
    (tableFrame 5).lowIn
  have hk5form : k5=(v5+b5)/10 := hpref35
  have hf5 := returning_four_tail 0 Q h hw 5 (by decide)
  change FourTailStep false false 10 (tail4 (Q 5)) v5 w5 z5 x5
    (exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn) v6 w6 z6 x6 at hf5
  rw [hw59,hz51,hx515] at hf5
  dsimp only [FourTailStep] at hf5
  rw [←hpref45] at hf5
  rcases hf5 with ⟨_,_,hv6B,_,hv6form⟩
  change v6=(v5+b5)%10+v5%10 at hv6form
  have ht5 := returning_three_tail 0 Q h hw 5 (by decide)
  change ThreeTailStep false false 10 v5 w5 z5 x5 b5 w6 z6 x6 at ht5
  rw [hw59,hz51,hx515] at ht5
  dsimp only [ThreeTailStep] at ht5
  rw [←hpref35] at ht5
  rcases ht5 with ⟨_,hb5,hw6B,hp5,hw6form⟩
  change w6=(9+k5)%10+9 at hw6form
  dsimp only [TwoTailStep] at hp5
  rcases hp5 with ⟨_,_,_,_,hk5,_,_,_,hx6,hz6⟩
  have hx6' := hx6 rfl
  change x6=(15+(1+(9+k5)/10)/10)%10+6 at hx6'
  change z6=(1+(9+k5)/10)%10+2 at hz6
  have ha5 : (9+k5)/10=k5 := by omega
  have hx611 : x6=11 := by omega
  have hz6form : z6=3+k5 := by omega
  have hz6hi : z6≤4 := by omega
  have hq6 := hwidth 6 (by decide)
  have hpref36 := prefix3_exit (Q 6) (Nat.le_trans (by decide : 4≤5) hq6)
    (tableFrame 6).lowIn
  have ht6 := returning_three_tail 0 Q h hw 6 (by decide)
  change ThreeTailStep true false 2 v6 w6 z6 x6
    (exitCarry (prefix4 (Q 6)) (tableFrame 6).lowIn) w7 z7 x7 at ht6
  rw [hx611] at ht6
  dsimp only [ThreeTailStep] at ht6
  rw [←hpref36] at ht6
  rcases ht6 with ⟨_,hb6,hw7B,hp6,hw7form⟩
  change w7=(w6+k6)%10+(v6+(w6+(z6+1)/10)/10)%10 at hw7form
  have hhigh6 : (z6+1)/10=0 := by omega
  rw [hhigh6,Nat.add_zero] at hw7form
  dsimp only [TwoTailStep] at hp6
  rcases hp6 with ⟨_,_,_,_,hk6,_,_,_,hx7,hz7⟩
  have ha6 : (w6+k6)/10≤1 := by omega
  have hx7' := hx7 rfl
  change x7=(11+(z6+(w6+k6)/10)/10)%10+(z6+1)%10 at hx7'
  change z7=(z6+(w6+k6)/10)%10+(w6+(z6+1)/10)%10 at hz7
  have hx7form : x7=5+k5 := by omega
  have hx7hi : x7≤6 := by omega
  have hz7form : z7=3+k5+(w6+k6)/10+w6%10 := by omega
  have hq7 := hwidth 7 (by decide)
  have hpref37 := prefix3_exit (Q 7) (Nat.le_trans (by decide : 4≤5) hq7)
    (tableFrame 7).lowIn
  have ht7 := returning_three_tail 0 Q h hw 7 (by decide)
  change ThreeTailStep false true 4 (tail3 (Q 7)) w7 z7 x7
    (exitCarry (prefix4 (Q 7)) (tableFrame 7).lowIn) w8 z8 x8 at ht7
  dsimp only [ThreeTailStep] at ht7
  rw [←hpref37] at ht7
  rcases ht7 with ⟨_,_,hw8B,hp7,hw8form⟩
  change w8=(z7+(w7+k7)/10)%10+(z7+x7/10)%10 at hw8form
  have hhigh7 : x7/10=0 := by omega
  rw [hhigh7,Nat.add_zero] at hw8form
  change w8=(z7+a7)%10+z7%10 at hw8form
  dsimp only [TwoTailStep] at hp7
  rcases hp7 with ⟨_,hz7B,_,_,hk7,hz8B,_,hx8,_,hz8⟩
  have ha7 : a7≤1 := by dsimp [a7]; omega
  have hb7 : (z7+a7)/10≤1 := by omega
  change x8=(4+(x7+(z7+a7)/10)/10)%10+4 at hx8
  change z8=(x7+(z7+a7)/10)%10+x7%10 at hz8
  have hx88 : x8=8 := by omega
  have hz8form : z8=10+2*k5+(z7+a7)/10 := by omega
  have hp8 := returning_left_two_tail 0 Q h (by omega) 8 (by decide)
  change TwoTailStep true false 8 z8 x8 w8 k8 z9 x9 at hp8
  rw [hx88] at hp8
  dsimp only [TwoTailStep] at hp8
  rcases hp8 with ⟨_,_,_,_,hk8,hz9B,_,_,hx9,hz9⟩
  have ha8 : a8≤1 := by dsimp [a8]; omega
  have hb8 : (z8+a8)/10≤1 := by omega
  have hx9' := hx9 rfl
  change x9=(8+(z8+a8)/10)%10+z8%10 at hx9'
  change z9=(z8+a8)%10+(w8+z8/10)%10 at hz9
  have hx9form : x9=8+(z8+a8)/10+z8%10 := by omega
  have hd9 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  change x9∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd9
  have hD9 : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  rw [hD9] at hd9
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd9
  have hk51 := third_inlet_one k5 k6 a7 a8 w6 z7 z8 x9
    hk5 hk6 ha7 ha8 hw6form hz7form hz8form hx9form hd9
  have hw69 : w6=9 := by omega
  have hz7exact : z7=13+k6 := by omega
  have hx76 : x7=6 := by omega
  have hz813 : z8=13 := by omega
  have hx912 : x9=12 := by omega
  rw [hw69] at hw7form
  change w7=(9+k6)%10+v6%10 at hw7form
  have hw8exact : w8=6+2*k6+a7 := by omega
  rw [hz813] at hz9
  change z9=(13+(w8+k8)/10)%10+(w8+1)%10 at hz9
  have hp9 := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  change TwoTailStep false false 16 z9 x9 (tail2 (Q 9))
    (exitCarry (prefix3 (Q 9)) (tableFrame 9).lowIn) (tail1 (Q 10)) x10 at hp9
  rw [hx912] at hp9
  dsimp only [TwoTailStep] at hp9
  rcases hp9 with ⟨_,_,_,hw9B,hk9,_,_,_,hx10,_⟩
  have ha9 : a9≤1 := by dsimp [a9]; omega
  have hx10' := hx10 rfl
  change x10=(12+(z9+a9)/10)%10+3 at hx10'
  have hd10 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨10,by decide⟩ : Fin 228)
  change x10∈UniformCapLeftTailDomains.admissibleLast 0 10 at hd10
  have hD10 : UniformCapLeftTailDomains.admissibleLast 0 10=[5,14] := by decide +kernel
  rw [hD10] at hd10
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd10
  have hv69 := late_fourth_nine v6 k6 k7 k8 a9 w7 w8 z9 x10
    hv6B hw7B hk6 hk7 hk8 ha9 hw7form hw8exact hz9 hx10' hd10
  have hports := late_actual_ports k6 k7 k8 a9 w7 w8 z9 x10
    hk6 hk7 hk8 ha9 (by simpa only [hv69] using hw7form)
    hw8exact hz9 hx10' hd10
  have hw79 : w7=9 := by
    rw [hports.1,hv69] at hw7form
    simpa using hw7form
  have hz64 : z6=4 := by omega
  have hz714 : z7=14 := by omega
  have hs6 := split_four (Q 6) (Nat.le_trans (by decide : 4≤5) hq6)
  change Q 6=prefix4 (Q 6)++[v6,w6,z6,x6] at hs6
  rw [hv69,hw69,hz64,hx611] at hs6
  have hs7 := opening_split_three (Q 7) (Nat.le_trans (by decide : 3≤5) hq7)
  change Q 7=prefix3 (Q 7)++[w7,z7,x7] at hs7
  rw [hw79,hz714,hx76] at hs7
  have hin6 : exitCarry (prefix4 (Q 6)) 0=1 := by
    change k6=(v6+exitCarry (prefix4 (Q 6)) 0)/10 at hpref36
    change exitCarry (prefix4 (Q 6)) 0≤1 at hb6
    rw [hports.1,hv69] at hpref36
    omega
  exact ⟨prefix4 (Q 6),prefix3 (Q 7),hs6,hin6,hs7,hports.2⟩

#print axioms returning_phase4_eleven_incompatible_ports
end UniformCapLeftTailDynamics
