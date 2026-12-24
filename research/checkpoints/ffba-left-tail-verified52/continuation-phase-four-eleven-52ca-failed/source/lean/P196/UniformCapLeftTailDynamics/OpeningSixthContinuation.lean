import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningSixthArithmetic
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! Actual phase-four inward restrictions for the sixth-root branch.
Every scalar premise is obtained from the same accepted rows4 through9.
The physical phase-nine domain is reused, not recomputed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningSixthArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem returning_phase4_inward_domain (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=9) (hx4 : tail0 (Q 4)=5)
    (hwlo : 10≤tail2 (Q 4)) (hwhi : tail2 (Q 4)≤12) :
    (tail2 (Q 4)=10 → tail3 (Q 4)=18) ∧
    (tail2 (Q 4)=11 → tail3 (Q 4)=7 ∨ tail3 (Q 4)=16) ∧
    (tail2 (Q 4)=12 → tail3 (Q 4)≠0 ∧ tail3 (Q 4)≠1 ∧ tail3 (Q 4)≠9) := by
  let v := tail3 (Q 4)
  let w := tail2 (Q 4)
  let j := w-10
  let d4 := exitCarry (prefix4 (Q 4)) (tableFrame 4).lowIn
  let w5 := tail2 (Q 5)
  let z5 := tail1 (Q 5)
  let x5 := tail0 (Q 5)
  let k5 := exitCarry (prefix3 (Q 5)) (tableFrame 5).lowIn
  let w6 := tail2 (Q 6)
  let z6 := tail1 (Q 6)
  let x6 := tail0 (Q 6)
  let k6 := exitCarry (prefix3 (Q 6)) (tableFrame 6).lowIn
  let z7 := tail1 (Q 7)
  let x7 := tail0 (Q 7)
  let a7 := (tail2 (Q 7)+exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn)/10
  let z8 := tail1 (Q 8)
  let x8 := tail0 (Q 8)
  let a8 := (tail2 (Q 8)+exitCarry (prefix3 (Q 8)) (tableFrame 8).lowIn)/10
  let x9 := tail0 (Q 9)
  have hwlo' : 10≤w := hwlo
  have hwhi' : w≤12 := hwhi
  have hj : j≤2 := by dsimp [j]; omega
  have h4 := returning_three_tail 0 Q h hw 4 (by decide)
  change ThreeTailStep true false 14 v w (tail1 (Q 4)) (tail0 (Q 4))
    d4 w5 z5 x5 at h4
  rw [hz4,hx4] at h4
  dsimp only [ThreeTailStep] at h4
  rcases h4 with ⟨hv,hd4,hw5B,hp4,ht4⟩
  have hk4 : (v+d4)/10≤1 := by omega
  have ha4 : (w+(v+d4)/10)/10=1 := by omega
  have hwd : w/10=1 := by omega
  change w5=(w+(v+d4)/10)%10+(v+w/10)%10 at ht4
  have hw5form : w5=j+(v+d4)/10+(v+1)%10 := by
    dsimp [j]
    omega
  dsimp only [TwoTailStep] at hp4
  rcases hp4 with ⟨_,_,_,_,_,_,_,_,hx5,hz5⟩
  have hx5' := hx5 rfl
  change x5=(5+(9+(w+(v+d4)/10)/10)/10)%10+9 at hx5'
  change z5=(9+(w+(v+d4)/10)/10)%10+w%10 at hz5
  have hx5v : x5=15 := by omega
  have hz5v : z5=j := by dsimp [j]; omega
  have h5 := returning_three_tail 0 Q h hw 5 (by decide)
  change ThreeTailStep false false 10 (tail3 (Q 5)) w5 z5 x5
    (exitCarry (prefix4 (Q 5)) (tableFrame 5).lowIn) w6 z6 x6 at h5
  have hwQ5 : 4≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    omega
  have hpref5 := prefix3_exit (Q 5) hwQ5 (tableFrame 5).lowIn
  dsimp only [ThreeTailStep] at h5
  rw [←hpref5] at h5
  rcases h5 with ⟨_,_,hw6B,hp5,ht5⟩
  change w6=(w5+k5)%10+(w5+(z5+(x5+1)/10)/10)%10 at ht5
  have hhigh5 : (z5+(x5+1)/10)/10=0 := by omega
  have hw6form : w6=(w5+k5)%10+w5%10 := by
    simpa only [hhigh5,Nat.add_zero] using ht5
  dsimp only [TwoTailStep] at hp5
  rcases hp5 with ⟨_,_,_,_,hk5,_,_,_,hx6,hz6⟩
  have ha5 : (w5+k5)/10≤1 := by omega
  have hb5 : (z5+(w5+k5)/10)/10=0 := by omega
  have hx6' := hx6 rfl
  change x6=(x5+(z5+(w5+k5)/10)/10)%10+(x5+1)%10 at hx6'
  change z6=(z5+(w5+k5)/10)%10+(z5+(x5+1)/10)%10 at hz6
  have hx6v : x6=11 := by omega
  have hz6form : z6=2*j+(w5+k5)/10+1 := by omega
  have hz6B : z6≤6 := by omega
  have h6 := returning_left_two_tail 0 Q h (by omega) 6 (by decide)
  change TwoTailStep true false 2 z6 x6 w6 k6 z7 x7 at h6
  rw [hx6v] at h6
  dsimp only [TwoTailStep] at h6
  rcases h6 with ⟨_,_,_,_,hk6,_,_,_,hx7,hz7⟩
  have ha6 : (w6+k6)/10≤1 := by omega
  have hb6 : (z6+(w6+k6)/10)/10=0 := by omega
  have hhigh6 : (z6+1)/10=0 := by omega
  have hx7' := hx7 rfl
  change x7=(11+(z6+(w6+k6)/10)/10)%10+(z6+1)%10 at hx7'
  change z7=(z6+(w6+k6)/10)%10+(w6+(z6+1)/10)%10 at hz7
  have hx7form : x7=2*j+3+(w5+k5)/10 := by omega
  have hx7B : x7≤8 := by omega
  have hz7form : z7=2*j+1+(w5+k5)/10+(w6+k6)/10+w6%10 := by
    omega
  have h7 := returning_left_two_tail 0 Q h (by omega) 7 (by decide)
  change TwoTailStep false true 4 z7 x7 (tail2 (Q 7))
    (exitCarry (prefix3 (Q 7)) (tableFrame 7).lowIn) z8 x8 at h7
  dsimp only [TwoTailStep] at h7
  rcases h7 with ⟨_,hz7B,_,hw7B,hk7,_,_,hx8,_,hz8⟩
  have ha7 : a7≤1 := by dsimp [a7]; omega
  have hb7 : (z7+a7)/10≤1 := by omega
  have he7 : (x7+(z7+a7)/10)/10=0 := by omega
  change x8=(4+(x7+(z7+a7)/10)/10)%10+4 at hx8
  change z8=(x7+(z7+a7)/10)%10+x7%10 at hz8
  have hx8v : x8=8 := by omega
  have hz8form : z8=4*j+6+2*((w5+k5)/10)+(z7+a7)/10 := by omega
  have h8 := returning_left_two_tail 0 Q h (by omega) 8 (by decide)
  change TwoTailStep true false 8 z8 x8 (tail2 (Q 8))
    (exitCarry (prefix3 (Q 8)) (tableFrame 8).lowIn) (tail1 (Q 9)) x9 at h8
  rw [hx8v] at h8
  dsimp only [TwoTailStep] at h8
  rcases h8 with ⟨_,hz8B,_,hw8B,hk8,_,_,_,hx9,_⟩
  have ha8 : a8≤1 := by dsimp [a8]; omega
  have hb8 : (z8+a8)/10≤1 := by omega
  have hx9' := hx9 rfl
  have hx9form : x9=8+(z8+a8)/10+z8%10 := by
    change x9=(8+(z8+a8)/10)%10+z8%10 at hx9'
    omega
  have hd9 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨9,by decide⟩ : Fin 228)
  change x9∈UniformCapLeftTailDomains.admissibleLast 0 9 at hd9
  have hD : UniformCapLeftTailDomains.admissibleLast 0 9=[12,16] := by decide +kernel
  rw [hD] at hd9
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd9
  change (w=10 → v=18) ∧ (w=11 → v=7 ∨ v=16) ∧
    (w=12 → v≠0 ∧ v≠1 ∧ v≠9)
  refine ⟨?_,?_,?_⟩
  · intro he
    have hj0 : j=0 := by dsimp [j]; omega
    exact phase4_ten_fourth_eighteen v d4 w5 k5 w6 k6 z7 a7 z8 a8 x9
      hv hd4 hk5 hk6 ha7 ha8 (by omega) hw6form (by omega) (by omega) hx9form hd9
  · intro he
    have hj1 : j=1 := by dsimp [j]; omega
    exact phase4_eleven_fourth_domain v d4 w5 k5 w6 k6 z7 a7 z8 a8 x9
      hv hd4 hk5 hk6 ha7 ha8 (by omega) hw6form (by omega) (by omega) hx9form hd9
  · intro he
    have hj2 : j=2 := by dsimp [j]; omega
    have hn : ¬ (v=0 ∨ v=1 ∨ v=9) := by
      intro hbad
      exact phase4_twelve_small_fourth_rejected v d4 w5 k5 ((z7+a7)/10) z8 a8 x9
        hbad hd4 hk5 hb7 ha8 (by omega) (by omega) hx9form hd9
    exact ⟨fun he0 => hn (Or.inl he0),fun he1 => hn (Or.inr (Or.inl he1)),
      fun he9 => hn (Or.inr (Or.inr he9))⟩

#print axioms returning_phase4_inward_domain
end UniformCapLeftTailDynamics
