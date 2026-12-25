import P196.UniformSixRelaxationProbe.SharedPredecessorSix

/-!
Seven exact negative support obligations from the original saved-six result.
The imported Supported predicate is unchanged: all five bounded coefficient/
inlet pairs, five quotients, three observed updates, two hidden intervals,
two hidden odd updates, and both extremal guards remain in each statement.
The proof uses local two-variable arithmetic implications, not the bounded
existential decider, a support search, or any hidden periodicity assumption.
-/
namespace UniformSixRelaxationProbe.OriginalSavedSixNegativeSupport

open SharedPredecessorSix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem middle_twelve (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 1=(v+k)/10) (_he : 7=5+v%10) : v=12 := by
  omega

private theorem middle_ten (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 1=(v+k)/10) (_he : 0=v%10) : v=10 := by
  omega

private theorem tail_five_high (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 12=6+(v+1)%10) : v=5 := by
  omega

private theorem tail_zero_two (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 2=2+v%10) : v=0 := by
  omega

private theorem middle_zero (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 2=1+(v+1)%10) : v=0 := by
  omega

private theorem middle_two (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 4=1+(v+1)%10) : v=2 := by
  omega

private theorem tail_zero_four (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 4=4+v%10) : v=0 := by
  omega

private theorem tail_four (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 12=8+v%10) : v=4 := by
  omega

private theorem tail_five_low (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10) (_he : 13=8+v%10) : v=5 := by
  omega

private theorem odd_low_twelve (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10)
    (_he : 12=(v+k)%10+(v+1)%10) : v=5 := by
  omega

private theorem odd_low_ten (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 0=(v+k)/10)
    (_he : 10=(v+k)%10+(v+1)%10) : v=4 := by
  omega

private theorem odd_high_zero (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 1=(v+k)/10)
    (_he : 0=(v+k)%10+v%10) : v=10 := by
  omega

private theorem odd_high_two (v k : Nat) (_hv : v<19) (_hk : k<2)
    (_hl : 1=(v+k)/10)
    (_he : 2=(v+k)%10+v%10) : v=11 := by
  omega

private theorem fall_eleven_impossible (v k : Nat)
    (_hv : v<19) (_hk : k<2) (_hl : 1=(v+k)/10)
    (_hupper : v<=11) (_he : 5=(v+k)%10+v%10) : False := by
  omega

private theorem fall_nine_impossible (v k : Nat)
    (_hv : v<19) (_hk : k<2) (_hl : 1=(v+k)/10)
    (_hupper : v<=9) (_he : 0=(v+k)%10+v%10) : False := by
  omega

private theorem rise_one_impossible (v k : Nat)
    (_hv : v<19) (_hk : k<2) (_hl : 0=(v+k)/10)
    (_hlower : 1<=v) (_he : 0=(v+k)%10+v%10) : False := by
  omega

private theorem rise_three_impossible (v k : Nat)
    (_hv : v<19) (_hk : k<2) (_hl : 0=(v+k)/10)
    (_hlower : 3<=v) (_he : (v+k)%10+v%10<=5) : False := by
  omega

private theorem forbidden_fall_twelve (a0 h0 : Nat) :
    ¬ Supported a0 12 4 7 16 12 1 0 1 1 0 h0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨_v0,_hv0,_k0,_hk0,
    v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    _hl0,hl1,hl2,hl3,hl4,_he01,he23,he45,
    _hlo01,_hhi01,he12,_hlo23,_hhi23,he34,_hrise,hfall⟩
  change 7=5+v2%10 at he23
  change 12=6+(v4+1)%10 at he45
  have ev2 : v2=12 := middle_twelve v2 k2 hv2 hk2 hl2 he23
  have ev4 : v4=5 := tail_five_high v4 k4 hv4 hk4 hl4 he45
  rw [ev2] at he12
  have ev1 : v1=5 := odd_low_twelve v1 k1 hv1 hk1 hl1 he12
  rw [ev1,ev2] at hfall
  have hupper : v3<=11 := hfall (by decide) (by decide) (by decide)
  exact fall_eleven_impossible v3 k3 hv3 hk3 hl3 hupper
    (by simpa only [ev4,Nat.add_zero] using he34)

private theorem forbidden_fall_ten (a0 h0 : Nat) :
    ¬ Supported a0 9 9 0 2 2 1 0 1 1 0 h0 1 0 0 0 := by
  intro hs
  rcases hs with ⟨_v0,_hv0,_k0,_hk0,
    v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    _hl0,hl1,hl2,hl3,hl4,_he01,he23,he45,
    _hlo01,_hhi01,he12,_hlo23,_hhi23,he34,_hrise,hfall⟩
  change 0=0+v2%10 at he23
  rw [Nat.zero_add] at he23
  change 2=2+v4%10 at he45
  have ev2 : v2=10 := middle_ten v2 k2 hv2 hk2 hl2 he23
  have ev4 : v4=0 := tail_zero_two v4 k4 hv4 hk4 hl4 he45
  rw [ev2] at he12
  have ev1 : v1=4 := odd_low_ten v1 k1 hv1 hk1 hl1 he12
  rw [ev1,ev2] at hfall
  have hupper : v3<=9 := hfall (by decide) (by decide) (by decide)
  exact fall_nine_impossible v3 k3 hv3 hk3 hl3 hupper
    (by simpa only [ev4,Nat.add_zero] using he34)

/-- First unique tuple; original pairs 281->1071 and 304->1071. -/
theorem not_supported_00 :
    ¬ Supported 6 12 4 7 16 12 1 0 1 1 0 0 1 0 0 1 := by
  exact forbidden_fall_twelve 6 0

/-- Second unique tuple; original pairs 691->1071 and 709->1071. -/
theorem not_supported_01 :
    ¬ Supported 15 12 4 7 16 12 1 0 1 1 0 1 1 0 0 1 := by
  exact forbidden_fall_twelve 15 1

/-- Third unique tuple; original pairs 1320->1986 and 1366->1986. -/
theorem not_supported_02 :
    ¬ Supported 4 9 9 0 2 2 1 0 1 1 0 0 1 0 0 0 := by
  exact forbidden_fall_ten 4 0

/-- Fourth unique tuple; original pairs 1639->1986 and 1701->1986. -/
theorem not_supported_03 :
    ¬ Supported 13 9 9 0 2 2 1 0 1 1 0 1 1 0 0 0 := by
  exact forbidden_fall_ten 13 1

/-- Fifth unique tuple; original pair 2433->2559. -/
theorem not_supported_04 :
    ¬ Supported 15 5 11 2 4 4 0 1 0 0 0 1 0 1 0 0 := by
  intro hs
  rcases hs with ⟨_v0,_hv0,_k0,_hk0,
    v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    _hl0,hl1,hl2,hl3,hl4,_he01,he23,he45,
    _hlo01,_hhi01,he12,_hlo23,_hhi23,he34,hrise,_hfall⟩
  change 2=1+(v2+1)%10 at he23
  change 4=4+v4%10 at he45
  have ev2 : v2=0 := middle_zero v2 k2 hv2 hk2 hl2 he23
  have ev4 : v4=0 := tail_zero_four v4 k4 hv4 hk4 hl4 he45
  rw [ev2] at he12
  have ev1 : v1=10 := odd_high_zero v1 k1 hv1 hk1 hl1
    (by simpa only [Nat.add_zero] using he12)
  rw [ev1,ev2] at hrise
  have hlower : 1<=v3 := hrise (by decide) (by decide) (by decide)
  exact rise_one_impossible v3 k3 hv3 hk3 hl3 hlower
    (by simpa only [ev4,Nat.add_zero] using he34)

/-- Sixth unique tuple; original pair 2435->2566. -/
theorem not_supported_05 :
    ¬ Supported 15 5 11 4 8 12 0 1 0 0 0 1 0 1 0 0 := by
  intro hs
  rcases hs with ⟨_v0,_hv0,_k0,_hk0,
    v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    _hl0,hl1,hl2,hl3,hl4,_he01,he23,he45,
    _hlo01,_hhi01,he12,_hlo23,_hhi23,he34,hrise,_hfall⟩
  change 4=1+(v2+1)%10 at he23
  change 12=8+v4%10 at he45
  have ev2 : v2=2 := middle_two v2 k2 hv2 hk2 hl2 he23
  have ev4 : v4=4 := tail_four v4 k4 hv4 hk4 hl4 he45
  rw [ev2] at he12
  have ev1 : v1=11 := odd_high_two v1 k1 hv1 hk1 hl1
    (by simpa only [Nat.add_zero] using he12)
  rw [ev1,ev2] at hrise
  have hlower : 3<=v3 := hrise (by decide) (by decide) (by decide)
  have hsmall : (v3+k3)%10+v3%10<=5 := by
    calc
      (v3+k3)%10+v3%10 = v4 := by
        simpa only [Nat.add_zero] using he34.symm
      _ = 4 := ev4
      _ <= 5 := by decide
  exact rise_three_impossible v3 k3 hv3 hk3 hl3 hlower hsmall

/-- Seventh unique tuple; original pair 2435->2567. -/
theorem not_supported_06 :
    ¬ Supported 15 5 11 4 8 13 0 1 0 0 0 1 0 1 0 0 := by
  intro hs
  rcases hs with ⟨_v0,_hv0,_k0,_hk0,
    v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    _hl0,hl1,hl2,hl3,hl4,_he01,he23,he45,
    _hlo01,_hhi01,he12,_hlo23,_hhi23,he34,hrise,_hfall⟩
  change 4=1+(v2+1)%10 at he23
  change 13=8+v4%10 at he45
  have ev2 : v2=2 := middle_two v2 k2 hv2 hk2 hl2 he23
  have ev4 : v4=5 := tail_five_low v4 k4 hv4 hk4 hl4 he45
  rw [ev2] at he12
  have ev1 : v1=11 := odd_high_two v1 k1 hv1 hk1 hl1
    (by simpa only [Nat.add_zero] using he12)
  rw [ev1,ev2] at hrise
  have hlower : 3<=v3 := hrise (by decide) (by decide) (by decide)
  have hsmall : (v3+k3)%10+v3%10<=5 := by
    calc
      (v3+k3)%10+v3%10 = v4 := by
        simpa only [Nat.add_zero] using he34.symm
      _ = 5 := ev4
      _ <= 5 := Nat.le_refl _
  exact rise_three_impossible v3 k3 hv3 hk3 hl3 hlower hsmall

#print axioms not_supported_00
#print axioms not_supported_01
#print axioms not_supported_02
#print axioms not_supported_03
#print axioms not_supported_04
#print axioms not_supported_05
#print axioms not_supported_06

end UniformSixRelaxationProbe.OriginalSavedSixNegativeSupport
