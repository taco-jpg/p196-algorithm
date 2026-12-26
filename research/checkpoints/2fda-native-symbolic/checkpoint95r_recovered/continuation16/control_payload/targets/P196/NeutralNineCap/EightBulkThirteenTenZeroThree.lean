import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction

/-! A further restriction in the surviving zero/three branch. The same
actual final row that produces [0,3,13,10,1,4] cannot produce a zero
immediately before it. No independent cap or shortened return is used. -/
namespace NeutralNineCap.EightBulkThirteenTenZeroThree
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "zeroThreeClosingOddFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.odd_five_image))

private theorem split_pair (W : List Nat) (hW : 2≤W.length) :
    ∃ V E D, W=V++[E,D] := by
  rcases List.eq_nil_or_concat W with hw|⟨Q,D,hw⟩
  · simp only [hw,List.length_nil] at hW
    omega
  · rw [List.concat_eq_append] at hw
    have hQ : 0<Q.length := by
      rw [hw,List.length_append] at hW
      change 2≤Q.length+1 at hW
      omega
    rcases List.eq_nil_or_concat Q with hq|⟨V,E,hq⟩
    · simp only [hq,List.length_nil] at hQ
      omega
    · rw [List.concat_eq_append] at hq
      exact ⟨V,E,D,by simpa only [hq,List.append_assoc,List.singleton_append] using hw⟩

private theorem zero_three_inverse (E D n : Nat)
    (hE : E≤18) (hn : n≤1)
    (hzero : (E+n)%10+E%10=0)
    (hthree : 2*D+(E+n)/10=3) :
    E=10 ∧ D=1 ∧ n=0 := by
  have hmod : E%10=0 := by omega
  have hEopts : E=0 ∨ E=10 := by omega
  rcases hEopts with h0|h10
  · have hd : (E+n)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hd : (E+n)/10=1 := by omega
    have hm : (E+n)%10=n := by omega
    exact ⟨h10,by omega,by omega⟩

private theorem preceding_odd_image (s m : Nat)
    (hreset : s+m<10) :
    oddTail [s,10,1,6,15,0] m 2=
      [(s+m)%10+(s+1)%10,0,3,13,10,1,4] := by
  have hq : (s+m)/10=0 := Nat.div_eq_of_lt hreset
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem preceding_output_positive (s m : Nat)
    (hreset : s+m<10) :
    0<(s+m)%10+(s+1)%10 := by
  have hm : (s+m)%10=s+m := Nat.mod_eq_of_lt hreset
  by_cases hs9 : s=9
  · have hsmod : (s+1)%10=0 := by rw [hs9] <;> rfl
    omega
  · have hs8 : s≤8 := by omega
    have hsmod : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    omega

/-- The genuine last odd window forces a positive predecessor before
the surviving [0,3,13,10,1,4] root suffix. The two overlapping suffix
splits use the same actual row and the same prefix exit. -/
theorem returning_full_zero_three_predecessor_positive
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat)
    (hroot : word 0++R 0=P0++[x,0,3,13,10,1,4]) : 0<x := by
  obtain ⟨_hXb,hYb,_hYend,_he,ho⟩ := tenProfileClosingWindows k R hk h
  let Y := word (304*k-1)++R (304*k-1)
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨_P,W,_r,_hX,hY,_hr,hW0⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[x,0,3]) 0 (by decide) (by
        simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change Y=W++[6,15,0] at hY
  have hw : word (304*k-1)=[4,10,7,12,13,11,5,7] := by
    have hm : (304*k-1)%304=303 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hYlen : 8≤Y.length := by
    dsimp only [Y]
    rw [hw]
    simp
  have hWlen : 5≤W.length := by
    have hl := congrArg List.length hY
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨V,E,D,hW⟩ := split_pair W (by omega)
  have hY5 : Y=V++[E,D,6,15,0] := by
    simpa only [hW,List.append_assoc,List.cons_append,List.nil_append] using hY
  have hE : E≤18 := hYb E (by change E∈Y; rw [hY5]; simp)
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY5]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hreset : D+(E+n)/10<10 := by
    rw [hW,exit_append] at hW0
    change (D+(E+n)/10)/10=0 at hW0
    omega
  obtain ⟨U,hwO⟩ := odd_window_split V [E,D,6,15,0] 0 2
  have hraw : U++[(E+n)%10+E%10,2*D+(E+n)/10,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY5] using ho)
    change U++oddTail [E,D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [zeroThreeClosingOddFive E D n hreset] at hh
    exact hh
  have hpair : (U++[(E+n)%10+E%10])++[2*D+(E+n)/10]=
      ((([9]++P0)++[x])++[0])++[3] := by
    have hh : ((U++[(E+n)%10+E%10])++[2*D+(E+n)/10])++[13,10,1,4]=
        (((([9]++P0)++[x])++[0])++[3])++[13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have hthree : 2*D+(E+n)/10=3 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpair
  rw [hthree] at hpair
  have hp := List.append_cancel_right hpair
  have hzero : (E+n)%10+E%10=0 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hp
  obtain ⟨hE10,hD1,hn0⟩ := zero_three_inverse E D n hE hn hzero hthree
  have hYS : Y=V++[10,1,6,15,0] := by
    simpa only [hE10,hD1] using hY5
  have hVlen : 3≤V.length := by
    have hl := congrArg List.length hYS
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q,s,hV⟩ : ∃ Q s, V=Q++[s] := by
    rcases List.eq_nil_or_concat V with hv|⟨Q,s,hv⟩
    · simp only [hv,List.length_nil] at hVlen
      omega
    · exact ⟨Q,s,by simpa only [List.concat_eq_append] using hv⟩
  let m := exitCarry Q 0
  have hresetS : s+m<10 := by
    change exitCarry V 0=0 at hn0
    rw [hV,exit_append] at hn0
    change (s+m)/10=0 at hn0
    omega
  have hY6 : Y=Q++[s,10,1,6,15,0] := by
    simpa only [hV,List.append_assoc,List.singleton_append] using hYS
  obtain ⟨Z,hwS⟩ := odd_window_split Q [s,10,1,6,15,0] 0 2
  have hrawS : Z++[(s+m)%10+(s+1)%10,0,3,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwS.symm.trans (by simpa only [hY6] using ho)
    change Z++oddTail [s,10,1,6,15,0] m 2=[9]++(word 0++R 0) at hh
    rw [preceding_odd_image s m hresetS] at hh
    exact hh
  have hlast : (s+m)%10+(s+1)%10=x := by
    have hh : (Z++[(s+m)%10+(s+1)%10])++[0,3,13,10,1,4]=
        (([9]++P0)++[x])++[0,3,13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hrawS
    have hp' := List.append_cancel_right hh
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hp'
  exact hlast ▸ preceding_output_positive s m hresetS

theorem returning_cap_zero_three_predecessor_positive
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat)
    (hroot : R 0=P++[x,0,3,13,10,1,4]) : 0<x := by
  apply returning_full_zero_three_predecessor_positive k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms returning_full_zero_three_predecessor_positive
#print axioms returning_cap_zero_three_predecessor_positive
end NeutralNineCap.EightBulkThirteenTenZeroThree
