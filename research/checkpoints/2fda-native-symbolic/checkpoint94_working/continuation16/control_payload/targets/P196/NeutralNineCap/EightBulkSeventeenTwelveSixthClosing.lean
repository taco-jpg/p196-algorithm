import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors
import P196.NeutralNineCap.EightBulkSeventeenTwelveSixthArithmetic

/-! Extend the two actual closing windows for the original suffix
[v,10,17,12,1,4]. Both extracted predecessors come from the complete
eight-cell bulk, so no positive free-cap length is assumed. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveSixthClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSeventeenTwelveSixthArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "sixthSeventeenClosingProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors
    `NeutralNineCap.EightBulkSeventeenTwelvePredecessors.original_closing_profile))
macro "sixthSeventeenClosingEvenFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors
    `NeutralNineCap.EightBulkSeventeenTwelvePredecessors.extended_even_image))
macro "sixthSeventeenClosingOddFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors
    `NeutralNineCap.EightBulkSeventeenTwelvePredecessors.extended_odd_image))

def ClosingProfile (k : Nat) (R : Nat → List Nat) (v : Nat) : Prop :=
  ∃ P V a z x T,
    word (304*k-2)++R (304*k-2)=P++[x,z,a,6,9,10] ∧
    word (304*k-1)++R (304*k-1)=V++[T,5,8,16,0] ∧
    (a=2 ∨ a=11) ∧ (z=3 ∨ z=12) ∧ 2≤T ∧
    T=(z+(x+exitCarry P 1)/10)%10+(x+z/10)%10 ∧
    exitCarry (V++[T]) 0=0 ∧
    v=(T+exitCarry V 0)%10+T%10

private theorem even_six (x z a l : Nat)
    (hx : x≤18) (hl : l≤1) (hz : z=3 ∨ z=12) (ha : a=2 ∨ a=11) :
    evenTail [x,z,a,6,9,10] l 1 0=
      [(z+(x+l)/10)%10+(x+z/10)%10,5,8,16,0,2] := by
  have hq : (x+l)/10≤1 := by omega
  rcases hz with rfl|rfl
  · have hz0 : (3+(x+l)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hz0]
  · have hz1 : (12+(x+l)/10)/10=1 := by omega
    rcases ha with rfl|rfl <;>
      simp [evenTail,digits,exitCarry,hz1]

private theorem odd_five (T m : Nat) (hreset : (T+m)/10=0) :
    oddTail [T,5,8,16,0] m 2=
      [(T+m)%10+T%10,10,17,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset]

theorem returning_full_seventeen_twelve_sixth_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,10,17,12,1,4]) :
    4≤v ∧ ClosingProfile k R v := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopt,hW0⟩ := sixthSeventeenClosingProfile
    k R hk h (P0++[v,10]) (by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=P++[a,6,9,10] at hX
  change Y=W++[8,16,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,6,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  obtain ⟨V,hwE⟩ := even_window_split Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,8,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [sixthSeventeenClosingEvenFive z a l hz hl haopt] at hh
    have hh' : (V++[D,8,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[8,16,0]=(V++[D])++[8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) (by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht)
  have hcarry : (D+n)/10=0 := by
    rw [hWV,exit_append] at hW0
    exact hW0
  obtain ⟨U,hwO⟩ := odd_window_split V [D,8,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,17,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [sixthSeventeenClosingOddFour D n hcarry] at hh
    exact hh
  have hten : 10=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[17,12,1,4]=
        ((([9]++P0)++[v])++[10])++[17,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hD5,hn0⟩ := closing_ten_middle D n hn hcarry hten
  have hzopt : z=3 ∨ z=12 := closing_fifth_options a z l haopt hz hl
    (hD5.symm.trans rfl)
  have hY4' : Y=V++[5,8,16,0] := by simpa only [hD5] using hY4
  have hQn : Q≠[] := by
    intro hq
    have hh := congrArg List.length hX5
    simp only [hq,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q0,x,hQ⟩ : ∃ Q0 x, Q=Q0++[x] := by
    rcases List.eq_nil_or_concat Q with hz|⟨Q0,x,hQ⟩
    · exact False.elim (hQn hz)
    · exact ⟨Q0,x,by simpa only [List.concat_eq_append] using hQ⟩
  have hQ0b : bounded Q0 := by
    intro t ht
    apply hQb t
    rw [hQ]
    exact List.mem_append_left _ ht
  have hx : x≤18 := hQb x (by rw [hQ]; simp)
  let l0 := exitCarry Q0 1
  have hl0 : l0≤1 := exit_bound Q0 1 (by decide) hQ0b
  have hX6 : X=Q0++[x,z,a,6,9,10] := by
    simpa only [hQ,List.append_assoc,List.singleton_append] using hX5
  let T := (z+(x+l0)/10)%10+(x+z/10)%10
  obtain ⟨Z,hwE6⟩ := even_window_split Q0 [z,a,6,9,10] x 1 1 0 (highA 302)
  have hY5 : Y=Z++[T,5,8,16,0] := by
    have hh := hwE6.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change Z++evenTail [x,z,a,6,9,10] l0 1 0=Y++[2] at hh
    rw [even_six x z a l0 hx hl0 hzopt haopt] at hh
    have hh' : (Z++[T,5,8,16,0])++[2]=Y++[2] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hVZ : V=Z++[T] := by
    have hh : V++[5,8,16,0]=(Z++[T])++[5,8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY4'.symm.trans hY5
    exact List.append_cancel_right hh
  let m := exitCarry Z 0
  have hreset : (T+m)/10=0 := by
    change exitCarry V 0=0 at hn0
    rw [hVZ,exit_append] at hn0
    exact hn0
  obtain ⟨U0,hwO5⟩ := odd_window_split Z [T,5,8,16,0] 0 2
  have hraw5 : U0++[(T+m)%10+T%10,10,17,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO5.symm.trans (by simpa only [hY5] using ho)
    change U0++oddTail [T,5,8,16,0] m 2=[9]++(word 0++R 0) at hh
    rw [odd_five T m hreset] at hh
    exact hh
  have hv : v=(T+m)%10+T%10 := by
    have hh : (U0++[(T+m)%10+T%10])++[10,17,12,1,4]=
        (([9]++P0)++[v])++[10,17,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw5
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  obtain ⟨hT2,hv4⟩ := closing_sixth_lower z x l0 T m v hzopt hx hl0 rfl hreset hv
  refine ⟨hv4,Q0,Z,a,z,x,T,hX6,hY5,haopt,hzopt,hT2,rfl,?_,hv⟩
  rw [exit_append]
  exact hreset

theorem returning_cap_seventeen_twelve_sixth_closing
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hroot : R 0=P0++[v,10,17,12,1,4]) :
    4≤v ∧ ClosingProfile k R v := by
  apply returning_full_seventeen_twelve_sixth_closing k R hk h (word 0++P0) v
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_twelve_sixth_closing
#print axioms returning_cap_seventeen_twelve_sixth_closing
end NeutralNineCap.EightBulkSeventeenTwelveSixthClosing
