import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixteenTwelveClosing
import P196.NeutralNineCap.EightBulkFourteenTenPredecessors

/-! The actual closing pair bounds the coefficient immediately before
[16,12,1,4]. The middle prefix is shared by both final windows. -/
namespace NeutralNineCap.EightBulkSixteenTwelvePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSixteenTwelveMiddleBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.extended_middle_bound))

macro "existingSixteenTwelveMiddleSelection" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.middle_selection))

private theorem extended_even_image (z a l : Nat)
    (hz : z≤18) (hl : l≤1) (ha : a=1 ∨ a=10) :
    evenTail [z,a,6,9,10] l 1 0=
      [(a+(z+l)/10)%10+(z+a/10)%10,7,16,0,2] := by
  have hp : (z+l)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hd : (1+(z+l)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd]
  · have hd : (10+(z+l)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hd]

private theorem extended_odd_image (D n : Nat) (hcarry : (D+n)/10=1) :
    oddTail [D,7,16,0] n 2=
      [(D+n)%10+D%10,16,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hcarry]

/-- Every original positive 304*k return with this full suffix has a
fifth coefficient at most3 or exactly9, independently of cap width. -/
theorem returning_full_sixteen_twelve_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat)
    (hroot : word 0++R 0=P0++[s,16,12,1,4]) : s≤3 ∨ s=9 := by
  obtain ⟨hXb,hYb,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW1⟩ :=
    EightBulkSixteenTwelveClosing.returning_full_sixteen_twelve_closing_profile
      k R hk h (P0++[s]) (by
        simpa only [List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,6,9,10] at hX
  change Y=W++[7,16,0] at hY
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
  have hD : D≤11 := existingSixteenTwelveMiddleBound a z l D haopts hz hl rfl
  obtain ⟨V,hwE⟩ := even_window_split Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,7,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [extended_even_image z a l hz hl haopts] at hh
    have hh' : (V++[D,7,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[7,16,0]=(V++[D])++[7,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hcarry : (D+n)/10=1 := by
    rw [hWV,exit_append] at hW1
    exact hW1
  obtain ⟨U,hwO⟩ := odd_window_split V [D,7,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,16,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,7,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [extended_odd_image D n hcarry] at hh
    exact hh
  have hs : s=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[16,12,1,4]=
        (([9]++P0)++[s])++[16,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  exact existingSixteenTwelveMiddleSelection D n s hD hn hcarry hs

theorem returning_cap_sixteen_twelve_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat) (hroot : R 0=P0++[s,16,12,1,4]) :
    s≤3 ∨ s=9 := by
  apply returning_full_sixteen_twelve_predecessor_options k R hk h (word 0++P0) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_sixteen_twelve_predecessor_options
#print axioms returning_cap_sixteen_twelve_predecessor_options
end NeutralNineCap.EightBulkSixteenTwelvePredecessors
