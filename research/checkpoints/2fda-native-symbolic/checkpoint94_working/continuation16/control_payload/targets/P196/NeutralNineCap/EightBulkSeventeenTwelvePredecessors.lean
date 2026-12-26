import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixteenTwelveClosing

/-! The original closing pair bounds the predecessor before
[17,12,1,4] from below. Both final windows share the same actual
middle prefix and its original exit carry. -/
namespace NeutralNineCap.EightBulkSeventeenTwelvePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSeventeenTwelveEvenProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenTwelveClosing
    `NeutralNineCap.EightBulkSixteenTwelveClosing.even_sixteen_zero_predecessor_profile))

private theorem middle_seventeen (A m : Nat) (hm : m≤1)
    (hAm : A+m<10) (he : 17=(A+m)%10+(A+1)%10) : A=8 ∧ m=0 := by omega

private theorem first_seventeen (a l : Nat) (ha : a≤18) (hl : l≤1)
    (he : 8=6+(a+l)/10+a%10) : a=2 ∨ a=11 := by
  by_cases hsmall : a < 10
  · left
    have haDiv : a/10=0 := by omega
    have ha2 : a≤2 := by omega
    have hq : (a+l)/10=0 := by omega
    omega
  · right
    have haDiv : a/10=1 := by omega
    have hq : (a+l)/10=1 := by omega
    omega

private theorem closing_seventeen_profile
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[17,12,1,4]) :
    (a=2 ∨ a=11) ∧ b=6 ∧ c=9 ∧ d=10 ∧ A=8 ∧ B=16 ∧ C=0 ∧ m=0 := by
  obtain ⟨hB16,hC0,hAm,h17⟩ := existingTwelveClosingOddInverse
    A B C m 17 hA hB hC hm ho
  obtain ⟨hb6,hc9,hd10,hAe⟩ := existingSeventeenTwelveEvenProfile
    a b c d l A ha hb hc hd hl (by simpa only [hB16,hC0] using he)
  obtain ⟨hA8,hm0⟩ := middle_seventeen A m hm hAm h17
  have haopt := first_seventeen a l ha hl (by simpa only [hA8] using hAe)
  exact ⟨haopt,hb6,hc9,hd10,hA8,hB16,hC0,hm0⟩

private theorem original_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[17,12,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[8,16,0] ∧
      (a=2 ∨ a=11) ∧ exitCarry W 0=0 := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 17 12 1
      hlen he ho hroot
  have ha : a≤18 := hXb a (by change a∈X; rw [hX]; simp)
  have hb : b≤18 := hXb b (by change b∈X; rw [hX]; simp)
  have hc : c≤18 := hXb c (by change c∈X; rw [hX]; simp)
  have hd : d≤18 := hXb d (by change d∈X; rw [hX]; simp)
  have hA : A≤18 := hYb A (by change A∈Y; rw [hY]; simp)
  have hB : B≤18 := hYb B (by change B∈Y; rw [hY]; simp)
  have hC : C≤18 := hYb C (by change C∈Y; rw [hY]; simp)
  have hP : exitCarry P 1≤1 := exit_bound P 1 (by decide) (by
    intro z hz
    apply hXb z
    change z∈X
    rw [hX]
    exact List.mem_append_left _ hz)
  have hW : exitCarry W 0≤1 := exit_bound W 0 (by decide) (by
    intro z hz
    apply hYb z
    change z∈Y
    rw [hY]
    exact List.mem_append_left _ hz)
  obtain ⟨haopt,hb6,hc9,hd10,hA8,hB16,hC0,hm0⟩ :=
    closing_seventeen_profile a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hP hA hB hC hW heT hoT
  refine ⟨P,W,a,?_,?_,haopt,hm0⟩
  · simpa only [hb6,hc9,hd10] using hX
  · simpa only [hA8,hB16,hC0] using hY

private theorem extended_even_image (z a l : Nat)
    (hz : z≤18) (hl : l≤1) (ha : a=2 ∨ a=11) :
    evenTail [z,a,6,9,10] l 1 0=
      [(a+(z+l)/10)%10+(z+a/10)%10,8,16,0,2] := by
  have hp : (z+l)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hd : (2+(z+l)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd]
  · have hd : (11+(z+l)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hd]

private theorem extended_middle_positive (a z l D : Nat)
    (ha : a=2 ∨ a=11) (hz : z≤18) (hl : l≤1)
    (hD : D=(a+(z+l)/10)%10+(z+a/10)%10) : 1≤D := by
  have hq : (z+l)/10≤1 := by omega
  rcases ha with ha|ha
  · have hm : (a+(z+l)/10)%10=2+(z+l)/10 := by omega
    omega
  · have hm : (a+(z+l)/10)%10=1+(z+l)/10 := by omega
    omega

private theorem extended_odd_image (D n : Nat) (hcarry : (D+n)/10=0) :
    oddTail [D,8,16,0] n 2=
      [(D+n)%10+D%10,17,12,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hcarry]

/-- The same original closing pair forces its actual fifth coefficient
to be at least2, for every finite cap width. -/
theorem returning_full_seventeen_twelve_predecessor_ge_two
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat)
    (hroot : word 0++R 0=P0++[s,17,12,1,4]) : 2≤s := by
  obtain ⟨hXb,_,_,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW0⟩ :=
    original_closing_profile
      k R hk h (P0++[s]) (by
        simpa only [List.append_assoc,List.singleton_append] using hroot)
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
  have hD : 1≤D := extended_middle_positive a z l D haopts hz hl rfl
  obtain ⟨V,hwE⟩ := even_window_split Q [a,6,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,8,16,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,6,9,10] l 1 0=Y++[2] at hh
    rw [extended_even_image z a l hz hl haopts] at hh
    have hh' : (V++[D,8,16,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[8,16,0]=(V++[D])++[8,16,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  let n := exitCarry V 0
  have hcarry : (D+n)/10=0 := by
    rw [hWV,exit_append] at hW0
    exact hW0
  obtain ⟨U,hwO⟩ := odd_window_split V [D,8,16,0] 0 2
  have hraw : U++[(D+n)%10+D%10,17,12,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,8,16,0] n 2=[9]++(word 0++R 0) at hh
    rw [extended_odd_image D n hcarry] at hh
    exact hh
  have hs : s=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[17,12,1,4]=
        (([9]++P0)++[s])++[17,12,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  have hsmall : D+n<10 := by omega
  have hm0 : (D+n)%10=D+n := Nat.mod_eq_of_lt hsmall
  have hmD : D%10=D := Nat.mod_eq_of_lt (by omega)
  omega

theorem returning_cap_seventeen_twelve_predecessor_ge_two
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat) (hroot : R 0=P0++[s,17,12,1,4]) :
    2≤s := by
  apply returning_full_seventeen_twelve_predecessor_ge_two k R hk h (word 0++P0) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_twelve_predecessor_ge_two
#print axioms returning_cap_seventeen_twelve_predecessor_ge_two
end NeutralNineCap.EightBulkSeventeenTwelvePredecessors
