import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourteenOneProfile
import P196.NeutralNineCap.EightBulkCorridorAdvance
import P196.NeutralNineCap.EightBulkCropPredecessor

/-! The actual fifth coefficient of the surviving fourteen-one branch.
All rows and prefix carries belong to the original positive304*k return.
The true first crop is applied on that original clock. -/
namespace NeutralNineCap.EightBulkFourteenOneFifth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenFifthActualEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorAdvance
    `NeutralNineCap.EightBulkCorridorAdvance.actual_edge))

def FifthOptions (v : Nat) : Prop := v=3 ∨ v=5 ∨ v=12 ∨ v=14

def FifthProfile (X : Nat → List Nat) (C : Nat → Nat) (v : Nat) : Prop :=
  FifthOptions v ∧ ∃ P1 P3 P5 H d D,
    X 1=P1++[H,11,6,5] ∧ (H=9 ∨ H=11) ∧ exitCarry P1 (C 1)=1 ∧
    X 3=P3++[d,7,5] ∧ (d=3 ∨ d=7) ∧ exitCarry (P3++[d]) (C 3)=0 ∧
    X 5=P5++[D,6] ∧ (D=10 ∨ D=11) ∧ exitCarry P5 (C 5)=1

private theorem prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem binary_quotient (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem first_bound (v c : Nat) (hv : v≤18) (hc : c≤1) :
    5+(v+c)/10+(v+1)%10≤15 := by
  have hq := binary_quotient v c hv hc
  have hm := Nat.mod_lt (v+1) (by decide : 0<10)
  omega

private theorem crop_inverse (A e : Nat) (hA : A≤18) (he : e≤1)
    (h : 3+(A+e)/10+(A+1)%10=0 ∨
         3+(A+e)/10+(A+1)%10=2 ∨
         3+(A+e)/10+(A+1)%10=5 ∨
         3+(A+e)/10+(A+1)%10=7) :
    A=1 ∨ A=3 ∨ A=10 ∨ A=12 := by
  by_cases hlo : A≤8
  · have hd : (A+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : A=9
    · have hd : (A+e)/10=e := by omega
      have hm : (A+1)%10=0 := by omega
      omega
    · have hd : (A+e)/10=1 := by omega
      have hm : (A+1)%10=A-9 := by omega
      omega

private theorem fifth_inverse (D c : Nat) (hD : D≤18) (hc : c≤1)
    (hq : (D+c)/10=1)
    (h : (D+c)%10+D%10=1 ∨ (D+c)%10+D%10=3 ∨
         (D+c)%10+D%10=10 ∨ (D+c)%10+D%10=12) :
    D=10 ∨ D=11 ∨ D=15 ∨ D=16 := by
  by_cases h9 : D=9
  · have hc1 : c=1 := by omega
    simp only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] at h
    omega
  · have hD10 : 10≤D := by omega
    have hm : D%10=D-10 := by omega
    have hm' : (D+c)%10=D+c-10 := by omega
    omega

private theorem fourth_inverse (E e : Nat) (hE : E≤18) (he : e≤1)
    (h : 4+(E+e)/10+(E+1)%10=10 ∨
         4+(E+e)/10+(E+1)%10=11 ∨
         4+(E+e)/10+(E+1)%10=15 ∨
         4+(E+e)/10+(E+1)%10=16) :
    E=5 ∨ E=6 ∨ E=14 ∨ E=15 := by
  by_cases hlo : E≤8
  · have hd : (E+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (E+1)%10=E+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : E=9
    · have hd : (E+e)/10=e := by omega
      have hm : (E+1)%10=0 := by omega
      omega
    · have hd : (E+e)/10=1 := by omega
      have hm : (E+1)%10=E-9 := by omega
      omega

private theorem fourth_output (E e : Nat) (he : e≤1)
    (h : E=5 ∨ E=6 ∨ E=14 ∨ E=15) :
    4+(E+e)/10+(E+1)%10=10 ∨ 4+(E+e)/10+(E+1)%10=11 := by
  rcases h with rfl|rfl|rfl|rfl <;> omega

private theorem fifth_prefix_one (D c : Nat) (hc : c≤1)
    (hD : D=10 ∨ D=11)
    (h : (D+c)%10+D%10=1 ∨ (D+c)%10+D%10=3 ∨
         (D+c)%10+D%10=10 ∨ (D+c)%10+D%10=12) : c=1 := by
  rcases hD with rfl|rfl <;> omega

private theorem third_inverse (d c : Nat) (hc : c≤1) (hd : 3≤d)
    (h : 2*d+c=5 ∨ 2*d+c=6 ∨ 2*d+c=14 ∨ 2*d+c=15) :
    d=3 ∨ d=7 := by omega

private theorem second_inverse (Z c : Nat) (hZ : Z≤18) (hc : c≤1)
    (h : 3+(Z+c)/10+Z%10=3 ∨ 3+(Z+c)/10+Z%10=7) :
    Z=0 ∨ Z=4 ∨ Z=13 := by
  by_cases hlo : Z≤8
  · have hd : (Z+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : Z%10=Z := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : Z=9
    · have hd : (Z+c)/10=c := by omega
      have hm : Z%10=9 := by omega
      omega
    · have hd : (Z+c)/10=1 := by omega
      have hm : Z%10=Z-10 := by omega
      omega

private theorem first_inverse (H c : Nat) (hH : H≤15) (hc : c≤1)
    (hq : (H+c)/10=1)
    (h : (H+c)%10+(H+1)%10=0 ∨
         (H+c)%10+(H+1)%10=4 ∨
         (H+c)%10+(H+1)%10=13) :
    (H=9 ∨ H=11) ∧ c=1 := by
  by_cases h9 : H=9
  · exact ⟨Or.inl h9,by omega⟩
  · have hH10 : 10≤H := by omega
    have hm : (H+c)%10=H+c-10 := by omega
    have hm' : (H+1)%10=H-9 := by omega
    omega

private theorem root_inverse (v c : Nat) (hv : v≤18) (hc : c≤1)
    (h : 5+(v+c)/10+(v+1)%10=9 ∨ 5+(v+c)/10+(v+1)%10=11) :
    FifthOptions v := by
  unfold FifthOptions
  by_cases hlo : v≤8
  · have hd : (v+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : v=9
    · have hd : (v+c)/10=c := by omega
      have hm : (v+1)%10=0 := by omega
      omega
    · have hd : (v+c)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      omega

private theorem image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,15,14,1,4] c 1 0=
      [5+(v+c)/10+(v+1)%10,11,6,5,5] := by
  have hp := binary_quotient v c hv hc
  have hd : (15+(v+c)/10)/10=1 := by omega
  have hm : (15+(v+c)/10)%10=5+(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image1 (H c : Nat) (hq : (H+c)/10=1) :
    oddTail [H,11,6,5] c 5=
      [(H+c)%10+(H+1)%10,3,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image2 (Z c : Nat) (hZ : Z≤18) (hc : c≤1) :
    evenTail [Z,3,13,10] c 1 0=
      [3+(Z+c)/10+Z%10,7,5,2] := by
  have hp := binary_quotient Z c hZ hc
  have hd : (3+(Z+c)/10)/10=0 := by omega
  have hm : (3+(Z+c)/10)%10=3+(Z+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image3 (d c : Nat) (hq : (d+c)/10=0) :
    oddTail [d,7,5] c 2=[2*d+c,14,10,4] := by
  have hlt : d+c<10 := by omega
  have hm : (d+c)%10=d+c := Nat.mod_eq_of_lt hlt
  have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hm'] <;> omega

private theorem image4 (E c : Nat) (hE : E≤18) (hc : c≤1) :
    evenTail [E,14,10] c 0 4=
      [4+(E+c)/10+(E+1)%10,6,5] := by
  have hp := binary_quotient E c hE hc
  have hd : (14+(E+c)/10)/10=1 := by omega
  have hm : (14+(E+c)/10)%10=4+(E+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem image5 (D c : Nat) (hq : (D+c)/10=1) :
    oddTail [D,6] c 5=[(D+c)%10+D%10,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image6 (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,13] c 1 0=
      [3+(A+c)/10+(A+1)%10,5] := by
  have hp := binary_quotient A c hA hc
  have hd : (13+(A+c)/10)/10=1 := by omega
  have hm : (13+(A+c)/10)%10=3+(A+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem opening_fifth
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J)
    (hp : EightBulkFourteenOneProfile.OpeningProfile X C)
    (h7terminal : ∀ P7 b, X 7=P7++[b] → b=0 ∨ b=2 ∨ b=5 ∨ b=7)
    (P : List Nat) (v : Nat) (h0 : X 0=P++[v,15,14,1,4]) :
    FifthProfile X C v := by
  obtain ⟨Q1,_,Q3,_,Q5,_,hq1row,_,hq3row,_,hq5row,_,hq1carry,hq3carry,hq5carry⟩ := hp
  have hv : v≤18 := hW.source_bounded 0 (by decide) v (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound X C J hW 0 (by decide) P _ h0
  let H := 5+(v+c0)/10+(v+1)%10
  have hH15 : H≤15 := first_bound v c0 hv hc0
  obtain ⟨P1,hw0⟩ := even_window_split P [15,14,1,4] v (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[H,11,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,15,14,1,4] c0 1 0=X 1++[5] at he
    rw [image0 v c0 hv hc0] at he
    have hh : (P1++[H,11,6,5])++[5]=X 1++[5] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C J hW 1 (by decide) P1 _ h1
  have hQ1 : Q1=P1++[H] := by
    have he : Q1++[11,6,5]=(P1++[H])++[11,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hq1row.symm.trans h1
    exact List.append_cancel_right he
  have hcarry1 : (H+c1)/10=1 := by
    rw [hQ1,exit_append] at hq1carry
    exact hq1carry
  let Z := (H+c1)%10+(H+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [H,11,6,5] (C 1) 5
  have h2 : X 2=P2++[Z,3,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [H,11,6,5] c1 5=X 2++[10] at he
    rw [image1 H c1 hcarry1] at he
    have hh : (P2++[Z,3,13,10])++[10]=X 2++[10] := by
      simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hZ : Z≤18 := hW.source_bounded 2 (by decide) Z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J hW 2 (by decide) P2 _ h2
  let d := 3+(Z+c2)/10+Z%10
  have hdmin : 3≤d := by
    exact Nat.le_trans (Nat.le_add_right 3 ((Z+c2)/10)) (Nat.le_add_right _ (Z%10))
  obtain ⟨P3,hw2⟩ := even_window_split P2 [3,13,10] Z (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[d,7,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [Z,3,13,10] c2 1 0=X 3++[2] at he
    rw [image2 Z c2 hZ hc2] at he
    have hh : (P3++[d,7,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide) P3 _ h3
  have hQ3 : Q3=P3++[d] := by
    have he : Q3++[7,5]=(P3++[d])++[7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hq3row.symm.trans h3
    exact List.append_cancel_right he
  have hcarry3 : (d+c3)/10=0 := by
    rw [hQ3,exit_append] at hq3carry
    exact hq3carry
  let E := 2*d+c3
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [d,7,5] (C 3) 2
  have h4 : X 4=P4++[E,14,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change P4++oddTail [d,7,5] c3 2=X 4++[4] at he
    rw [image3 d c3 hcarry3] at he
    have hh : (P4++[E,14,10])++[4]=X 4++[4] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE : E≤18 := hW.source_bounded 4 (by decide) E (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide) P4 _ h4
  let D := 4+(E+c4)/10+(E+1)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [14,10] E (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[D,6] := by
    have he := hw4.symm.trans (by simpa only [h4,Nat.zero_add] using hW.window4)
    change P5++evenTail [E,14,10] c4 0 4=X 5++[5] at he
    rw [image4 E c4 hE hc4] at he
    have hh : (P5++[D,6])++[5]=X 5++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide) P5 _ h5
  have hQ5 : Q5=P5++[D] := by
    have he : Q5++[6]=(P5++[D])++[6] := by
      simpa only [List.append_assoc,List.singleton_append] using hq5row.symm.trans h5
    exact List.append_cancel_right he
  have hcarry5 : (D+c5)/10=1 := by
    rw [hQ5,exit_append] at hq5carry
    exact hq5carry
  have hD : D≤18 := hW.source_bounded 5 (by decide) D (by rw [h5]; simp)
  let A := (D+c5)%10+D%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [D,6] (C 5) 5
  have h6 : X 6=P6++[A,13] := by
    have he := hw5.symm.trans (by simpa only [h5] using hW.window5)
    change P6++oddTail [D,6] c5 5=X 6++[10] at he
    rw [image5 D c5 hcarry5] at he
    have hh : (P6++[A,13])++[10]=X 6++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA : A≤18 := hW.source_bounded 6 (by decide) A (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide) P6 _ h6
  let B := 3+(A+c6)/10+(A+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [13] A (C 6) 1 0 (J 6)
  have h7 : X 7=P7++[B] := by
    have he := hw6.symm.trans (by simpa only [h6,Nat.zero_add] using hW.window6)
    change P7++evenTail [A,13] c6 1 0=X 7++[5] at he
    rw [image6 A c6 hA hc6] at he
    have hh : (P7++[B])++[5]=X 7++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have haopts := crop_inverse A c6 hA hc6 (h7terminal P7 B h7)
  have hdwide := fifth_inverse D c5 hD hc5 hcarry5 (by simpa only [A] using haopts)
  have heopts := fourth_inverse E c4 hE hc4 (by simpa only [D] using hdwide)
  have hdopts : D=10 ∨ D=11 := fourth_output E c4 hc4 heopts
  have hc51 : c5=1 := fifth_prefix_one D c5 hc5 hdopts (by simpa only [A] using haopts)
  have hd3opts : d=3 ∨ d=7 := third_inverse d c3 hc3 hdmin (by simpa only [E] using heopts)
  have hzopts := second_inverse Z c2 hZ hc2 (by simpa only [d] using hd3opts)
  obtain ⟨hHopts,hc11⟩ := first_inverse H c1 hH15 hc1 hcarry1 (by simpa only [Z] using hzopts)
  have hvopts := root_inverse v c0 hv hc0 (by simpa only [H] using hHopts)
  have hthree : exitCarry (P3++[d]) (C 3)=0 := by
    simpa only [exit_append,exitCarry] using hcarry3
  exact ⟨hvopts,P1,P3,P5,H,d,D,h1,hHopts,hc11,h3,hd3opts,hthree,h5,hdopts,hc51⟩

/-- Restrict the actual fifth coefficient using the original opening
profile and the first crop of the same returned family. -/
theorem returning_full_fourteen_one_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,15,14,1,4]) :
    FifthProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hshort : word 0++R 0=(P++[v])++[15,14,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hp := EightBulkFourteenOneProfile.returning_full_fourteen_one_opening_profile
    k R hk h (P++[v]) 15 hshort
  have hprofile : EightBulkFourteenOneProfile.OpeningProfile X C := hp.2
  have hW : OpeningWindows X C (fun _ => 9) := existingClosingOpeningWindows k R hk h
  have h7terminal : ∀ P7 b, X 7=P7++[b] → b=0 ∨ b=2 ∨ b=5 ∨ b=7 := by
    intro P7 b hs7
    have e7 := existingFourteenFifthActualEdge k R hk h 7 (by decide)
    have e8 := existingFourteenFifthActualEdge k R hk h 8 (by decide)
    have e9 := existingFourteenFifthActualEdge k R hk h 9 (by decide)
    have e10 := existingFourteenFifthActualEdge k R hk h 10 (by decide)
    have hc := EightBulkCropPredecessor.first_crop_source_terminal 0
      (R 7) (R 8) (R 9) (R 10) (R 11) P7 b hs7 e7 e8 e9 e10
    rcases hc with h0|h2|h5|h7
    · exact Or.inl h0.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr (Or.inl h5.1))
    · exact Or.inr (Or.inr (Or.inr h7.1))
  exact opening_fifth X C (fun _ => 9) hW hprofile h7terminal P v hroot

theorem returning_cap_fourteen_one_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat) (hroot : R 0=P++[v,15,14,1,4]) :
    FifthProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  apply returning_full_fourteen_one_fifth_profile k R hk h (word 0++P) v
  simp only [hroot,List.append_assoc]

private theorem prefix_before_four_nonempty (P R0 : List Nat) (x : Nat)
    (hroot : word 0++R0=P++[x,14,1,4]) : P≠[] := by
  intro hnil
  have hlen := congrArg List.length hroot
  have hbulk : (word 0).length=8 := by rfl
  simp only [hnil,List.length_append,hbulk,List.length_cons,List.length_nil] at hlen
  omega

/-- The full bulk collar supplies the actual fifth coefficient even if
the original prefix was not presented as a final singleton. -/
theorem returning_full_fourteen_one_fifth_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat) (hroot : word 0++R 0=P0++[x,14,1,4]) :
    x=15 ∧ ∃ P v, P0=P++[v] ∧
      FifthProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) v := by
  have hx15 := EightBulkFourteenOneOpening.returning_full_fourteen_one_fourth_eq_fifteen
    k R hk h P0 x hroot
  have hne := prefix_before_four_nonempty P0 (R 0) x hroot
  rcases List.eq_nil_or_concat P0 with hnil|⟨P,v,hPv⟩
  · exact False.elim (hne hnil)
  · rw [List.concat_eq_append] at hPv
    have hlong : word 0++R 0=P++[v,15,14,1,4] := by
      simpa only [hPv,hx15,List.append_assoc,List.singleton_append] using hroot
    exact ⟨hx15,P,v,hPv,returning_full_fourteen_one_fifth_profile k R hk h P v hlong⟩

#print axioms returning_full_fourteen_one_fifth_profile
#print axioms returning_cap_fourteen_one_fifth_profile
#print axioms returning_full_fourteen_one_fifth_predecessor
end NeutralNineCap.EightBulkFourteenOneFifth
