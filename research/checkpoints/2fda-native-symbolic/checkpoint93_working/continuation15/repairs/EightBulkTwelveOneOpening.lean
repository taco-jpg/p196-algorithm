import P196.NeutralNineCap.EightBulkTwelveOneArithmetic
import P196.NeutralNineCap.EightBulkClosingThreeTail

/-! Narrow the original full root ending[x,12,1,4] to x=16/17/18.
The proof intersects actual closing rows with actual opening rows0..6.
It neither replaces a root row nor selects independent prefix carries. -/
namespace NeutralNineCap.EightBulkTwelveOneOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem scalar_binary_quotient (a c : Nat)
    (ha : a≤18) (hc : c≤1) : (a+c)/10≤1 := by
  omega

private theorem scalar_small_quotient (L c : Nat)
    (hL : L≤12) (hc : c≤1) : (L+c)/10≤1 := by
  omega

private theorem scalar_first_bound (x c : Nat)
    (hx : x≤18) (hc : c≤1) :
    2+(x+c)/10+(x+1)%10≤12 := by
  have hq := scalar_binary_quotient x c hx hc
  have hm : (x+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem scalar_twelve_bit (p : Nat) (hp : p≤1) :
    (12+p)/10=1 ∧ (12+p)%10=2+p := by
  constructor <;> omega

private theorem scalar_four_bit (p : Nat) (hp : p≤1) :
    (4+p)/10=0 ∧ (4+p)%10=4+p := by
  have hlt : 4+p<10 := by omega
  exact ⟨Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt⟩

private theorem scalar_eight_two_bits (q p : Nat)
    (hq : q≤1) (hp : p≤1) : (8+q+p)/10≤1 := by
  omega

private theorem scalar_ten_bit (p : Nat) (hp : p≤1) :
    (10+p)/10=1 := by
  omega

private theorem scalar_border_zero (a b : Nat) (h : a+b=a) :
    b=0 := by
  omega

private theorem returning_full_twelve_fourth_ge_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat) (hroot : word 0++R 0=P0++[x,12,1,4]) : 9≤x := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 x 12 1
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
  exact EightBulkTwelveOneArithmetic.closing_twelve_fourth_ge_nine a b c d (exitCarry P 1)
    A B C (exitCarry W 0) x ha hb hc hd hP hA hB hC hW heT hoT

private theorem first_formula (x c : Nat) (hx : x≤18) (hc : c≤1) :
    evenTail [x,12,1,4] c 1 0=
      [2+(x+c)/10+(x+1)%10,4,5,5] := by
  have hp := scalar_binary_quotient x c hx hc
  obtain ⟨hq,hm⟩ := scalar_twelve_bit ((x+c)/10) hp
  simp [evenTail,digits,exitCarry,hq,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem second_formula (L c : Nat) (hL : L≤12) (hc : c≤1) :
    oddTail [L,4,5] c 5=
      [(L+c)%10+L%10,8+(L+c)/10,10,10] := by
  have hq := scalar_small_quotient L c hL hc
  obtain ⟨hd,hm⟩ := scalar_four_bit ((L+c)/10) hq
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem third_formula (z q c : Nat)
    (hz : z≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [z,8+q,10] c 1 0=
      [(8+q+(z+c)/10)%10+(z+(9+q)/10)%10,
       (10+(8+q+(z+c)/10)/10)%10+(9+q)%10,2] := by
  have hp := scalar_binary_quotient z c hz hc
  have hd := scalar_ten_bit ((8+q+(z+c)/10)/10)
    (scalar_eight_two_bits q ((z+c)/10) hq hp)
  simp [evenTail,digits,exitCarry,hd,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem fourth_formula (U V c : Nat) :
    oddTail [U,V] c 2=
      [(U+c)%10+(U+V/10)%10,
       (V+(U+c)/10)%10+V%10,
       4+(V+(U+c)/10)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem fifth_formula (K H c : Nat) :
    evenTail [K,H] c 0 4=
      [(H+(K+c)/10)%10+(K+H/10)%10,
       4+(H+(K+c)/10)/10+H%10] := by
  simp [evenTail,digits,exitCarry]

private theorem sixth_formula (A c : Nat) :
    oddTail [A] c 5=[(A+c)%10+A%10,10+(A+c)/10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem opening_twelve_options
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (x : Nat)
    (hclose : 9≤x) (hroot : X 0=P++[x,12,1,4]) :
    x=16 ∨ x=17 ∨ x=18 := by
  have hx : x≤18 := h.source_bounded 0 (by decide) x (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let L := 2+(x+c0)/10+(x+1)%10
  have hL : L≤12 := scalar_first_bound x c0 hx hc0
  obtain ⟨P1,hw0⟩ := even_window_split P [12,1,4] x (C 0) 1 0 (J 0)
  have hf0 : evenTail [x,12,1,4] c0 1 0=[L,4,5,5] := first_formula x c0 hx hc0
  have he0 : (P1++[L,4,5])++[5]=X 1++[5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [x,12,1,4] c0 1 0=X 1++[5] at hh
    simpa only [hf0,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h1 : X 1=P1++[L,4,5] := (List.append_cancel_right he0).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  let q := (L+c1)/10
  let z := (L+c1)%10+L%10
  have hq : q≤1 := scalar_small_quotient L c1 hL hc1
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [L,4,5] (C 1) 5
  have hf1 : oddTail [L,4,5] c1 5=[z,8+q,10,10] := second_formula L c1 hL hc1
  have he1 : (P2++[z,8+q,10])++[10]=X 2++[10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [L,4,5] c1 5=X 2++[10] at hh
    simpa only [hf1,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 : X 2=P2++[z,8+q,10] := (List.append_cancel_right he1).symm
  have hz : z≤18 := h.source_bounded 2 (by decide) z (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro v hv
    apply h.source_bounded 2 (by decide) v
    rw [h2]
    exact List.mem_append_left _ hv)
  let U := (8+q+(z+c2)/10)%10+(z+(9+q)/10)%10
  let V := (10+(8+q+(z+c2)/10)/10)%10+(9+q)%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [8+q,10] z (C 2) 1 0 (J 2)
  have hf2 : evenTail [z,8+q,10] c2 1 0=[U,V,2] := third_formula z q c2 hz hq hc2
  have he2 : (P3++[U,V])++[2]=X 3++[2] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [z,8+q,10] c2 1 0=X 3++[2] at hh
    simpa only [hf2,List.append_assoc,List.cons_append,List.nil_append] using hh
  have h3 : X 3=P3++[U,V] := (List.append_cancel_right he2).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro v hv
    apply h.source_bounded 3 (by decide) v
    rw [h3]
    exact List.mem_append_left _ hv)
  let K := (U+c3)%10+(U+V/10)%10
  let H := (V+(U+c3)/10)%10+V%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [U,V] (C 3) 2
  have hf3 : oddTail [U,V] c3 2=[K,H,4+(V+(U+c3)/10)/10] :=
    fourth_formula U V c3
  have he3 : (P4++[K,H])++[4+(V+(U+c3)/10)/10]=X 4++[4] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [U,V] c3 2=X 4++[4] at hh
    simpa only [hf3,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb3 : (V+(U+c3)/10)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he3
    simp only [List.getLastD_concat] at hh
    exact scalar_border_zero 4 ((V+(U+c3)/10)/10) hh
  have h4 : X 4=P4++[K,H] := by
    have hh : (P4++[K,H])++[4]=X 4++[4] := by
      simpa only [hb3,Nat.add_zero] using he3
    exact (List.append_cancel_right hh).symm
  have hKb : K≤18 := h.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro v hv
    apply h.source_bounded 4 (by decide) v
    rw [h4]
    exact List.mem_append_left _ hv)
  let A := (H+(K+c4)/10)%10+(K+H/10)%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [H] K (C 4) 0 4 (J 4)
  have hf4 : evenTail [K,H] c4 0 4=[A,4+(H+(K+c4)/10)/10+H%10] :=
    fifth_formula K H c4
  have he4 : (P5++[A])++[4+(H+(K+c4)/10)/10+H%10]=X 5++[5] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [K,H] c4 0 4=X 5++[5] at hh
    simpa only [hf4,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb4 : 4+(H+(K+c4)/10)/10+H%10=5 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he4
    simpa only [List.getLastD_concat] using hh
  have h5 : X 5=P5++[A] := by
    have hh : (P5++[A])++[5]=X 5++[5] := by simpa only [hb4] using he4
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := exit_bound P5 (C 5) (h.low_binary 5 (by decide)) (by
    intro v hv
    apply h.source_bounded 5 (by decide) v
    rw [h5]
    exact List.mem_append_left _ hv)
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [A] (C 5) 5
  have hf5 : oddTail [A] c5 5=[(A+c5)%10+A%10,10+(A+c5)/10] :=
    sixth_formula A c5
  have he5 : (P6++[(A+c5)%10+A%10])++[10+(A+c5)/10]=X 6++[10] := by
    have hh := hw5.symm.trans (by simpa only [h5] using h.window5)
    change P6++oddTail [A] c5 5=X 6++[10] at hh
    simpa only [hf5,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hb5 : (A+c5)/10=0 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) he5
    simp only [List.getLastD_concat] at hh
    exact scalar_border_zero 10 ((A+c5)/10) hh
  have hLmin : 10≤L := EightBulkTwelveOneArithmetic.opening_twelve_scalar_min
    x c0 L c1 z c2 U V c3 K H c4 A c5 hx hc0 hc1 hc2 hc3 hc4 hc5 hKb
    rfl rfl rfl rfl rfl rfl rfl hb3 hb4 hb5
  exact EightBulkTwelveOneArithmetic.closing_opening_twelve_options
    x c0 L hx hc0 hclose rfl hLmin

/-- The original returning family narrows third12 to three preceding
coefficients. The complete bulk remains in the arbitrary full prefix. -/
theorem returning_full_twelve_one_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : word 0++R 0=P++[x,12,1,4]) :
    x=16 ∨ x=17 ∨ x=18 := by
  have hclose := returning_full_twelve_fourth_ge_nine k R hk h P x hroot
  exact opening_twelve_options _ _ _
    (existingClosingOpeningWindows k R hk h) P x hclose hroot

/-- The free-cap version uses exactly the same family and complete collar. -/
theorem returning_cap_twelve_one_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,12,1,4]) :
    x=16 ∨ x=17 ∨ x=18 := by
  apply returning_full_twelve_one_fourth_options k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms returning_full_twelve_one_fourth_options
#print axioms returning_cap_twelve_one_fourth_options
end NeutralNineCap.EightBulkTwelveOneOpening

