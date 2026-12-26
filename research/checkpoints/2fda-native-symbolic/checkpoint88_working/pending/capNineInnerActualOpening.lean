import P196.N228RootSuffixCarry.Root114Windows
import P196.NeutralNineCap.EightBulkNineInnerOpeningAlphabet

/-! Identify the inner source and its two images with the same actual
phase3, phase4 and phase5 prefixes. No independently feasible prefix is
substituted for a physical witness. -/
namespace NeutralNineCap.EightBulkNineInnerActualOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem image3 :
    oddTail [9,18,10,1,1,9,14,10,5,2,5,5] 0 2=
      [9,17,1,3,3,9,9,1,11,4,10,10,4] := rfl

private theorem image4 (c : Nat) (hc : c≤1) :
    evenTail [9,17,1,3,3,9,9,1,11,4,10,10] c 0 4=
      [7+c,9,4,6,12,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem odd_window_prefix (P S : List Nat) (l k : Nat) :
    window (P++S) l 0 [k+exitCarry (P++S) l] [] [k] =
      aligned P l (exitCarry S.reverse 0)++oddTail S (exitCarry P l) k := by
  rw [odd_window,aligned_append,exit_append]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  simp only [oddTail,List.append_assoc,Nat.two_mul,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem even_window_prefix (P A : List Nat) (a l h k j : Nat) :
    window (P++a::A) l h [k+exitCarry (P++a::A) l] [j] [] =
      window P l (exitCarry (a::A).reverse h) [(a+exitCarry P l)%10] [j] []++
        evenTail (a::A) (exitCarry P l) h k := by
  unfold window evenTail
  rw [digits_append,List.reverse_append,digits_append,List.reverse_append,exit_append]
  simp only [digits,List.drop_succ_cons,List.drop_zero,List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits P l++[(a+exitCarry P l)%10])
    (l₂ := [j]++(digits P.reverse (exitCarry (a::A).reverse h)).reverse)
    (l₁' := digits A ((a+exitCarry P l)/10)++[k+exitCarry (a::A) (exitCarry P l)])
    (l₂' := (digits (a::A).reverse h).reverse) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using hz

private theorem aligned_zero_four (U : List Nat) (hc : exitCarry U 0≤1) :
    aligned (U++[0,4]) 0 1=aligned U 0 0++[exitCarry U 0,9] := by
  rw [aligned_append]
  have hr : exitCarry [0,4].reverse 1=0 := rfl
  rw [hr]
  rcases bit (exitCarry U 0) hc with h0|h1
  · rw [h0]
    rfl
  · rw [h1]
    rfl

private theorem two_small (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (c+d)/10=0 ∧ (c+d)%10=c+d := by
  have hlt : c+d<10 := by omega
  exact ⟨Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt⟩

private theorem inner_double_nine_identity
    (S W Y N D : List Nat) (hSone : exitCarry S 1=1)
    (hW : bounded W) (hY : bounded Y)
    (hWrow : W=window ((S++[9])++[9]) 1 1 [4] [9] [])
    (hYrow : Y=aligned W 0 1)
    (hNrow : N=window Y 1 0 [9] [9] [])
    (hNsplit : N=D++[9,18]) :
    ∃ U K : List Nat, bounded U ∧ bounded K ∧
      U=window S 1 1 [0] [9] [] ∧ exitCarry U 0=0 ∧
      K=aligned U 0 0 ∧ D=window K 1 0 [exitCarry K 1] [9] [] := by
  let U := window S 1 1 [0] [9] []
  have hS9 : exitCarry (S++[9]) 1=1 := by
    simp only [exit_append,exitCarry,hSone,Nat.reduceAdd,Nat.reduceDiv]
  have hWsplit : W=U++[0,4] := by
    rw [hWrow,padded_window_append,padded_window_append]
    simp only [hS9,hSone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      U,List.append_assoc,List.cons_append,List.nil_append]
  have hU : bounded U := fun x hx => hW x (by
    rw [hWsplit]
    exact List.mem_append_left [0,4] hx)
  let cU := exitCarry U 0
  have hcU : cU≤1 := exit_bound U 0 (by decide) hU
  let K := aligned U 0 0
  have hYsplit : Y=K++[cU,9] := by
    rw [hYrow,hWsplit,aligned_zero_four U hcU]
  have hK : bounded K := fun x hx => hY x (by
    rw [hYsplit]
    exact List.mem_append_left [cU,9] hx)
  have hcK : exitCarry K 1≤1 := exit_bound K 1 (by decide) hK
  have hsmall := two_small cU (exitCarry K 1) hcU hcK
  have hcU10 : cU<10 := Nat.lt_of_le_of_lt hcU (by decide : 1<10)
  have hcUdiv : cU/10=0 := Nat.div_eq_of_lt hcU10
  have hcUmod : cU%10=cU := Nat.mod_eq_of_lt hcU10
  have hcarry : exitCarry (K++[cU]) 1=0 := by
    simpa only [exit_append,exitCarry] using hsmall.1
  have hYsplit' : Y=(K++[cU])++[9] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hYsplit
  let V := window K 1 0 [cU+exitCarry K 1] [9] []
  have hNprefix : N=V++[9+cU,18] := by
    rw [hNrow,hYsplit',padded_window_append,padded_window_append]
    simp only [hcarry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      hcUdiv,hcUmod,hsmall.2,V,List.append_assoc,List.cons_append,List.nil_append]
  have he : (V++[9+cU])++[18]=(D++[9])++[18] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hNprefix.symm.trans hNsplit
  have hl : V++[9+cU]=D++[9] := List.append_cancel_right he
  have hlast : 9+cU=9 := last_cell_eq V D (9+cU) 9 hl
  have hcUzero : cU=0 := Nat.add_left_cancel (show 9+cU=9+0 from hlast)
  have hDV : D=V := by
    have he' : V++[9]=D++[9] := by
      simpa only [hcUzero,Nat.add_zero] using hl
    exact (List.append_cancel_right he').symm
  have hDrow : D=window K 1 0 [exitCarry K 1] [9] [] := by
    simpa only [V,hcUzero,Nat.zero_add] using hDV
  exact ⟨U,K,hU,hK,rfl,hcUzero,rfl,hDrow⟩

private theorem actual_four_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (D P4 : List Nat) (hC3 : C 3=0)
    (h3 : X 3=D++[9,18,10,1,1,9,14,10,5,2,5,5])
    (hDzero : exitCarry D 0=0)
    (h4 : X 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10]) :
    P4=aligned D 0 1 := by
  have hs := odd_window_prefix D [9,18,10,1,1,9,14,10,5,2,5,5] (C 3) 2
  have hw := hW.window3
  rw [h3] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [9,18,10,1,1,9,14,10,5,2,5,5].reverse 0=1 := rfl
  rw [hC3,hDzero,hr,image3] at hh
  have he :
      (aligned D 0 1++[9,17,1,3,3,9,9,1,11,4,10,10])++[4]=
        (P4++[9,17,1,3,3,9,9,1,11,4,10,10])++[4] := by
    simpa only [h4,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

private theorem actual_five_prefix
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P4 U5 : List Nat) (hC4 : C 4=1) (hJ4 : J 4=9)
    (h4 : X 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10])
    (h5 : X 5=U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2]) :
    U5=window P4 1 1 [(9+exitCarry P4 1)%10] [9] [] := by
  have hb : bounded P4 := fun x hx => hW.source_bounded 4 (by decide) x (by
    rw [h4]
    exact List.mem_append_left [9,17,1,3,3,9,9,1,11,4,10,10] hx)
  have hc4 : exitCarry P4 1≤1 := exit_bound P4 1 (by decide) hb
  have hs := even_window_prefix P4 [17,1,3,3,9,9,1,11,4,10,10] 9
    (C 4) 0 4 (J 4)
  have hw := hW.window4
  rw [h4] at hw
  have hh := hs.symm.trans hw
  have hr : exitCarry [9,17,1,3,3,9,9,1,11,4,10,10].reverse 0=1 := rfl
  rw [hC4,hJ4,hr,image4 (exitCarry P4 1) hc4] at hh
  have he :
      (window P4 1 1 [(9+exitCarry P4 1)%10] [9] []++
        [7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2])++[5]=
      (U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2])++[5] := by
    simpa only [h5,List.append_assoc,List.cons_append,List.nil_append] using hh
  exact (List.append_cancel_right (List.append_cancel_right he)).symm

def InnerWindows (S D P4 U5 : List Nat) : Prop :=
  ∃ U K : List Nat, bounded U ∧ bounded K ∧
    U=window S 1 1 [0] [9] [] ∧ exitCarry U 0=0 ∧
    K=aligned U 0 0 ∧ D=window K 1 0 [exitCarry K 1] [9] [] ∧
    P4=aligned D 0 1 ∧ U5=window P4 1 1 [(9+exitCarry P4 1)%10] [9] []

theorem nine_inner_actual_windows
    (X : Nat → List Nat) (C J : Nat → Nat) (hOpen : OpeningWindows X C J)
    (S W Y N D P4 U5 : List Nat)
    (hSone : exitCarry S 1=1) (hWb : bounded W) (hYb : bounded Y)
    (hWrow : W=window ((S++[9])++[9]) 1 1 [4] [9] [])
    (hYrow : Y=aligned W 0 1) (hNrow : N=window Y 1 0 [9] [9] [])
    (hNsplit : N=D++[9,18])
    (hC3 : C 3=0) (hC4 : C 4=1) (hJ4 : J 4=9)
    (h3 : X 3=D++[9,18,10,1,1,9,14,10,5,2,5,5])
    (hDzero : exitCarry D 0=0)
    (h4 : X 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10])
    (h5 : X 5=U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2]) :
    InnerWindows S D P4 U5 := by
  obtain ⟨U,K,hU,hK,hUrow,hUzero,hKrow,hDrow⟩ :=
    inner_double_nine_identity S W Y N D hSone hWb hYb hWrow hYrow hNrow hNsplit
  have hP4 := actual_four_prefix X C J hOpen D P4 hC3 h3 hDzero h4
  have hU5 := actual_five_prefix X C J hOpen P4 U5 hC4 hJ4 h4 h5
  exact ⟨U,K,hU,hK,hUrow,hUzero,hKrow,hDrow,hP4,hU5⟩

theorem nine_inner_actual_predecessors
    (S D P4 U5 : List Nat) (hInner : InnerWindows S D P4 U5)
    (hS : bounded S) (hD : bounded D) (hP4 : bounded P4) (hU5 : bounded U5)
    (hSone : exitCarry S 1=1) (hDzero : exitCarry D 0=0)
    (hU5one : exitCarry U5 0=1) :
    ∃ T : List Nat, ∃ s : Nat, S=T++[s] ∧
      (s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18) := by
  obtain ⟨U,K,hU,hK,hUrow,_hUzero,hKrow,hDrow,hP4row,hU5row⟩ := hInner
  exact EightBulkNineInnerOpeningAlphabet.nine_inner_opening_predecessors
    S U K D P4 U5 9 hS hU hK hD hP4 hU5 hSone hUrow hKrow hDrow hDzero
    hP4row hU5row hU5one rfl

#print axioms nine_inner_actual_windows
#print axioms nine_inner_actual_predecessors
end NeutralNineCap.EightBulkNineInnerActualOpening
