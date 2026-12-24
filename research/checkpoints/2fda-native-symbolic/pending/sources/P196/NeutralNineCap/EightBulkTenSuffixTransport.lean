import P196.NeutralNineCap.EightBulkMatchedSixTail

/-! Transport the established opening-window constraints to the ten branch
using equality of the complete first window. Only an auxiliary first row
is replaced; the later actual rows and the genuine return are retained. -/
namespace NeutralNineCap.EightBulkTenSuffixTransport

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem complete_window_one_ten (P : List Nat) (l j : Nat)
    (hc : exitCarry P l≤1) :
    window (P++[1,1,4]) l 1 [exitCarry (P++[1,1,4]) l] [j] [] =
    window (P++[1,10,4]) l 1 [exitCarry (P++[1,10,4]) l] [j] [] := by
  have hm : (1+exitCarry P l)%10=1+exitCarry P l := by omega
  have hd : (1+exitCarry P l)/10=0 := by omega
  let D := digits P l++[1+exitCarry P l]
  let H := [j]++(digits P.reverse 0).reverse
  have hlen : D.length=H.length := by simp [D,H,digits_length]
  have h1 :
      window (P++[1,1,4]) l 1 [exitCarry (P++[1,1,4]) l] [j] [] =
        List.zipWith (fun x y : Nat => x+y) D H++[2,5,5] := by
    calc
      _ = List.zipWith (fun x y : Nat => x+y)
          (D++[1,4,0]) (H++[1,1,5]) := by
            simp [D,H,window,digits_append,exit_append,List.reverse_append,
              digits,exitCarry,hm,hd,List.append_assoc]
      _ = List.zipWith (fun x y : Nat => x+y) D H++[2,5,5] := by
        have hz := List.zipWith_append (f := fun x y : Nat => x+y)
          (l₁ := D) (l₂ := H) (l₁' := [1,4,0]) (l₂' := [1,1,5]) hlen
        simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz
  have h10 :
      window (P++[1,10,4]) l 1 [exitCarry (P++[1,10,4]) l] [j] [] =
        List.zipWith (fun x y : Nat => x+y) D H++[2,5,5] := by
    calc
      _ = List.zipWith (fun x y : Nat => x+y)
          (D++[0,5,0]) (H++[2,0,5]) := by
            simp [D,H,window,digits_append,exit_append,List.reverse_append,
              digits,exitCarry,hm,hd,List.append_assoc]
      _ = List.zipWith (fun x y : Nat => x+y) D H++[2,5,5] := by
        have hz := List.zipWith_append (f := fun x y : Nat => x+y)
          (l₁ := D) (l₂ := H) (l₁' := [0,5,0]) (l₂' := [2,0,5]) hlen
        simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz
  exact h1.trans h10.symm

private theorem one_opening_windows (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat)
    (hroot : X 0=P++[1,10,4]) :
    OpeningWindows (fun t => if t=0 then P++[1,1,4] else X t) C J := by
  have hbP : bounded P := by
    intro a ha
    apply h.source_bounded 0 (by decide) a
    rw [hroot]
    exact List.mem_append_left [1,10,4] ha
  have hc : exitCarry P (C 0)≤1 :=
    exit_bound P (C 0) (h.low_binary 0 (by decide)) hbP
  refine {
    source_bounded := ?_
    low_binary := h.low_binary
    window0 := ?_
    window1 := by simpa using h.window1
    window2 := by simpa using h.window2
    window3 := by simpa using h.window3
    window4 := by simpa using h.window4
    window5 := by simpa using h.window5
    window6 := by simpa using h.window6 }
  · intro t ht
    by_cases hz : t=0
    · simp only [hz,ite_true]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hbP a ha
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
        omega
    · simpa only [hz,ite_false] using h.source_bounded t ht
  · have he := (complete_window_one_ten P (C 0) (J 0) hc).trans
      (by simpa only [hroot] using h.window0)
    simpa using he

/-- Seven complete windows constrain the fourth coefficient in the ten branch. -/
theorem opening_ten_fourth_options (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (d : Nat)
    (hroot : X 0=P++[d,1,10,4]) : d∈[0,4,5,13,14] := by
  have hp : X 0=(P++[d])++[1,10,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  exact seven_window_options _ C J (one_opening_windows X C J h (P++[d]) hp)
    P d (by simp [List.append_assoc])

/-- The prefix carry uses the original P and original inlet C0. -/
theorem opening_ten_five_tail_gate (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (a : Nat)
    (hroot : X 0=P++[a,0,1,10,4]) :
    a=9 ∧ exitCarry P (C 0)=1 := by
  have hp : X 0=(P++[a,0])++[1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  exact EightBulkMatchedSixTail.opening_five_tail_gate _ C J
    (one_opening_windows X C J h (P++[a,0]) hp)
    P a (by simp [List.append_assoc])

/-- Physical eight-band consumer at cut0 with the complete positive return. -/
theorem returning_full_ten_fourth_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat)
    (hroot : word 0++R 0=P++[d,1,10,4]) : d∈[0,4,5,13,14] :=
  opening_ten_fourth_options (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P d hroot

/-- The full actual prefix is retained in the ten-branch five-tail gate. -/
theorem returning_full_ten_five_tail_gate (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,0,1,10,4]) :
    a=9 ∧ exitCarry P 1=1 :=
  opening_ten_five_tail_gate (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P a hroot

#print axioms opening_ten_fourth_options
#print axioms opening_ten_five_tail_gate
#print axioms returning_full_ten_fourth_options
#print axioms returning_full_ten_five_tail_gate
end NeutralNineCap.EightBulkTenSuffixTransport
