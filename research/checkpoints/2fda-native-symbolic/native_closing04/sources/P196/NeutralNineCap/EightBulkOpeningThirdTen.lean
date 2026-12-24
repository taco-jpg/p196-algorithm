import P196.NeutralNineCap.EightBulkSevenTail

/-! Complete-window transport for the third-coefficient-ten branch.
The old seven-window Root114 certificate is reused unchanged. Only an
auxiliary first row is replaced; later rows stay the actual rows.
Coefficient9 is retained because its high normalization carry changes.
No finite table or normalizer is recomputed. -/
namespace NeutralNineCap.EightBulkOpeningThirdTen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem complete_window_third_one_ten
    (P : List Nat) (x l j : Nat) (hx : x≤18) (h9 : x≠9)
    (hc : exitCarry P l≤1) :
    window (P++[x,1,1,4]) l 1 [exitCarry (P++[x,1,1,4]) l] [j] [] =
    window (P++[x,10,1,4]) l 1 [exitCarry (P++[x,10,1,4]) l] [j] [] := by
  let c := exitCarry P l
  let p := (x+c)/10
  have hp : p≤1 := by dsimp only [p,c]; omega
  have hpmod : (1+p)%10=1+p := Nat.mod_eq_of_lt (by omega)
  have hpdiv : (1+p)/10=0 := Nat.div_eq_of_lt (by omega)
  have h10mod : (10+p)%10=p := by omega
  have h10div : (10+p)/10=1 := by omega
  have hxm : (x+1)%10=x%10+1 := by omega
  have hxd : (x+1)/10=x/10 := by omega
  let D := digits P l++[(x+c)%10]
  let H := [j]++(digits P.reverse (x/10)).reverse
  have hlen : D.length=H.length := by simp [D,H,digits_length]
  have h1 :
      window (P++[x,1,1,4]) l 1 [exitCarry (P++[x,1,1,4]) l] [j] [] =
        List.zipWith (fun a b : Nat => a+b) D H++[1+p+x%10,2,5,5] := by
    calc
      _ = List.zipWith (fun a b : Nat => a+b)
          (D++[1+p,1,4,0]) (H++[x%10,1,1,5]) := by
            simp [D,H,c,p,window,digits_append,exit_append,List.reverse_append,
              digits,exitCarry,hpmod,hpdiv,List.append_assoc]
      _ = List.zipWith (fun a b : Nat => a+b) D H++[1+p+x%10,2,5,5] := by
        have hz := List.zipWith_append (f := fun a b : Nat => a+b)
          (l₁ := D) (l₂ := H) (l₁' := [1+p,1,4,0]) (l₂' := [x%10,1,1,5]) hlen
        simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz
  have h10 :
      window (P++[x,10,1,4]) l 1 [exitCarry (P++[x,10,1,4]) l] [j] [] =
        List.zipWith (fun a b : Nat => a+b) D H++[p+(x+1)%10,2,5,5] := by
    calc
      _ = List.zipWith (fun a b : Nat => a+b)
          (D++[p,2,4,0]) (H++[(x+1)%10,0,1,5]) := by
            simp [D,H,c,p,window,digits_append,exit_append,List.reverse_append,
              digits,exitCarry,h10mod,h10div,hxd,List.append_assoc]
      _ = List.zipWith (fun a b : Nat => a+b) D H++[p+(x+1)%10,2,5,5] := by
        have hz := List.zipWith_append (f := fun a b : Nat => a+b)
          (l₁ := D) (l₂ := H) (l₁' := [p,2,4,0]) (l₂' := [(x+1)%10,0,1,5]) hlen
        simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hz
  have he : 1+p+x%10=p+(x+1)%10 := by omega
  exact h1.trans ((congrArg (fun a : Nat =>
    List.zipWith (fun a b : Nat => a+b) D H++[a,2,5,5]) he).trans h10.symm)

private theorem one_opening_windows
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (P : List Nat) (x : Nat) (h9 : x≠9) (hroot : X 0=P++[x,10,1,4]) :
    OpeningWindows (fun t => if t=0 then P++[x,1,1,4] else X t) C J := by
  have hbP : bounded P := by
    intro a ha
    apply h.source_bounded 0 (by decide) a
    rw [hroot]
    exact List.mem_append_left [x,10,1,4] ha
  have hx : x≤18 := h.source_bounded 0 (by decide) x (by rw [hroot]; simp)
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
  · have he := (complete_window_third_one_ten P x (C 0) (J 0) hx h9 hc).trans
      (by simpa only [hroot] using h.window0)
    simpa using he

/-- The old Root114 certificate applies away from the explicitly retained
coefficient9. Every later window and prefix carry is unchanged. -/
theorem opening_third_ten_fourth_options
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (P : List Nat) (x : Nat) (hroot : X 0=P++[x,10,1,4]) :
    x=9 ∨ x∈[0,4,5,13,14] := by
  by_cases h9 : x=9
  · exact Or.inl h9
  · exact Or.inr (seven_window_options _ C J
      (one_opening_windows X C J h P x h9 hroot) P x (by simp))

/-- The original positive304*k return supplies all seven actual windows.
No modified returned family is assumed. -/
theorem returning_full_third_ten_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : word 0++R 0=P++[x,10,1,4]) :
    x=9 ∨ x∈[0,4,5,13,14] :=
  opening_third_ten_fourth_options (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P x hroot

theorem returning_cap_third_ten_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,10,1,4]) :
    x=9 ∨ x∈[0,4,5,13,14] := by
  apply returning_full_third_ten_fourth_options k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms opening_third_ten_fourth_options
#print axioms returning_full_third_ten_fourth_options
#print axioms returning_cap_third_ten_fourth_options
end NeutralNineCap.EightBulkOpeningThirdTen
