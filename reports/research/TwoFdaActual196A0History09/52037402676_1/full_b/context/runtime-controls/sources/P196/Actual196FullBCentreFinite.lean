import P196.Foundations.LychrelDigitSums

/-!
A finite stationary certificate for the complete B word. The chronological
growth flags are [1,1,0,0,0]. The first three columns retain all five rows.
Every later ordinary column emits zero. The oldest row has even width;
the following row has odd width and uses that same oldest centre output.
No ordinary196 reachability is inferred from a finite state.
-/
namespace Actual196FullBCentreFinite

open OverflowNormalizationCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def growth : List Nat := [1,1,0,0,0]
def initial : List Nat := [6,6,0,0,0]

def scan : List Nat → List Nat → List Nat → List (List Nat)
  | [], [_], [] => [[]]
  | s :: ss, a :: b :: qs, h :: hs =>
      (edge s a h).flatMap fun p =>
        if p.2 = b then (scan ss (b :: qs) hs).map (p.1 :: ·) else []
  | _, _, _ => []

theorem scan_cons_mem (s s' a b h : Nat) (ss tail qs hs : List Nat)
    (he : (s',b) ∈ edge s a h)
    (ht : tail ∈ scan ss (b :: qs) hs) :
    s' :: tail ∈ scan (s :: ss) (a :: b :: qs) (h :: hs) := by
  simp only [scan, List.mem_flatMap]
  refine ⟨(s',b),he,?_⟩
  simp only [if_pos rfl, if_true, List.mem_map]
  exact ⟨tail,ht,rfl⟩

def firstLevel : List (List Nat) := [[2, 1, 0, 2, 2], [2, 7, 0, 2, 2]]

def secondLevel : List (List Nat) := [[29, 28, 2, 3, 3], [29, 34, 2, 3, 3], [35, 28, 2, 3, 3], [35, 34, 2, 3, 3]]

def states : List (List Nat) := [
  [4, 2, 1, 1, 3],
  [10, 2, 1, 1, 3],
  [32, 2, 1, 1, 3],
  [38, 2, 1, 1, 3],
  [2, 5, 2, 0, 3],
  [2, 11, 2, 0, 3],
  [29, 2, 1, 1, 3],
  [35, 2, 1, 1, 3],
  [12, 5, 2, 0, 3],
  [12, 11, 2, 0, 3],
  [18, 5, 2, 0, 3],
  [18, 11, 2, 0, 3],
  [24, 17, 0, 1, 3],
  [24, 23, 0, 1, 3],
  [30, 17, 0, 1, 3],
  [30, 23, 0, 1, 3],
  [1, 2, 1, 1, 3],
  [7, 2, 1, 1, 3],
  [9, 5, 2, 0, 3],
  [9, 11, 2, 0, 3],
  [15, 5, 2, 0, 3],
  [15, 11, 2, 0, 3],
  [21, 17, 0, 1, 3],
  [21, 23, 0, 1, 3],
  [27, 17, 0, 1, 3],
  [27, 23, 0, 1, 3],
  [12, 37, 2, 1, 3],
  [18, 37, 2, 1, 3],
  [9, 37, 2, 1, 3],
  [15, 37, 2, 1, 3],
  [4, 16, 3, 1, 3],
  [4, 22, 3, 1, 3],
  [10, 16, 3, 1, 3],
  [10, 22, 3, 1, 3],
  [24, 37, 2, 1, 3],
  [30, 37, 2, 1, 3],
  [1, 16, 3, 1, 3],
  [1, 22, 3, 1, 3],
  [7, 16, 3, 1, 3],
  [7, 22, 3, 1, 3],
  [21, 37, 2, 1, 3],
  [27, 37, 2, 1, 3],
  [37, 8, 1, 0, 3],
  [37, 14, 1, 0, 3],
  [24, 28, 3, 0, 3],
  [24, 34, 3, 0, 3],
  [30, 28, 3, 0, 3],
  [30, 34, 3, 0, 3],
  [21, 28, 3, 0, 3],
  [21, 34, 3, 0, 3],
  [27, 28, 3, 0, 3],
  [27, 34, 3, 0, 3],
  [28, 13, 3, 2, 3],
  [28, 19, 3, 2, 3],
  [34, 13, 3, 2, 3],
  [34, 19, 3, 2, 3],
  [25, 13, 3, 2, 3],
  [25, 19, 3, 2, 3],
  [31, 13, 3, 2, 3],
  [31, 19, 3, 2, 3]
]

private theorem prefix_zero_checked :
    (scan initial [9,10,1,2,5,11] growth).all
      (fun s => decide (s ∈ firstLevel)) = true := by
  decide +kernel

private theorem prefix_one_checked :
    firstLevel.all (fun s => (scan s [17,7,8,17,15,11] growth).all
      (fun t => decide (t ∈ secondLevel))) = true := by
  decide +kernel

private theorem prefix_two_one_checked :
    secondLevel.all (fun s => (scan s [1,9,17,14,9,0] growth).all
      (fun t => decide (t ∈ states))) = true := by
  decide +kernel

private theorem prefix_two_ten_checked :
    secondLevel.all (fun s => (scan s [10,9,17,14,9,0] growth).all
      (fun t => decide (t ∈ states))) = true := by
  decide +kernel

theorem initial_three (a b c : List Nat) (z : Nat)
    (hz : z=1 ∨ z=10)
    (h0 : a ∈ scan initial [9,10,1,2,5,11] growth)
    (h1 : b ∈ scan a [17,7,8,17,15,11] growth)
    (h2 : c ∈ scan b [z,9,17,14,9,0] growth) : c ∈ states := by
  have ha : a ∈ firstLevel :=
    of_decide_eq_true ((List.all_eq_true.mp prefix_zero_checked) a h0)
  have hb : b ∈ secondLevel :=
    of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp prefix_one_checked) a ha)) b h1)
  rcases hz with rfl | rfl
  · exact of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp prefix_two_one_checked) b hb)) c h2)
  · exact of_decide_eq_true ((List.all_eq_true.mp
      ((List.all_eq_true.mp prefix_two_ten_checked) b hb)) c h2)

def CheckStep (s : List Nat) : Bool :=
  (List.range 19).all fun q =>
    (feed s q growth).all fun p =>
      if p.2 = 0 then decide (p.1 ∈ states) else true

private theorem all_cons_true {α : Type} {p : α → Bool}
    {a : α} {as : List α}
    (ha : p a = true) (ht : as.all p = true) :
    (a :: as).all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rcases List.mem_cons.mp hx with heq | hmem
  · subst x
    exact ha
  · exact (List.all_eq_true.mp ht) x hmem

private theorem closed_00 :
    CheckStep [4, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_01 :
    CheckStep [10, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_02 :
    CheckStep [32, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_03 :
    CheckStep [38, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_04 :
    CheckStep [2, 5, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_05 :
    CheckStep [2, 11, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_06 :
    CheckStep [29, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_07 :
    CheckStep [35, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_08 :
    CheckStep [12, 5, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_09 :
    CheckStep [12, 11, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_10 :
    CheckStep [18, 5, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_11 :
    CheckStep [18, 11, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_12 :
    CheckStep [24, 17, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_13 :
    CheckStep [24, 23, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_14 :
    CheckStep [30, 17, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_15 :
    CheckStep [30, 23, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_16 :
    CheckStep [1, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_17 :
    CheckStep [7, 2, 1, 1, 3] = true := by
  decide +kernel

private theorem closed_18 :
    CheckStep [9, 5, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_19 :
    CheckStep [9, 11, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_20 :
    CheckStep [15, 5, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_21 :
    CheckStep [15, 11, 2, 0, 3] = true := by
  decide +kernel

private theorem closed_22 :
    CheckStep [21, 17, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_23 :
    CheckStep [21, 23, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_24 :
    CheckStep [27, 17, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_25 :
    CheckStep [27, 23, 0, 1, 3] = true := by
  decide +kernel

private theorem closed_26 :
    CheckStep [12, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_27 :
    CheckStep [18, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_28 :
    CheckStep [9, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_29 :
    CheckStep [15, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_30 :
    CheckStep [4, 16, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_31 :
    CheckStep [4, 22, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_32 :
    CheckStep [10, 16, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_33 :
    CheckStep [10, 22, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_34 :
    CheckStep [24, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_35 :
    CheckStep [30, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_36 :
    CheckStep [1, 16, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_37 :
    CheckStep [1, 22, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_38 :
    CheckStep [7, 16, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_39 :
    CheckStep [7, 22, 3, 1, 3] = true := by
  decide +kernel

private theorem closed_40 :
    CheckStep [21, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_41 :
    CheckStep [27, 37, 2, 1, 3] = true := by
  decide +kernel

private theorem closed_42 :
    CheckStep [37, 8, 1, 0, 3] = true := by
  decide +kernel

private theorem closed_43 :
    CheckStep [37, 14, 1, 0, 3] = true := by
  decide +kernel

private theorem closed_44 :
    CheckStep [24, 28, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_45 :
    CheckStep [24, 34, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_46 :
    CheckStep [30, 28, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_47 :
    CheckStep [30, 34, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_48 :
    CheckStep [21, 28, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_49 :
    CheckStep [21, 34, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_50 :
    CheckStep [27, 28, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_51 :
    CheckStep [27, 34, 3, 0, 3] = true := by
  decide +kernel

private theorem closed_52 :
    CheckStep [28, 13, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_53 :
    CheckStep [28, 19, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_54 :
    CheckStep [34, 13, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_55 :
    CheckStep [34, 19, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_56 :
    CheckStep [25, 13, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_57 :
    CheckStep [25, 19, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_58 :
    CheckStep [31, 13, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_59 :
    CheckStep [31, 19, 3, 2, 3] = true := by
  decide +kernel

private theorem closed_all : states.all CheckStep = true :=
  (all_cons_true closed_00 (all_cons_true closed_01 (all_cons_true closed_02 (all_cons_true closed_03 (all_cons_true closed_04 (all_cons_true closed_05 (all_cons_true closed_06 (all_cons_true closed_07 (all_cons_true closed_08 (all_cons_true closed_09 (all_cons_true closed_10 (all_cons_true closed_11 (all_cons_true closed_12 (all_cons_true closed_13 (all_cons_true closed_14 (all_cons_true closed_15 (all_cons_true closed_16 (all_cons_true closed_17 (all_cons_true closed_18 (all_cons_true closed_19 (all_cons_true closed_20 (all_cons_true closed_21 (all_cons_true closed_22 (all_cons_true closed_23 (all_cons_true closed_24 (all_cons_true closed_25 (all_cons_true closed_26 (all_cons_true closed_27 (all_cons_true closed_28 (all_cons_true closed_29 (all_cons_true closed_30 (all_cons_true closed_31 (all_cons_true closed_32 (all_cons_true closed_33 (all_cons_true closed_34 (all_cons_true closed_35 (all_cons_true closed_36 (all_cons_true closed_37 (all_cons_true closed_38 (all_cons_true closed_39 (all_cons_true closed_40 (all_cons_true closed_41 (all_cons_true closed_42 (all_cons_true closed_43 (all_cons_true closed_44 (all_cons_true closed_45 (all_cons_true closed_46 (all_cons_true closed_47 (all_cons_true closed_48 (all_cons_true closed_49 (all_cons_true closed_50 (all_cons_true closed_51 (all_cons_true closed_52 (all_cons_true closed_53 (all_cons_true closed_54 (all_cons_true closed_55 (all_cons_true closed_56 (all_cons_true closed_57 (all_cons_true closed_58 (all_cons_true closed_59 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem zero_step (s t : List Nat) (q : Nat)
    (hs : s ∈ states) (hq : q < 19)
    (he : (t,0) ∈ feed s q growth) : t ∈ states := by
  have hc := (List.all_eq_true.mp closed_all) s hs
  change (List.range 19).all (fun q =>
    (feed s q growth).all (fun p =>
      if p.2=0 then decide (p.1 ∈ states) else true)) = true at hc
  have hqmem : q ∈ List.range 19 := List.mem_range.mpr hq
  have hp := (List.all_eq_true.mp
    ((List.all_eq_true.mp hc) q hqmem)) (t,0) he
  change (if (0:Nat)=0 then decide (t ∈ states) else true) = true at hp
  simp only [if_pos rfl] at hp
  exact of_decide_eq_true hp

def Balanced (s : Nat) : Bool := decide (s % 2 = s / 2 % 2)

def closesZero : List Nat → Bool
  | [j,h,g,f,e] =>
      if j%2 = j/2%2 then
        let z := 2*(j/4)
        if (z+h%2)/10 = h/2%2 then
          (feed [g,f,e] ((z+h%2)%10+h/4) [0,0,0]).any fun p =>
            decide (p.2=0) && p.1.all Balanced
        else false
      else false
  | _ => false

private theorem closed_centre_checked :
    states.all (fun s => decide (closesZero s = false)) = true := by
  decide +kernel

theorem terminal_impossible (j h g f e : Nat) (tail : List Nat)
    (hs : [j,h,g,f,e] ∈ states)
    (hj : j%2 = j/2%2)
    (hh : (2*(j/4)+h%2)/10 = h/2%2)
    (he : (tail,0) ∈ feed [g,f,e]
      ((2*(j/4)+h%2)%10+h/4) [0,0,0])
    (hbal : ∀ s, s ∈ tail → s%2 = s/2%2) : False := by
  have hf : closesZero [j,h,g,f,e] = false :=
    of_decide_eq_true ((List.all_eq_true.mp closed_centre_checked)
      [j,h,g,f,e] hs)
  have ht : closesZero [j,h,g,f,e] = true := by
    simp only [closesZero, hj, hh, if_true]
    apply List.any_eq_true.mpr
    refine ⟨(tail,0),he,?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rfl,?_⟩
    apply List.all_eq_true.mpr
    intro s hm
    simpa only [Balanced,decide_eq_true_eq] using hbal s hm
  rw [hf] at ht
  exact Bool.false_ne_true ht

#print axioms initial_three
#print axioms zero_step
#print axioms terminal_impossible

end Actual196FullBCentreFinite
