import P196.Boundaries.UniformCaps.NeutralNineCap.SparsePrefixCharge
import P196.Boundaries.UniformCaps.NeutralNineCap.RootPenultimate

/-! A third-defect consequence for an actual neutral right-cap return.
Existing physical-window and arbitrary-prefix suffix lemmas are reused.
The only new finite checks concern the exact terminal word[9,1,4].
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RootSuffixObstruction N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Direct references to the exact imported window proofs. Lean's numeric
-- private-name component is constructed without reproving either lemma.
macro "existingNeutralRootEvenWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.UniformCaps.NeutralNineCap.RootPenultimate 0)
    "NeutralNineCap") "original_even_window"))

macro "existingNeutralRootOddWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.Boundaries.UniformCaps.NeutralNineCap.RootPenultimate 0)
    "NeutralNineCap") "original_odd_window"))

private def tail914_first : List (List Nat) := [[10,5],[11,5]]
private def tail914_second : List (List Nat) := [[0,11],[1,11],[2,11],[3,11]]

private theorem tail914_check0 : ∀ c : Fin 2,
    Good tail914_first 5 (evenTail [9,1,4] c.val 1 0) := by decide +kernel

private theorem tail914_check1 : ∀ S ∈ tail914_first,
    ∀ c : Fin 2, Good tail914_second 10 (oddTail S c.val 5) := by decide +kernel

private theorem tail914_check2 : ∀ S ∈ tail914_second, S≠[] ∧
    ∀ c : Fin 2, Good [] 2 (evenTail S c.val 1 0) := by decide +kernel

/-- The first three complete physical windows reject[9,1,4] even when its
leading9 belongs to the actual neutral collar rather than the variable cap. -/
theorem returning_neutral_full_root_not_tail914 (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) : [9,9]++Q 0≠P++[9,1,4] := by
  intro hroot
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have hw0 :=
    existingNeutralRootEvenWindow
      0 (C 0) (Q 0) (Q 1) (Or.inl rfl) h0.1 h0.2
  rw [hroot] at hw0
  have hb0 : bounded (P++[9,1,4]) := by rw [←hroot]; exact h0.2.1
  have ht1 := even_step P [9,1,4] ([9,9]++Q 1) (C 0) 1 0 (9*C 0) 5
    h0.1 hb0 (by simp) (by simpa using hw0) tail914_first tail914_check0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hw1 :=
    existingNeutralRootOddWindow
      (C 1) (Q 1) (Q 2) h1.1 h1.2
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.2.1
  have ht2 := odd_step P1 S ([9,9]++Q 2) (C 1) 5 h1.1 hb1 hw1
    tail914_second (tail914_check1 S hS)
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := tail914_check2 S hS
  have hw2 :=
    existingNeutralRootEvenWindow
      2 (C 2) (Q 2) (Q 3) (Or.inr rfl) h2.1 h2.2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.2.1
  have ht3 := even_step P2 S ([9,9]++Q 3) (C 2) 1 0 (9*C 2) 2 h2.1 hb2 hc2.1
    (by simpa using hw2) [] hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact List.not_mem_nil hS

/-- This includes width2: the preceding9 is then supplied by the retained
two-cell physical collar. No arbitrary-width prefix can evade the border. -/
theorem returning_neutral_root_not_nines_one_four (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q) (n : Nat) :
    Q 0≠List.replicate n 9++[1,4] := by
  intro hroot
  apply returning_neutral_full_root_not_tail914 C Q h (List.replicate (n+1) 9)
  rw [hroot]
  calc
    [9,9]++(List.replicate n 9++[1,4]) = List.replicate (n+2) 9++[1,4] := by
      simp only [List.replicate_succ,List.cons_append,List.nil_append]
    _ = List.replicate (n+1) 9++[9,1,4] := by
      change List.replicate ((n+1)+1) 9++[1,4] =
        List.replicate (n+1) 9++(List.replicate 1 9++[1,4])
      rw [←List.replicate_append_replicate (n:=n+1) (m:=1) (a:=9)]
      exact List.append_assoc _ _ _

/-- The checked penultimate options and root charge reduce a hypothetical
two-defect root to the forbidden neutral-prefix+[1,4] form. -/
theorem returning_neutral_root_not_two_defects_shape (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (n x : Nat) :
    Q 0≠List.replicate n 9++[x,4] := by
  intro hroot
  have hx := returning_neutral_root_penultimate_options C Q h
    (List.replicate n 9) x 4 hroot
  rcases hx with rfl|rfl
  · exact returning_neutral_root_not_nines_one_four C Q h n hroot
  · have hr := returning_neutral_root_charge C Q hW hpos h
    by_cases hn : n%2=0
    · have hm : (n+2)%2=0 := by omega
      simp [hroot,alternatingSum_append,neutral_prefix_charge,alternatingSum,
        paritySign_mod,hn,hm] at hr <;> omega
    · have hm : (n+2)%2≠0 := by omega
      simp [hroot,alternatingSum_append,neutral_prefix_charge,alternatingSum,
        paritySign_mod,hn,hm] at hr <;> omega

/-- Every positive constant-width accepted228 neutral right-cap return has
at least three non-nine coefficients at phase zero. -/
theorem returning_neutral_root_three_defects (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) :
    3≤((Q 0).filter (fun x => decide (x≠9))).length := by
  have htwo := returning_neutral_root_two_defects C Q hW hpos h
  have hlen : 2≤(Q 0).length := Nat.le_trans htwo (List.length_filter_le _ _)
  rcases List.eq_nil_or_concat (Q 0) with hz|⟨R,a,hr⟩
  · simp only [hz,List.length_nil] at hlen
    omega
  · rw [List.concat_eq_append] at hr
    rcases List.eq_nil_or_concat R with hz|⟨P,x,hp⟩
    · simp only [hr,hz,List.nil_append,List.length_cons,List.length_nil] at hlen
      omega
    · rw [List.concat_eq_append] at hp
      have hroot : Q 0=P++[x,a] := by
        simpa only [hp,List.append_assoc,List.singleton_append] using hr
      have ha := (returning_neutral_root_terminal_four C Q h (P++[x]) a
        (by simpa only [List.append_assoc,List.singleton_append] using hroot)).1
      subst a
      have hx := returning_neutral_root_penultimate_options C Q h P x 4 hroot
      have hxn : x≠9 := by rcases hx with rfl|rfl <;> decide
      have hPn : P≠List.replicate P.length 9 := by
        intro hp
        apply returning_neutral_root_not_two_defects_shape C Q hW hpos h P.length x
        exact hroot.trans (congrArg (fun W : List Nat => W++[x,4]) hp)
      have hcount : 0<(P.filter (fun x => decide (x≠9))).length := by
        apply Classical.byContradiction
        intro hn
        have hz : P.filter (fun x => decide (x≠9))=[] :=
          List.length_eq_zero_iff.mp (by omega)
        have hall : ∀ x ∈ P, x=9 := by
          intro x hx
          have hh := (List.filter_eq_nil_iff.mp hz) x hx
          simpa using hh
        exact hPn (List.eq_replicate_of_mem hall)
      rw [hroot,List.filter_append]
      simp only [List.filter_cons,decide_eq_true hxn,
        decide_eq_true (show (4:Nat)≠9 by decide),ite_true,List.filter_nil,
        List.length_append,List.length_cons,List.length_nil]
      omega

#print axioms returning_neutral_full_root_not_tail914
#print axioms returning_neutral_root_not_nines_one_four
#print axioms returning_neutral_root_not_two_defects_shape
#print axioms returning_neutral_root_three_defects
end NeutralNineCap
