import P196.Agent117P2641.Agent124PrefixR

/-! Two fifth-column refinements of the actual196 overflow predecessor branch.
The existing122 long inverse rows are reused; six exact short source rows close
all549 admissible full source words below width5. Both targets retain rank8.
The proof keeps the projected width and the actual ordinary-time bridge. -/
namespace Direct196Overflow.Prefix1011Fifth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.Certificate
open SevenColumn.ShortBoundary Agent124.PrefixK Agent124.PrefixR
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def target (c : Fin 2) : List Nat :=
  if c.val=0 then [11,0,11,11,0] else [11,0,11,11,11]

def tree : RankTree :=
  (.node 3012884 [4,2,4,17,16] 1
    (.node 2736768 [2,0,0,1,8] 1
      (.node 2658421 [1,7,11,0,17] 0
        (.node 2606428 [1,0,0,0,8] 0
          (.node 240081 [16,0,0,16] 4
            (.node 157761 [4,0,0,4] 2
              (.node 144041 [2,0,0,2] 1
                (.node 137181 [1,0,0,1] 0
                  .empty
                  .empty)
                .empty)
              (.node 185201 [8,0,0,8] 3
                .empty
                .empty))
            (.node 2606422 [1,0,0,0,2] 0
              (.node 243501 [16,9,9,16] 0
                .empty
                .empty)
              (.node 2606423 [1,0,0,0,3] 0
                .empty
                .empty)))
          (.node 2610706 [1,0,11,16,11] 0
            (.node 2606439 [1,0,0,1,0] 0
              (.node 2606434 [1,0,0,0,14] 0
                .empty
                .empty)
              (.node 2610702 [1,0,11,16,7] 0
                .empty
                .empty))
            (.node 2610708 [1,0,11,16,13] 0
              (.node 2610707 [1,0,11,16,12] 0
                .empty
                .empty)
              (.node 2610709 [1,0,11,16,14] 0
                .empty
                .empty))))
        (.node 2721332 [1,16,14,6,0] 0
          (.node 2713582 [1,15,11,16,2] 0
            (.node 2713561 [1,15,11,15,0] 0
              (.node 2658422 [1,7,11,0,18] 0
                .empty
                .empty)
              (.node 2713562 [1,15,11,15,1] 0
                .empty
                .empty))
            (.node 2721311 [1,16,14,4,17] 0
              (.node 2713583 [1,15,11,16,3] 0
                .empty
                .empty)
              (.node 2721312 [1,16,14,4,18] 0
                .empty
                .empty)))
          (.node 2736746 [2,0,0,0,5] 1
            (.node 2721741 [1,16,15,8,10] 0
              (.node 2721333 [1,16,14,6,1] 0
                .empty
                .empty)
              (.node 2721742 [1,16,15,8,11] 0
                .empty
                .empty))
            (.node 2736748 [2,0,0,0,7] 1
              (.node 2736747 [2,0,0,0,6] 1
                .empty
                .empty)
              (.node 2736758 [2,0,0,0,17] 1
                .empty
                .empty)))))
      (.node 2944210 [3,11,4,13,8] 1
        (.node 2744957 [2,1,3,14,8] 1
          (.node 2744945 [2,1,3,13,15] 1
            (.node 2736780 [2,0,0,2,1] 1
              (.node 2736779 [2,0,0,2,0] 1
                .empty
                .empty)
              (.node 2744492 [2,1,2,8,18] 0
                .empty
                .empty))
            (.node 2744953 [2,1,3,14,4] 1
              (.node 2744946 [2,1,3,13,16] 1
                .empty
                .empty)
              (.node 2744955 [2,1,3,14,6] 1
                .empty
                .empty)))
          (.node 2944164 [3,11,4,11,0] 0
            (.node 2840401 [2,15,2,2,15] 1
              (.node 2744958 [2,1,3,14,9] 1
                .empty
                .empty)
              (.node 2840403 [2,15,2,2,17] 1
                .empty
                .empty))
            (.node 2944167 [3,11,4,11,3] 1
              (.node 2944165 [3,11,4,11,1] 1
                .empty
                .empty)
              (.node 2944207 [3,11,4,13,5] 1
                .empty
                .empty))))
        (.node 2960544 [3,13,11,18,2] 1
          (.node 2959686 [3,13,9,10,18] 0
            (.node 2959683 [3,13,9,10,15] 1
              (.node 2959682 [3,13,9,10,14] 1
                .empty
                .empty)
              (.node 2959684 [3,13,9,10,16] 1
                .empty
                .empty))
            (.node 2959728 [3,13,9,13,3] 1
              (.node 2959725 [3,13,9,13,0] 1
                .empty
                .empty)
              (.node 2960542 [3,13,11,18,0] 1
                .empty
                .empty)))
          (.node 2997417 [4,0,0,1,15] 2
            (.node 2997395 [4,0,0,0,12] 2
              (.node 2997394 [4,0,0,0,11] 2
                .empty
                .empty)
              (.node 2997397 [4,0,0,0,14] 2
                .empty
                .empty))
            (.node 2997459 [4,0,0,4,0] 2
              (.node 2997437 [4,0,0,2,16] 2
                .empty
                .empty)
              (.node 2997461 [4,0,0,4,2] 2
                .empty
                .empty))))))
    (.node 3549698 [8,4,9,18,4] 0
      (.node 3436411 [7,7,0,2,14] 2
        (.node 3198209 [5,10,5,5,15] 7
          (.node 3013789 [4,2,7,8,9] 2
            (.node 3013772 [4,2,7,7,11] 2
              (.node 3012886 [4,2,4,17,18] 0
                .empty
                .empty)
              (.node 3013774 [4,2,7,7,13] 2
                .empty
                .empty))
            (.node 3013797 [4,2,7,8,17] 2
              (.node 3013794 [4,2,7,8,14] 2
                .empty
                .empty)
              (.node 3198204 [5,10,5,5,10] 7
                .empty
                .empty)))
          (.node 3405800 [7,2,10,6,12] 2
            (.node 3405716 [7,2,10,2,4] 2
              (.node 3405714 [7,2,10,2,2] 1
                .empty
                .empty)
              (.node 3405719 [7,2,10,2,7] 2
                .empty
                .empty))
            (.node 3436406 [7,7,0,2,9] 5
              (.node 3405805 [7,2,10,6,17] 2
                .empty
                .empty)
              (.node 3436409 [7,7,0,2,12] 5
                .empty
                .empty))))
        (.node 3518694 [8,0,0,1,8] 3
          (.node 3438128 [7,7,4,17,2] 2
            (.node 3436494 [7,7,0,7,2] 2
              (.node 3436414 [7,7,0,2,17] 1
                .empty
                .empty)
              (.node 3436499 [7,7,0,7,7] 5
                .empty
                .empty))
            (.node 3518689 [8,0,0,1,3] 3
              (.node 3438132 [7,7,4,17,6] 2
                .empty
                .empty)
              (.node 3518690 [8,0,0,1,4] 3
                .empty
                .empty)))
          (.node 3518819 [8,0,0,8,0] 3
            (.node 3518775 [8,0,0,5,13] 3
              (.node 3518734 [8,0,0,3,10] 3
                .empty
                .empty)
              (.node 3518780 [8,0,0,5,18] 0
                .empty
                .empty))
            (.node 3549650 [8,4,9,15,13] 2
              (.node 3518823 [8,0,0,8,4] 3
                .empty
                .empty)
              (.node 3549654 [8,4,9,15,17] 1
                .empty
                .empty)))))
      (.node 4396890 [14,14,0,14,5] 3
        (.node 4334988 [14,5,0,5,5] 2
          (.node 3551489 [8,4,14,17,9] 3
            (.node 3551445 [8,4,14,15,3] 3
              (.node 3549703 [8,4,9,18,9] 0
                .empty
                .empty)
              (.node 3551449 [8,4,14,15,7] 3
                .empty
                .empty))
            (.node 3913810 [11,0,11,11,0] 8
              (.node 3551494 [8,4,14,17,14] 3
                .empty
                .empty)
              (.node 3913821 [11,0,11,11,11] 8
                .empty
                .empty)))
          (.node 4335168 [14,5,0,14,14] 3
            (.node 4334997 [14,5,0,5,14] 3
              (.node 4334992 [14,5,0,5,9] 3
                .empty
                .empty)
              (.node 4335159 [14,5,0,14,5] 3
                .empty
                .empty))
            (.node 4396723 [14,14,0,5,9] 6
              (.node 4396719 [14,14,0,5,5] 6
                .empty
                .empty)
              (.node 4396728 [14,14,0,5,14] 2
                .empty
                .empty))))
        (.node 4561451 [16,0,0,11,7] 4
          (.node 4561280 [16,0,0,2,7] 4
            (.node 4400139 [14,14,9,14,5] 3
              (.node 4396899 [14,14,0,14,14] 6
                .empty
                .empty)
              (.node 4400148 [14,14,9,14,14] 3
                .empty
                .empty))
            (.node 4561289 [16,0,0,2,16] 4
              (.node 4561282 [16,0,0,2,9] 4
                .empty
                .empty)
              (.node 4561368 [16,0,0,7,0] 4
                .empty
                .empty)))
          (.node 4626431 [16,9,9,11,7] 4
            (.node 4561539 [16,0,0,16,0] 4
              (.node 4561460 [16,0,0,11,16] 1
                .empty
                .empty)
              (.node 4561548 [16,0,0,16,9] 4
                .empty
                .empty))
            (.node 4626519 [16,9,9,16,0] 4
              (.node 4626440 [16,9,9,11,16] 4
                .empty
                .empty)
              (.node 4626528 [16,9,9,16,9] 4
                .empty
                .empty)))))))

/-- Complete long rows, every exact short transition, and both target ranks.
In particular the short input[16,0,0,16] is retained rather than discarded. -/
theorem certificate_checked :
    CheckedRows tree (longPred 5) ∧
    (shortWordsK 5).all (shortDescentOK tree)=true ∧
    ∀ c : Fin 2, lookup tree (target c)=some 8 := by
  constructor
  · unfold CheckedRows
    decide +kernel
  · constructor <;> decide +kernel

private theorem rows_closed : RowsClosed 5 (lookup tree) := by
  intro w r hb hr q hq
  exact checkedRows_closed certificate_checked.1 hr hq

private theorem short_closed : ShortClosed 5 (lookup tree) := by
  intro w hw r hr
  exact shortDescentOK_sound
    (List.all_eq_true.mp certificate_checked.2.1 w hw) hr

/-- All actual admissible ancestries reaching either target have length≤8,
including those that cross from a shorter complete word into width5. -/
theorem iterated_prefix_ancestry (c : Fin 2) (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q)
    (hp : projectK 5 (iterPairs q L t).2 (iterPairs q L t).1=target c) :
    t≤8 := by
  have hr : lookup tree (projectK 5 (iterPairs q L t).2 (iterPairs q L t).1)=some 8 := by
    rw [hp]
    exact certificate_checked.2.2 c
  exact actual_iterPairs_rank_R (k:=5) (R:=lookup tree) (by decide)
    rows_closed short_closed q L ha t hr

/-- Exact ordinary ancestry with canonical target digits. The existing
projectK operation preserves all width assumptions, including short cases. -/
theorem ordinary_prefix_ancestry (n t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 2) (hn : 0<n) (hc : Canonical (orbit n t) d L)
    (hp : projectK 5 (columnSum d L) L=target c) :
    t≤8 := by
  obtain ⟨d0,L0,h0⟩ := canonical_exists n hn
  let q0 := columnSum d0 L0
  have ha : Admissible L0 q0 := canonical_admissible n d0 L0 h0
  obtain ⟨e,he,hrep⟩ :=
    iterPairs_representation n d0 q0 L0 t h0 (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hc
  rw [←hwidth] at hp
  have hcols : ∀ i,i<(iterPairs q0 L0 t).1 →
      columnSum e (iterPairs q0 L0 t).1 i =
      columnSum d (iterPairs q0 L0 t).1 i := by
    intro i hi
    unfold columnSum reflected
    rw [hdigits i hi,hdigits ((iterPairs q0 L0 t).1-1-i) (by omega)]
  have hproject :
      projectK 5 (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1=target c := by
    rw [←projectK_congr 5 (columnSum e (iterPairs q0 L0 t).1)
      (iterPairs q0 L0 t).2 (iterPairs q0 L0 t).1 hrep]
    rw [projectK_congr 5 (columnSum e (iterPairs q0 L0 t).1)
      (columnSum d (iterPairs q0 L0 t).1) (iterPairs q0 L0 t).1 hcols]
    exact hp
  exact iterated_prefix_ancestry c q0 L0 t ha hproject

/-- Neither target can precede a hypothetical actual196 palindrome.
The only permitted times are already covered by the accepted finite100 result. -/
theorem no_196_palindrome_after_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (c : Fin 2) (hc : Canonical (orbit 196 t) d L)
    (hpal : Palindrome (orbit 196 (t+1))) :
    projectK 5 (columnSum d L) L≠target c := by
  intro hp
  have ht := ordinary_prefix_ancestry 196 t d L c (by decide) hc hp
  exact no_palindrome_through_100 (t+1) (by omega) hpal

/-- The uniform ancestry bound is sharp. This control already visits earlier
palindromes; it is not a first-palindrome statement or a196 orbit. Its short
width-four source is why the exact short-transition check is essential. -/
theorem bound_is_sharp :
    orbit 1000 8=605605 ∧
    ∃ d : Nat → Nat, Canonical (orbit 1000 8) d 6 ∧
      projectK 5 (columnSum d 6) 6=target ⟨0,by decide⟩ := by
  have he : orbit 1000 8=605605 := by decide +kernel
  refine ⟨he,fun i => (605605 / 10^i)%10,?_,?_⟩
  · rw [he]
    refine ⟨by decide,?_,by decide +kernel,by decide +kernel⟩
    intro i hi
    change (605605 / 10^i)%10≤9
    omega
  · decide +kernel

#print axioms certificate_checked
#print axioms iterated_prefix_ancestry
#print axioms ordinary_prefix_ancestry
#print axioms no_196_palindrome_after_prefix
#print axioms bound_is_sharp
end Direct196Overflow.Prefix1011Fifth
