import P196.Agent104P620Witness.FastInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Actual exclusions for the zero-second branch of the incoming
[2,2,1,0,10] history. The finite data are untrusted: complete rows use
the accepted fast inverse, whose membership is equivalent to the original
inverse. Every node separately breaks width-five reflection. The actual
predecessor is the SAME canonical orbit row, with both carry modes retained.
The certificate framework and actual-width pattern reuse accepted proofs;
only these connected two prefix exclusions are new claims.
-/
namespace Actual196ElevenZeroTenNineObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn SevenColumn.Certificate
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def BreaksFiveReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 4 0 ∨ p.getD 1 0 ≠ p.getD 3 0

private def ranks : RankTree :=
  (.node 3014147 [4,2,8,8,6] 2 (.node 2737373 [2,0,1,14,5] 1 (.node 2658365 [1,7,10,16,18] 0 (.node 2606748 [1,0,0,17,5] 0 (.node 2606607 [1,0,0,9,16] 0 (.node 2606526 [1,0,0,5,11] 0 (.node 2606522 [1,0,0,5,7] 0 (.node 2606521 [1,0,0,5,6] 0 .empty .empty) (.node 2606525 [1,0,0,5,10] 0 .empty .empty)) (.node 2606533 [1,0,0,5,18] 0 (.node 2606532 [1,0,0,5,17] 0 .empty .empty) (.node 2606535 [1,0,0,6,1] 0 .empty .empty))) (.node 2606735 [1,0,0,16,11] 0 (.node 2606702 [1,0,0,14,16] 0 (.node 2606701 [1,0,0,14,15] 0 .empty .empty) (.node 2606734 [1,0,0,16,10] 0 .empty .empty)) (.node 2606745 [1,0,0,17,2] 0 (.node 2606738 [1,0,0,16,14] 0 .empty .empty) .empty))) (.node 2610786 [1,0,12,1,15] 0 (.node 2610775 [1,0,12,1,4] 0 (.node 2610771 [1,0,12,1,0] 0 (.node 2606749 [1,0,0,17,6] 0 .empty .empty) (.node 2610774 [1,0,12,1,3] 0 .empty .empty)) (.node 2610783 [1,0,12,1,12] 0 (.node 2610782 [1,0,12,1,11] 0 .empty .empty) .empty)) (.node 2658316 [1,7,10,14,7] 6 (.node 2654002 [1,6,17,15,6] 0 (.node 2646234 [1,5,15,5,9] 0 .empty .empty) (.node 2654026 [1,6,17,16,11] 0 .empty .empty)) (.node 2658363 [1,7,10,16,16] 0 (.node 2658317 [1,7,10,14,8] 6 .empty .empty) .empty)))) (.node 2736945 [2,0,0,10,14] 1 (.node 2721705 [1,16,15,6,12] 0 (.node 2658394 [1,7,10,18,9] 0 (.node 2658387 [1,7,10,18,2] 0 (.node 2658386 [1,7,10,18,1] 0 .empty .empty) (.node 2658389 [1,7,10,18,4] 0 .empty .empty)) (.node 2711281 [1,15,5,9,0] 0 (.node 2711271 [1,15,5,8,9] 0 .empty .empty) (.node 2711282 [1,15,5,9,1] 0 .empty .empty))) (.node 2721729 [1,16,15,7,17] 0 (.node 2721718 [1,16,15,7,6] 0 (.node 2721717 [1,16,15,7,5] 0 .empty .empty) (.node 2721719 [1,16,15,7,7] 0 .empty .empty)) (.node 2736944 [2,0,0,10,13] 1 (.node 2736943 [2,0,0,10,12] 1 .empty .empty) .empty))) (.node 2736972 [2,0,0,12,3] 1 (.node 2736965 [2,0,0,11,15] 1 (.node 2736951 [2,0,0,11,1] 1 (.node 2736950 [2,0,0,11,0] 1 .empty .empty) (.node 2736953 [2,0,0,11,3] 1 .empty .empty)) (.node 2736971 [2,0,0,12,2] 1 (.node 2736966 [2,0,0,11,16] 1 .empty .empty) .empty)) (.node 2737352 [2,0,1,13,3] 1 (.node 2737286 [2,0,1,9,13] 1 (.node 2737285 [2,0,1,9,12] 1 .empty .empty) (.node 2737351 [2,0,1,13,2] 1 .empty .empty)) (.node 2737359 [2,0,1,13,10] 1 (.node 2737358 [2,0,1,13,9] 1 .empty .empty) .empty))))) (.node 2960496 [3,13,11,15,11] 1 (.node 2831592 [2,13,15,14,3] 1 (.node 2745123 [2,1,4,4,3] 1 (.node 2745101 [2,1,4,3,0] 1 (.node 2737380 [2,0,1,14,12] 1 (.node 2737374 [2,0,1,14,6] 1 .empty .empty) (.node 2737381 [2,0,1,14,13] 1 .empty .empty)) (.node 2745108 [2,1,4,3,7] 1 (.node 2745102 [2,1,4,3,1] 1 .empty .empty) (.node 2745109 [2,1,4,3,8] 1 .empty .empty))) (.node 2816027 [2,11,10,11,18] 1 (.node 2745130 [2,1,4,4,10] 1 (.node 2745124 [2,1,4,4,4] 1 .empty .empty) (.node 2745131 [2,1,4,4,11] 1 .empty .empty)) (.node 2831546 [2,13,15,11,14] 1 (.node 2831545 [2,13,15,11,13] 1 .empty .empty) .empty))) (.node 2840319 [2,15,1,17,9] 1 (.node 2840270 [2,15,1,14,17] 1 (.node 2840175 [2,15,1,9,17] 7 (.node 2840173 [2,15,1,9,15] 7 .empty .empty) (.node 2840267 [2,15,1,14,14] 1 .empty .empty)) (.node 2840316 [2,15,1,17,6] 1 (.node 2840314 [2,15,1,17,4] 1 .empty .empty) .empty)) (.node 2960470 [3,13,11,14,4] 1 (.node 2939965 [3,10,11,18,0] 1 (.node 2939945 [3,10,11,16,18] 1 .empty .empty) (.node 2939967 [3,10,11,18,2] 1 .empty .empty)) (.node 2960495 [3,13,11,15,10] 1 (.node 2960471 [3,13,11,14,5] 1 .empty .empty) .empty)))) (.node 2997825 [4,0,1,4,5] 2 (.node 2997782 [4,0,1,2,0] 0 (.node 2960519 [3,13,11,16,15] 1 (.node 2960499 [3,13,11,15,14] 1 (.node 2960497 [3,13,11,15,12] 1 .empty .empty) (.node 2960518 [3,13,11,16,14] 1 .empty .empty)) (.node 2997771 [4,0,1,1,8] 2 (.node 2997769 [4,0,1,1,6] 2 .empty .empty) (.node 2997772 [4,0,1,1,9] 2 .empty .empty))) (.node 2997812 [4,0,1,3,11] 2 (.node 2997786 [4,0,1,2,4] 2 (.node 2997784 [4,0,1,2,2] 2 .empty .empty) (.node 2997789 [4,0,1,2,7] 2 .empty .empty)) (.node 2997815 [4,0,1,3,14] 2 (.node 2997814 [4,0,1,3,13] 2 .empty .empty) .empty))) (.node 2998631 [4,0,3,8,13] 2 (.node 2998599 [4,0,3,7,0] 2 (.node 2998586 [4,0,3,6,6] 2 (.node 2997827 [4,0,1,4,7] 2 .empty .empty) (.node 2998588 [4,0,3,6,8] 2 .empty .empty)) (.node 2998629 [4,0,3,8,11] 2 (.node 2998601 [4,0,3,7,2] 2 .empty .empty) .empty)) (.node 3014106 [4,2,8,6,3] 2 (.node 2998644 [4,0,3,9,7] 2 (.node 2998642 [4,0,3,9,5] 2 .empty .empty) (.node 3014104 [4,2,8,6,1] 2 .empty .empty)) (.node 3014120 [4,2,8,6,17] 2 (.node 3014118 [4,2,8,6,15] 2 .empty .empty) .empty)))))) (.node 3552199 [8,4,16,16,16] 3 (.node 3519470 [8,0,2,4,5] 3 (.node 3396978 [7,1,4,17,6] 2 (.node 3197919 [5,10,4,9,10] 8 (.node 3149097 [5,3,2,4,18] 2 (.node 3014160 [4,2,8,9,0] 2 (.node 3014149 [4,2,8,8,8] 2 .empty .empty) (.node 3014162 [4,2,8,9,2] 2 .empty .empty)) (.node 3180134 [5,7,12,4,9] 4 (.node 3180133 [5,7,12,4,8] 4 .empty .empty) (.node 3180228 [5,7,12,9,8] 4 .empty .empty))) (.node 3396933 [7,1,4,14,18] 2 (.node 3198013 [5,10,4,14,9] 4 (.node 3197924 [5,10,4,9,15] 8 .empty .empty) (.node 3198018 [5,10,4,14,14] 7 .empty .empty)) (.node 3396977 [7,1,4,17,5] 2 (.node 3396973 [7,1,4,17,1] 2 .empty .empty) .empty))) (.node 3438078 [7,7,4,14,9] 5 (.node 3438035 [7,7,4,12,4] 2 (.node 3437986 [7,7,4,9,12] 5 (.node 3437984 [7,7,4,9,10] 5 .empty .empty) (.node 3438033 [7,7,4,12,2] 2 .empty .empty)) (.node 3438040 [7,7,4,12,9] 5 (.node 3438037 [7,7,4,12,6] 2 .empty .empty) .empty)) (.node 3519444 [8,0,2,2,17] 3 (.node 3519439 [8,0,2,2,12] 3 (.node 3438081 [7,7,4,14,12] 2 .empty .empty) (.node 3519440 [8,0,2,2,13] 3 .empty .empty)) (.node 3519465 [8,0,2,4,0] 1 (.node 3519445 [8,0,2,2,18] 3 .empty .empty) .empty)))) (.node 3521158 [8,0,6,17,2] 3 (.node 3519556 [8,0,2,8,15] 3 (.node 3519525 [8,0,2,7,3] 3 (.node 3519479 [8,0,2,4,14] 3 (.node 3519474 [8,0,2,4,9] 3 .empty .empty) (.node 3519524 [8,0,2,7,2] 3 .empty .empty)) (.node 3519530 [8,0,2,7,8] 3 (.node 3519529 [8,0,2,7,7] 3 .empty .empty) (.node 3519551 [8,0,2,8,10] 3 .empty .empty))) (.node 3521078 [8,0,6,12,17] 3 (.node 3521074 [8,0,6,12,13] 3 (.node 3521073 [8,0,6,12,12] 3 .empty .empty) (.node 3521077 [8,0,6,12,16] 3 .empty .empty)) (.node 3521103 [8,0,6,14,4] 3 (.node 3521099 [8,0,6,14,0] 3 .empty .empty) .empty))) (.node 3552110 [8,4,16,12,3] 3 (.node 3521185 [8,0,6,18,10] 3 (.node 3521162 [8,0,6,17,6] 3 (.node 3521159 [8,0,6,17,3] 3 .empty .empty) (.node 3521163 [8,0,6,17,7] 3 .empty .empty)) (.node 3552109 [8,4,16,12,2] 3 (.node 3521189 [8,0,6,18,14] 3 .empty .empty) .empty)) (.node 3552140 [8,4,16,13,14] 3 (.node 3552114 [8,4,16,12,7] 3 (.node 3552113 [8,4,16,12,6] 3 .empty .empty) (.node 3552136 [8,4,16,13,10] 3 .empty .empty)) (.node 3552196 [8,4,16,16,13] 3 (.node 3552195 [8,4,16,16,12] 3 .empty .empty) .empty))))) (.node 4562959 [16,0,4,14,14] 4 (.node 4399949 [14,14,9,4,5] 3 (.node 3913411 [11,0,10,9,0] 9 (.node 3822095 [10,6,4,9,17] 3 (.node 3552221 [8,4,16,18,0] 3 (.node 3552200 [8,4,16,16,17] 3 .empty .empty) (.node 3552225 [8,4,16,18,4] 3 .empty .empty)) (.node 3883826 [10,15,4,9,17] 5 (.node 3822096 [10,6,4,9,18] 0 .empty .empty) (.node 3883827 [10,15,4,9,18] 5 .empty .empty))) (.node 4317830 [14,2,9,14,4] 3 (.node 4317749 [14,2,9,9,18] 3 (.node 3913421 [11,0,10,9,10] 9 .empty .empty) (.node 4317829 [14,2,9,14,3] 3 .empty .empty)) (.node 4317839 [14,2,9,14,13] 3 (.node 4317838 [14,2,9,14,12] 3 .empty .empty) .empty))) (.node 4562788 [16,0,4,5,14] 4 (.node 4400044 [14,14,9,9,5] 6 (.node 4399958 [14,14,9,4,14] 3 (.node 4399953 [14,14,9,4,9] 6 .empty .empty) (.node 4400039 [14,14,9,9,0] 6 .empty .empty)) (.node 4562781 [16,0,4,5,7] 4 (.node 4562779 [16,0,4,5,5] 4 .empty .empty) .empty)) (.node 4562859 [16,0,4,9,9] 4 (.node 4562832 [16,0,4,8,1] 2 (.node 4562790 [16,0,4,5,16] 4 .empty .empty) (.node 4562841 [16,0,4,8,10] 4 .empty .empty)) (.node 4562952 [16,0,4,14,7] 4 (.node 4562950 [16,0,4,14,5] 4 .empty .empty) .empty)))) (.node 4566252 [16,0,13,17,1] 4 (.node 4566039 [16,0,13,5,16] 4 (.node 4566028 [16,0,13,5,5] 4 (.node 4563003 [16,0,4,17,1] 4 (.node 4562961 [16,0,4,14,16] 4 .empty .empty) (.node 4563012 [16,0,4,17,10] 4 .empty .empty)) (.node 4566037 [16,0,13,5,14] 4 (.node 4566030 [16,0,13,5,7] 4 .empty .empty) .empty)) (.node 4566201 [16,0,13,14,7] 4 (.node 4566090 [16,0,13,8,10] 4 (.node 4566081 [16,0,13,8,1] 4 .empty .empty) (.node 4566199 [16,0,13,14,5] 4 .empty .empty)) (.node 4566210 [16,0,13,14,16] 4 (.node 4566208 [16,0,13,14,14] 4 .empty .empty) .empty))) (.node 4627821 [16,9,13,8,10] 4 (.node 4627768 [16,9,13,5,14] 4 (.node 4627759 [16,9,13,5,5] 4 (.node 4566261 [16,0,13,17,10] 4 .empty .empty) (.node 4627761 [16,9,13,5,7] 4 .empty .empty)) (.node 4627812 [16,9,13,8,1] 4 (.node 4627770 [16,9,13,5,16] 4 .empty .empty) .empty)) (.node 4627941 [16,9,13,14,16] 4 (.node 4627932 [16,9,13,14,7] 4 (.node 4627930 [16,9,13,14,5] 4 .empty .empty) (.node 4627939 [16,9,13,14,14] 4 .empty .empty)) (.node 4627992 [16,9,13,17,10] 4 (.node 4627983 [16,9,13,17,1] 4 .empty .empty) .empty)))))))

private theorem checked_fast : CheckedRows ranks fastPrefixPredecessors := by
  unfold CheckedRows
  decide +kernel

private theorem checked_original : CheckedRows ranks prefixPredecessors :=
  checkedRows_of_complete_enumeration checked_fast
    (fun _ _ h => fastPrefixPredecessors_mem_iff.mpr h)

private theorem breaks_reflection :
    ranks.All (fun p _ => BreaksFiveReflection p) := by
  unfold BreaksFiveReflection
  decide +kernel

private theorem actual_five_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=p)
    (hbad : BreaksFiveReflection p) : 6≤L := by
  by_cases hlarge : 6≤L
  · exact hlarge
  · have hLeq : L=5 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 1=p.getD 1 0 at h1
    change columnSum d L 3=p.getD 3 0 at h3
    change columnSum d L 4=p.getD 4 0 at h4
    have hi0 : L-1-0=4 := by omega
    have hi1 : L-1-1=3 := by omega
    rw [hi0,h0,h4] at hs0
    rw [hi1,h1,h3] at hs1
    rcases hbad with hb0 | hb1
    · exact False.elim (hb0 hs0)
    · exact False.elim (hb1 hs1)

private theorem actual_five_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
      wordPrefix (columnSum e K) 5 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 5≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 5 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hmem⟩

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 5≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 5=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad : BreaksFiveReflection p := lookup_all breaks_reflection hr
    have hL6 := actual_five_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := actual_five_predecessor t L d p hL6 hd hp
    obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked_original hr hmem
    exact ih s hlt (wordPrefix (columnSum e K) 5) hs (t-1) K e hK he rfl

theorem actual_eleven_zero_ten_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[11,0,10,9,0]) : False :=
  ranked_actual_impossible 9 [11,0,10,9,0] (by decide +kernel) t L d hL hd hp

theorem actual_eleven_zero_ten_nine_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[11,0,10,9,10]) : False :=
  ranked_actual_impossible 9 [11,0,10,9,10] (by decide +kernel) t L d hL hd hp

end Actual196ElevenZeroTenNineObstruction

#print axioms Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_zero_impossible
#print axioms Actual196ElevenZeroTenNineObstruction.actual_eleven_zero_ten_nine_ten_impossible
