import P196.Direct196Nongrowth.IncomingOneSevenSixteen
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Canonical numeric transfer of the incoming
(1,7,16) bound. The predecessor digits and their width are constructed
internally; no occurrence, selected seed, or global exclusion is asserted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal
namespace P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen

theorem positive_step_one_seven_sixteen_fourth_bound
    (n : Nat) (hn : 0<n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (step n) d L)
    (hPrefix : DecimalPrefixObstruction.Prefix (columnSum d L) L 1 7 16) :
    columnSum d L 3≤9 := by
  obtain ⟨e,N,he⟩ := canonical_exists n hn
  let p : Nat → Nat := columnSum e N
  have hp : Admissible N p := NormalizationBridge.canonical_admissible n e N he
  obtain ⟨a,ha,hRep⟩ := representation_next n e p N he (fun _ _ => rfl)
  obtain ⟨hWidth,hColumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) a d (nextWidth p N) L ha hd
  have hOutputPrefix :
      DecimalPrefixObstruction.Prefix (nextColumns p N) (nextWidth p N) 1 7 16 :=
    (DecimalPrefixObstruction.represented_prefix_iff (step n) a d
      (nextColumns p N) (nextWidth p N) L 1 7 16 ha hd hRep).mpr hPrefix
  have hN : 4≤N := DecimalPrefixObstruction.input_width_ge_four
    p N 1 7 16 hp hOutputPrefix (by decide) (by decide)
  have hBound := IncomingOneSevenSixteen.incoming_one_seven_sixteen_fourth_bound
    p N hp hN ⟨hOutputPrefix.2.1,hOutputPrefix.2.2.1,hOutputPrefix.2.2.2⟩
  have hNextWidth : N≤nextWidth p N := by
    unfold nextWidth
    split <;> omega
  have hRoom : 3<nextWidth p N := by omega
  have hSame : nextColumns p N 3=columnSum d L 3 :=
    (hRep 3 hRoom).symm.trans (hColumns 3 hRoom)
  rw [← hSame]
  exact hBound

theorem actual196_one_seven_sixteen_fourth_bound
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hPrefix : DecimalPrefixObstruction.Prefix (columnSum d L) L 1 7 16) :
    columnSum d L 3≤9 := by
  cases t with
  | zero =>
      have hAdmissible := NormalizationBridge.canonical_admissible
        (orbit 196 0) d L hd
      have hFive : 5≤L := DecimalPrefixObstruction.prefix_width_ge_five
        (columnSum d L) L 1 7 16 hAdmissible hPrefix (by decide) (by decide)
      obtain ⟨e,W,he,hLower,hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds 0
      have hWidths := DecimalPrefixObstruction.canonical_columns_agree
        (orbit 196 0) d e L W hd he
      have hWidth : L=W := hWidths.1
      omega
  | succ k =>
      exact positive_step_one_seven_sixteen_fourth_bound
        (orbit 196 k) (orbit_positive 196 (by decide) k) d L hd hPrefix

end P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen
