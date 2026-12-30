import P196.BulkCarryArithmetic.ForcedOverflow.Row4_0
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_1
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_2
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_3
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_4
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_5
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_6
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_7
import P196.BulkCarryArithmetic.ForcedOverflow.Row4_8

/-! Complete assembly of all 6561 period-four residues. The row decomposition
is the proved bijection join4/split4, not a selection of sample states. -/
namespace PaperForcedOverflow

open PaperAffineDynamics

theorem check4_all : ∀ x : State4, Check4 x := by
  intro x
  have rows : ∀ d : Fin 9, ∀ y : State3, Check4 (join4 d y) := by
    intro d y
    have hd := d.isLt
    have hc : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨
        d.val = 5 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 8 := by omega
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · have he : d = ⟨0, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_0_certificate y
    · have he : d = ⟨1, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_1_certificate y
    · have he : d = ⟨2, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_2_certificate y
    · have he : d = ⟨3, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_3_certificate y
    · have he : d = ⟨4, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_4_certificate y
    · have he : d = ⟨5, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_5_certificate y
    · have he : d = ⟨6, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_6_certificate y
    · have he : d = ⟨7, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_7_certificate y
    · have he : d = ⟨8, by decide⟩ := Fin.ext hc
      rw [he]
      exact row4_8_certificate y
  rw [← join_split4 x]
  exact rows _ _

theorem image4_certificate (x : State4) : AlternatingZero (next4 x) := (check4_all x).1

theorem order4_certificate (x : State4) (hx : AlternatingZero x) : iter next4 x 24 = x :=
  (check4_all x).2.1 hx

theorem class4_certificate (x : State4) :
    Class4 x ↔ AlternatingZero x ∧ ∀ t : Fin 24, Safe4 (iter next4 x t.val) :=
  (check4_all x).2.2.1

theorem period4_certificate (x : State4) (hx : Class4 x) : MinimalCheck next4 x (period4 x) :=
  ((check4_all x).2.2.2 hx).1

theorem spatial4_certificate (x : State4) (hx : Class4 x) : Spatial4 x ↔ ¬ Constant4 x :=
  ((check4_all x).2.2.2 hx).2

theorem census4_certificate : census4Predicates.map count4 =
    [152, 54, 48, 48, 2, 2, 6, 144, 8, 144, 1, 1, 6, 6] := by
  have h0 := row4_0_census
  change census4Row 0 = _ at h0
  have h1 := row4_1_census
  change census4Row 1 = _ at h1
  have h2 := row4_2_census
  change census4Row 2 = _ at h2
  have h3 := row4_3_census
  change census4Row 3 = _ at h3
  have h4 := row4_4_census
  change census4Row 4 = _ at h4
  have h5 := row4_5_census
  change census4Row 5 = _ at h5
  have h6 := row4_6_census
  change census4Row 6 = _ at h6
  have h7 := row4_7_census
  change census4Row 7 = _ at h7
  have h8 := row4_8_census
  change census4Row 8 = _ at h8
  simp only [census4Row, census4Predicates, List.map_cons, List.map_nil, List.cons.injEq] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hr : List.finRange 9 = [0,1,2,3,4,5,6,7,8] := by decide +kernel
  simp only [census4Predicates, List.map_cons, List.map_nil, count4, hr,
    List.sum_cons, List.sum_nil, List.cons.injEq]
  rcases h0 with ⟨h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, _⟩
  rcases h1 with ⟨h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, _⟩
  rcases h2 with ⟨h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, _⟩
  rcases h3 with ⟨h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, _⟩
  rcases h4 with ⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h4_9, h4_10, h4_11, h4_12, h4_13, _⟩
  rcases h5 with ⟨h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11, h5_12, h5_13, _⟩
  rcases h6 with ⟨h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, h6_13, _⟩
  rcases h7 with ⟨h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, _⟩
  rcases h8 with ⟨h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9, h8_10, h8_11, h8_12, h8_13, _⟩
  simp only [h0_0, h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h4_9, h4_10, h4_11, h4_12, h4_13, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, h5_7, h5_8, h5_9, h5_10, h5_11, h5_12, h5_13, h6_0, h6_1, h6_2, h6_3, h6_4, h6_5, h6_6, h6_7, h6_8, h6_9, h6_10, h6_11, h6_12, h6_13, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9, h8_10, h8_11, h8_12, h8_13]
  decide +kernel

end PaperForcedOverflow
