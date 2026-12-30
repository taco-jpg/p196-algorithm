import P196.CarryArithmetic.SpatialWeightsMod198.Rows

/-! Small normalization blocks compose exact integer certificates without
asking the kernel to retain one enormous reduction. Every intermediate
vector has the same evaluated integer charge as its source combination. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges

theorem certificate_block (M : Int) (x : Nat → Int) (before after : Terms)
    (cert : List (Nat × Int))
    (hcheck : normalizeMod 0 (before ++ combine cert equationTerms) = after)
    (hbefore : Cong M (evaluate before x) 0)
    (hrows : ∀ term ∈ cert, Cong M (evaluate (equationTerms term.1) x) 0) :
    Cong M (evaluate after x) 0 := by
  have he := evaluate_normalizeMod_zero (before ++ combine cert equationTerms) x
  rw [hcheck, evaluate_append] at he
  rw [he]
  simpa only [Int.zero_add] using hbefore.add (combine_cong_zero M cert equationTerms x hrows)

theorem checked_block_rows (M : Int) (x : Nat → Int) (cert : List (Nat × Int))
    (hcheck : cert.all (fun term => validTag term.1) = true)
    (hsource : ∀ tag, validTag tag = true → Cong M (evaluate (equationTerms tag) x) 0) :
    ∀ term ∈ cert, Cong M (evaluate (equationTerms term.1) x) 0 := by
  intro term ht
  exact hsource term.1 ((List.all_eq_true.mp hcheck) term ht)

end PaperSpatialWeightsMod198
