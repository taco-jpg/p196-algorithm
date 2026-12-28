import P196.Actual196AZeroTenClockGapBound

/-! The tag-zero first return: three nines, sixteen, and an arbitrary
following coefficient. Exact new certificates reuse the original
three-column frontier. Pending strict Lean verification. -/

namespace Actual196AZeroTagZeroFirstReturn

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse Actual196AZeroTenClockGapBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (i wanted : Nat)
    (s : Frame) (next : List Frame) : Decidable (Certificate i wanted s next) :=
  Actual196AZeroTenClockGapBound.certificateDecidable i wanted s next

attribute [local irreducible] Certificate

def afterReturn : List Frame :=
  [⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,1,0,0,1,1,1,0⟩⟩⟩,
    ⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,1,0,0,1,1,1,0⟩⟩⟩]

private theorem return_row_0 :
    Certificate 4 16 ⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩⟩ afterReturn := by
  decide +kernel

private theorem return_row_1 :
    Certificate 4 16 ⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩⟩ afterReturn := by
  decide +kernel

private theorem dead_row_0 :
    ∀ wanted : Fin 19,
      Certificate 5 wanted.val ⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,1,0,0,1,1,1,0⟩⟩⟩ [] := by
  decide +kernel

private theorem dead_row_1 :
    ∀ wanted : Fin 19,
      Certificate 5 wanted.val ⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,1,0,0,1,1,1,0⟩⟩⟩ [] := by
  decide +kernel

private theorem return_certificate (s : Frame)
    (hs : s ∈ level 3) : Certificate 4 16 s afterReturn := by
  simp only [level,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact return_row_0
  · exact return_row_1

private theorem dead_certificate (wanted : Fin 19) (s : Frame)
    (hs : s ∈ afterReturn) : Certificate 5 wanted.val s [] := by
  simp only [afterReturn,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact dead_row_0 wanted
  · exact dead_row_1 wanted

theorem no_first_return_with_following_column
    (wanted : Fin 19) (f : Nat → Frame)
    (h0 : f 0 = initial)
    (hnines : ∀ i,i<3 → Next (i+1) 9 (f i) (f (i+1)))
    (hreturn : Next 4 16 (f 3) (f 4))
    (hafter : Next 5 wanted.val (f 4) (f 5)) : False := by
  have hmem : ∀ i,i≤3 → f i ∈ level i := by
    intro i
    induction i with
    | zero =>
        intro _hi
        change f 0 ∈ [initial]
        exact List.mem_singleton.mpr h0
    | succ i ih =>
        intro hi
        exact ten_next_mem i (by omega) (f i) (f (i+1))
          (ih (by omega)) (hnines i (by omega))
  have hret : f 4 ∈ afterReturn :=
    ten_certificate_mem 4 16 (f 3) (f 4) afterReturn
      (return_certificate (f 3) (hmem 3 (by decide))) hreturn
  have hbad : f 5 ∈ ([] : List Frame) :=
    ten_certificate_mem 5 wanted.val (f 4) (f 5) []
      (dead_certificate wanted (f 4) hret) hafter
  exact List.not_mem_nil hbad

theorem ten_rows_no_first_return (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r)
    (hL : 9≤L)
    (hnines : ∀ i,1≤i → i<4 → p i=9)
    (hreturn : p 4=16) : False := by
  let f := fun a => physicalFrame L (a+1) v1 v2 v3 v4 u w z y x r
  have hb : p 5≤18 := by
    have he := h.nine.base.v1p 5 (by omega)
    have hc := h.nine.base.c1
    have hbd := columnSum_bounded (output v1) L
      (fun i _hi => output_bounded v1 i) 5 (by omega)
    have he' : columnSum (output v1) L 5=p 5 := by
      simpa only [nextColumns,hc,if_true] using he
    exact he' ▸ hbd
  let wanted : Fin 19 := ⟨p 5,by omega⟩
  apply no_first_return_with_following_column wanted f
  · exact ten_physical_initial L p v1 v2 v3 v4 u w z y x r h
  · intro a ha
    exact ten_physical_next 9 L (a+1) p v1 v2 v3 v4 u w z y x r h
      (by omega) (by omega) (hnines (a+1) (by omega) (by omega))
  · exact ten_physical_next 16 L 4 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) hreturn
  · exact ten_physical_next wanted.val L 5 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) rfl

/-- The same genuine ten-row history rules out tag0 gap1. -/
theorem joined_tag_zero_no_first_gap (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10≤t) (hL : 9≤L)
    (hhead : columnSum d L 0=16)
    (hnines : ∀ i,1≤i → i<4 → columnSum d L i=9)
    (hreturn : columnSum d L 4=16) : False := by
  obtain ⟨e10,_he10,hrows⟩ := joined_tag_zero_ten_rows t L
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
  exact ten_rows_no_first_return L (columnSum d L)
    (columnSum e1 L) (columnSum e2 L) (columnSum e3 L)
    (columnSum e4 L) (columnSum e5 (L-1))
    (columnSum e6 (L-2)) (columnSum e7 (L-2))
    (columnSum e8 (L-2)) (columnSum e9 (L-2))
    (columnSum e10 (L-3)) hrows hL hnines hreturn

#print axioms no_first_return_with_following_column
#print axioms ten_rows_no_first_return
#print axioms joined_tag_zero_no_first_gap

end Actual196AZeroTagZeroFirstReturn
