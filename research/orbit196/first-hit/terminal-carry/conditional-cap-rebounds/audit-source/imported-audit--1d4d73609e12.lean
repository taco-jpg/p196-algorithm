import P196.CapActualFirstHitSelectedNineGlobalLink

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196OneGrowthFirstHitNine
open Actual196SixThirteenFirstFamilyZeroSixth
open CapActualFirstHitSelectedNineGlobalLink

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor
example (tau W F t L k : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hd : Canonical (orbit 196 t) d L)
    (time0 : t+k=tau) (hk : 0<k) :
    OriginalFutureAtSameAncestor tau W F t L k g final d :=
  CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor
    tau W F t L k g final d segment0 hd time0 hk
#print CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor
#print axioms CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor

#check CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero
example (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d)
    (time0 : t+35=tau) :
    OriginalFirstHitSelectedNineZeroHistory tau W F t L T g final d :=
  CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero
    tau W F t L T g final d segment0 old time0
#print CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero
#print axioms CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero

#check CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link
example (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K, FirstHitSelectedNineGlobalLink tau W F K g final p :=
  CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link
    tau W F g final segment0
#print CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link
#print axioms CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link

#check @CapActualFirstHitSelectedNineGlobalLink.original_first_hit_future_at_same_ancestor
#check @CapActualFirstHitSelectedNineGlobalLink.refine_original_first_hit_selected_nine_zero
#check @CapActualFirstHitSelectedNineGlobalLink.first_hit_k1_selected_nine_global_link
