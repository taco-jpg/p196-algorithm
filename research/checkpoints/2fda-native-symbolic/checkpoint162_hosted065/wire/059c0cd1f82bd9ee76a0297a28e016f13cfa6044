import P196.Actual196FiveFamilyFinalFZeroQContinuationBalances
import P196.Actual196FiveFamilyFinalFZeroQContinuationModes
import P196.Actual196FiveFamilyFinalFBalances

/-!
The SAME actual Q has one nongrowing predecessor and then a genuine growing
predecessor. Every complete map and both five-column relations are retained.
The fifth equation removes c=d=1 with E=7 or9. Reflection strengthens the
actual widths inside this same history, without any additional age premise.
-/
namespace Actual196FiveFamilyFinalFZeroQContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FiveFamilyFinalF

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FinalFZeroQGrowingHistory
    (t L c d E : Nat) (digits : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) digits L ∧
    wordPrefix (columnSum digits L) 5 = [11,5,12,1+9*c,E-1+9*d] ∧
    c < 2 ∧ d < 2 ∧ (E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9) ∧
    ∃ T R K X u v w Y y n nT,
      9 ≤ L ∧ K+1 = L ∧ 8 ≤ K ∧ 6 ≤ t ∧
      Canonical (orbit 196 (t-1)) T L ∧
      nextWidth (columnSum T L) L = L ∧
      (∀ i, i < L → nextColumns (columnSum T L) L i = columnSum digits L i) ∧
      DecimalDigits.carry (columnSum T L) L = 0 ∧
      NoOverflow [11,5,12,1+9*c,E-1+9*d] (wordPrefix (columnSum T L) 5) 0 0 ∧
      wordPrefix (columnSum T L) 5 = [5,12,15,10+4*c,X] ∧
      X < 19 ∧ nT < 2 ∧ SevenColumn.carry X nT = c ∧
      E-1+9*d = lowDigit X 1 + lowDigit X nT ∧
      10*c+1 ≤ X ∧ X ≤ 10*c+8 ∧ E-1+9*d = 2*(X-10*c)+1+nT ∧
      Canonical (orbit 196 (t-2)) R K ∧
      nextWidth (columnSum R K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum R K) K i = columnSum T L i) ∧
      DecimalDigits.carry (columnSum R K) K = 1 ∧
      wordPrefix (columnSum R K) 5 = [14,7+9*u,8+9*v,2+4*c+9*w,Y] ∧
      OverflowTail [12,15,10+4*c,X] (segment (columnSum R K) 1 4) 14 1 1 ∧
      u < 2 ∧ v < 2 ∧ w < 2 ∧ y < 2 ∧ n < 2 ∧ Y < 19 ∧
      SevenColumn.carry (2+4*c+9*w) y = w ∧
      SevenColumn.carry Y n = y ∧
      X = lowDigit Y w + lowDigit (2+4*c+9*w) y ∧ X ≤ 12+4*c ∧
      (c = 1 → d = 0 ∨ E = 4 ∨ E = 5)

theorem actual_final_f_zero_q_growing_history
    (t L c d E : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hc : c < 2) (hd : d < 2) (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (hcanon : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [11,5,12,1+9*c,E-1+9*d]) :
    FinalFZeroQGrowingHistory t L c d E digits := by
  obtain ⟨T,KT,hT,hKT,hwT,hmapT,hoT,hnoT⟩ :=
    actual_nongrowing_five_relation t L 11 5 12 (1+9*c) (E-1+9*d)
      digits hL hcanon hp (by
        intro q K ha hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 11 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  subst KT
  obtain ⟨X,nT,hX,hnT,hpT,hterminalT,hvalueT,hXlo,hXhi,hvalue⟩ :=
    final_f_zero_q_nongrowing_source c d E hc hd hE _ hnoT
  have hpT3 := first_three_of_five (columnSum T L) 5 12 15 (10+4*c) X hpT
  obtain ⟨R,K,hR,hKL,hwR,hmapR,hoR⟩ :=
    actual_five_twelve_fifteen_growing_predecessor
      (t-1) L T (by omega) hT hpT3
  let qR := columnSum R K
  have haR : Admissible K qR := canonical_admissible _ _ _ hR
  have hK : 5 ≤ K := by omega
  have hipR := (image_five qR K L T (by omega) hmapR).trans hpT
  obtain ⟨hzeroR,htailR⟩ := growing_five_frame
    5 12 15 (10+4*c) X qR K haR hK hoR hipR
  change qR 0 = 14 at hzeroR
  change OverflowTail [12,15,10+4*c,X] (segment qR 1 4) 14 1 1 at htailR
  obtain ⟨u,v,w,Y,y,n,hu,hv,hw,hy,hn,hY,hsegmentR,
    hreverseR,hterminalR,hvalueR,hupper⟩ :=
    final_f_zero_q_middle_growing_source c X hc _ htailR
  have hpR := prefix_five_of_tail qR 14 (7+9*u) (8+9*v)
    (2+4*c+9*w) Y hzeroR hsegmentR
  have hbits := final_f_zero_q_high_fifth_restriction
    c d E X nT hc hd hnT hE hXlo hupper hvalue
  have hR' : Canonical (orbit 196 (t-2)) R K := by
    simpa only [Nat.sub_sub] using hR
  have hL9 : 9 ≤ L := by
    by_cases hlarge : 9 ≤ L
    · exact hlarge
    · have hcases : L = 6 ∨ L = 7 ∨ L = 8 := by omega
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hpR
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hpR
      have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hpR
      change qR 1 = 7+9*u at h1
      change qR 2 = 8+9*v at h2
      change qR 3 = 2+4*c+9*w at h3
      rcases hcases with hL6 | hL7 | hL8
      · have hs := haR.2.2.2.1 1 (by omega)
        have hidx : K-1-1 = 3 := by omega
        rw [hidx] at hs
        omega
      · have hs := haR.2.2.2.1 2 (by omega)
        have hidx : K-1-2 = 3 := by omega
        rw [hidx] at hs
        omega
      · let q := columnSum digits L
        have hadm : Admissible L q := canonical_admissible _ _ _ hcanon
        have hp3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
        have hp4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
        change q 3 = 1+9*c at hp3
        change q 4 = E-1+9*d at hp4
        have hs := hadm.2.2.2.1 3 (by omega)
        have hidx : L-1-3 = 4 := by omega
        rw [hidx] at hs
        rcases hE with rfl | rfl | rfl | rfl <;> omega
  have hK8 : 8 ≤ K := by omega
  have htR := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
    (t-2) K R (by omega) hR'
  have ht6 : 6 ≤ t := by omega
  exact ⟨hcanon,hp,hc,hd,hE,T,R,K,X,u,v,w,Y,y,n,nT,
    hL9,hKL,hK8,ht6,hT,hwT,hmapT,hoT,hnoT,hpT,hX,hnT,hterminalT,hvalueT,
    hXlo,hXhi,hvalue,hR',hwR,hmapR,hoR,hpR,htailR,hu,hv,hw,hy,hn,hY,
    hreverseR,hterminalR,hvalueR,hupper,hbits⟩

theorem actual_final_f_zero_q_high_fifth_impossible
    (t L E : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hE : E = 7 ∨ E = 9)
    (hcanon : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [11,5,12,10,E-1+9]) : False := by
  have hp' : wordPrefix (columnSum digits L) 5 = [11,5,12,1+9*1,E-1+9*1] := by
    simpa only using hp
  have h := actual_final_f_zero_q_growing_history
    t L 1 1 E digits hL (by decide) (by decide) (by omega) hcanon hp'
  rcases h with ⟨_hcanon,_hp,_hc,_hd,_hE,_T,_R,_K,_X,_u,_v,_w,_Y,_y,_n,_nT,
    _hL9,_hKL,_hK8,_ht6,_hT,_hwT,_hmapT,_hoT,_hnoT,_hpT,_hX,_hnT,
    _hterminalT,_hvalueT,_hXlo,_hXhi,_hvalue,_hR,_hwR,_hmapR,_hoR,_hpR,_htailR,
    _hu,_hv,_hw,_hy,_hn,_hY,_hreverseR,_hterminalR,_hvalueR,_hupper,hbits⟩
  have hcases := hbits rfl
  omega

end Actual196FiveFamilyFinalFZeroQContinuation

#print axioms Actual196FiveFamilyFinalFZeroQContinuation.actual_final_f_zero_q_growing_history
#print axioms Actual196FiveFamilyFinalFZeroQContinuation.actual_final_f_zero_q_high_fifth_impossible
