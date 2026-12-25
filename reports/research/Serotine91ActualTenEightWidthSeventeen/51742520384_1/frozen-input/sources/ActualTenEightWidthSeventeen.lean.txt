import P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory
import P196.Direct196Nongrowth.TenEightOldestSeventh

namespace P196.Direct196Nongrowth.ActualTenEightWidthSeventeen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Preserve the original actual-history hypotheses and all nine selected rows. -/
theorem actual196_ten_eight_seventh_three_width
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) : 17 ≤ L := by
  obtain ⟨hL14,ht21,_hUpper,_hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,
      z,options,_hcase,hHistory,hOlder⟩ :=
    FocusedTenEightSeventhThreeHistory.actual196_history
      t d L hd hL hcurrent hthree
  obtain ⟨_q,_r,_u,_v,a,b,c,A,B,C,_hfourCase,ha,hb,hc,hFour,
      h,H,_oldAllowed,hh,_hpath,_hH,_hsource,_hcarry,_hAH,hLH,_hclock,
      _hretained,_sevenths,_hterminal,_hvalue,hselected⟩ := hOlder
  obtain ⟨_hE,_hF,_hJ,_hK,_he0,_hf0,_hfp,_hjp,_hkp,hEF,hJF,hKF,hLF,
      _hce,_hcf,_hcj,_hck,_hback⟩ := hHistory
  obtain ⟨_hA,_hB,_hC,_hE2,_hap,_hbp,_hcp,_hep,
      hAF,hBF,hCF,_hEF2,_hca,_hcb,_hcc,_hce2⟩ := hFour
  let path : List (List Nat) := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
  let ds : Nat → Nat → Nat := fun i =>
    match i with
    | 0 => h
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => e
    | 5 => f
    | 6 => j
    | 7 => k
    | _ => d
  let Ws : Nat → Nat := fun i =>
    match i with
    | 0 => H
    | 1 => A
    | 2 => B
    | 3 => C
    | 4 => E
    | 5 => F
    | 6 => J
    | 7 => K
    | _ => L
  have hcanon : ∀ i : Nat, i < path.length →
      Canonical (orbit 196 ((t-8)+i)) (ds i) (Ws i) := by
    intro i hi
    have hiBound : i ≤ 8 := by
      change i < 9 at hi
      omega
    have htime : (t-8)+i = t-(8-i) := by omega
    rw [htime]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [ds,Ws] using hh
    · simpa only [ds,Ws] using ha
    · simpa only [ds,Ws] using hb
    · simpa only [ds,Ws] using hc
    · simpa only [ds,Ws] using he
    · simpa only [ds,Ws] using hf
    · simpa only [ds,Ws] using hj
    · simpa only [ds,Ws] using hk
    · simpa only [ds,Ws] using hd
  have hwidths : ∀ i : Nat, i < path.length → 7 ≤ Ws i := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      change i < 9 at hi
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Ws] <;> omega
  have hprefixes : ∀ i : Nat, i < path.length →
      wordPrefix (columnSum (ds i) (Ws i)) 6 = path[i]! := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      change i < 9 at hi
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hmap : TenEightOldestSeventh.historyCases.map Prod.fst =
      FocusedTenEightSeventhThreeHistory.selectedHistories := by
    rfl
  have hm : path ∈ TenEightOldestSeventh.historyCases.map Prod.fst := by
    rw [hmap]
    simpa only [path,hcurrent] using hselected
  obtain ⟨⟨qs,allowed⟩,hcase,heq⟩ := List.mem_map.mp hm
  have hcase' : (path,allowed) ∈ TenEightOldestSeventh.historyCases := by
    change qs = path at heq
    rw [← heq]
    exact hcase
  have hlast : columnSum (ds (path.length-1)) (Ws (path.length-1)) 6 = 3 := by
    exact hthree
  have hW0 : 10 ≤ Ws 0 := by
    change 10 ≤ H
    omega
  have hresult := TenEightOldestSeventh.numeric_oldest_width
    196 (t-8) path allowed hcase' ds Ws hcanon hwidths hprefixes hlast hW0
  have hH13 : 13 ≤ H := hresult.1
  omega

#print axioms actual196_ten_eight_seventh_three_width
end P196.Direct196Nongrowth.ActualTenEightWidthSeventeen
