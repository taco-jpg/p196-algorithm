import P196.Actual196TwoFourteenPZeroAOneNextBit

/-!
Fourth-column correlations for the SAME new p=0 source in the original
outer p=0,a=1 history. All rows and ports are supplied by the retained
nongrowing relation and SixteenAOneNextPorts. No new predecessor is chosen.
The surviving b=0 branch is an exact [16,13,0,9] row, not an exclusion.
This candidate has not been compiled; the native environment is offline.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A name for the existing fourth coefficient in AOneGrowingPorts. -/
def AOneSourceFourth (z r b c k : Nat) : Nat :=
  10*b+(2+3*z+2*r+9*c)/2-(z+4*b)+9*k

theorem aone_pzero_nongrowing_fourth
    (z b u x : Nat) (hb : b < 2)
    (h : NoOverflow [15,2,z+4*b+9,u] [7,11,4+2*b,x] 0 0) :
    ∃ beta, beta < 2 ∧ x < 19 ∧
      SevenColumn.carry x beta = z ∧
      u = lowDigit x 0 + lowDigit x beta := by
  obtain ⟨A,B,C,D,v0,v1,v2,beta,hs,_hA,_hB,_hC,hD,_hv0,_hv1,hv2,hbeta,
    _hy0,_he0,_hy1,_he1,hy2,he2,hy3,he3⟩ :=
    nongrowing_four_view 15 2 (z+4*b+9) u [7,11,4+2*b,x] h
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change 7 = A at h0
  change 11 = B at h1
  change 4+2*b = C at h2
  change x = D at h3
  simp only [←h0,←h1,←h2,←h3] at hy2 he2 hy3 he3 hD
  change z+4*b+9 = lowDigit (4+2*b) 1 + lowDigit (4+2*b) v2 at he2
  have hleft : 4+2*b+1 < 10 := by omega
  have hright : 4+2*b+v2 < 10 := by omega
  have hvz : v2 = z := by
    simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hleft,
      Nat.mod_eq_of_lt hright] at he2
    omega
  change SevenColumn.carry x beta = v2 at hy3
  rw [hvz] at hy3
  have hlow : SevenColumn.carry (4+2*b) 1 = 0 := by
    exact Nat.div_eq_of_lt hleft
  change u = lowDigit x (SevenColumn.carry (4+2*b) 1) + lowDigit x beta at he3
  rw [hlow] at he3
  exact ⟨beta,hbeta,hD,hy3,he3⟩

theorem aone_pzero_original_bit_correlations
    (K z r b c k a l m n x w : Nat) (q : Nat → Nat)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (hc : c < 2) (hk : k < 2)
    (hbc : b = 1 → c = 0) (hpositive : 0 < z+4*b)
    (hno : NoOverflow [15,2,z+4*b+9,AOneSourceFourth z r b c k]
      [7,11,AOneNGThird 0 z b 1,x] 0 0)
    (hports : SixteenAOneNextPorts q K 0 z b 1 a l m n x w) :
    z+b = 1 ∧
      (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
        w = 9 ∧ x = 10) := by
  have hCform : AOneNGThird 0 z b 1 = 4+2*b := by
    simp only [AOneNGThird]
    omega
  have hsub : AOneNGThird 0 z b 1-(4+4*0) = 2*b := by
    rw [hCform]
    omega
  rw [hCform] at hno
  obtain ⟨beta,hbeta,hx19,hyx,hux⟩ :=
    aone_pzero_nongrowing_fourth z b (AOneSourceFourth z r b c k) x hb hno
  obtain ⟨_ha,hl,hm,hn,hw19,_ho,_hc1,_hc2,_hc3,_hr1,_hr2,_hr3,_hr4,
    _hprefix,hy2,hy3,hx,_horder⟩ := hports
  rw [hsub] at hy2 hx
  have hsum : z+b = 1 := by
    by_cases hb0 : b = 0
    · omega
    · have hb1 : b = 1 := by omega
      by_cases hz0 : z = 0
      · omega
      · have hz1 : z = 1 := by omega
        have hc0 := hbc hb1
        have hu : AOneSourceFourth z r b c k = 7+r+9*k := by
          simp only [AOneSourceFourth,hz1,hb1,hc0]
          omega
        have hy := hyx
        have hv := hux
        rw [hz1] at hy
        rw [hu] at hv
        have hxlower : 13 ≤ x := by
          change (x+beta)/10 = 1 at hy
          change 7+r+9*k = x%10+(x+beta)%10 at hv
          by_cases hxlt : x < 10
          · have hx9 : x = 9 := by omega
            have hb1 : beta = 1 := by omega
            rw [hx9,hb1] at hv
            omega
          · have hxmod : x%10 = x-10 := by omega
            have hxnext : (x+beta)%10 = x+beta-10 := by omega
            rw [hxmod,hxnext] at hv
            omega
        have hsmall : lowDigit (2*b+9*l) m ≤ 3 := by
          have hcases : l = 0 ∨ l = 1 := by omega
          rcases hcases with hl0 | hl1
          · simp only [SevenColumn.lowDigit,hb1,hl0]
            omega
          · simp only [SevenColumn.lowDigit,hb1,hl1]
            omega
        have hwmod : lowDigit w l < 10 := Nat.mod_lt (w+l) (by decide)
        omega
  refine ⟨hsum,?_⟩
  intro hb0
  have hz1 : z = 1 := by omega
  have hu : AOneSourceFourth z r b c k = 1+r+5*c+9*k := by
    simp only [AOneSourceFourth,hz1,hb0]
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with hc0 | hc1 <;> omega
  have hxlower : 10 ≤ x := by
    have hy := hyx
    have hv := hux
    rw [hz1] at hy
    rw [hu] at hv
    change (x+beta)/10 = 1 at hy
    change 1+r+5*c+9*k = x%10+(x+beta)%10 at hv
    by_cases hxlt : x < 10
    · have hx9 : x = 9 := by omega
      have hb1 : beta = 1 := by omega
      rw [hx9,hb1] at hv
      omega
    · omega
  have hl0 : l = 0 := by
    by_cases hlzero : l = 0
    · exact hlzero
    · have hl1 : l = 1 := by omega
      have hye := hy2
      rw [hb0,hl1] at hye
      have hm1 : m = 1 := by
        simp only [SevenColumn.carry] at hye
        omega
      have hxe := hx
      rw [hb0,hl1,hm1] at hxe
      have hwmod := Nat.mod_lt (w+1) (by decide : 0 < 10)
      simp only [SevenColumn.lowDigit] at hxe
      omega
  have hxform : x = w%10+m := by
    have hxe := hx
    rw [hb0,hl0] at hxe
    have hm10 : m < 10 := by omega
    simpa only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
      Nat.mod_eq_of_lt hm10] using hxe
  have hwmod := Nat.mod_lt w (by decide : 0 < 10)
  have hm1 : m = 1 := by omega
  have hx10 : x = 10 := by omega
  have hw9 : w = 9 := by omega
  have hn1 : n = 1 := by
    rw [hw9,hm1] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  have hzeros : r = 0 ∧ c = 0 ∧ k = 0 := by
    have hv := hux
    rw [hu,hx10] at hv
    change 1+r+5*c+9*k = 0+(10+beta)%10 at hv
    rw [Nat.zero_add] at hv
    have hmod : (10+beta)%10 = beta := by omega
    rw [hmod] at hv
    omega
  exact ⟨hzeros.1,hzeros.2.1,hzeros.2.2,hl0,hm1,hn1,hw9,hx10⟩

theorem actual_aone_pzero_correlated_case
    (t K z r b c k a l m n x w : Nat) (d : Nat → Nat)
    (hK : 5 ≤ K)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (hc : c < 2) (hk : k < 2)
    (hbc : b = 1 → c = 0) (hpositive : 0 < z+4*b)
    (hd : Canonical (orbit 196 t) d K)
    (hno : NoOverflow [15,2,z+4*b+9,AOneSourceFourth z r b c k]
      [7,11,AOneNGThird 0 z b 1,x] 0 0)
    (hports : SixteenAOneNextPorts (columnSum d K) K 0 z b 1 a l m n x w) :
    a = 1 ∧ z+b = 1 ∧
      (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
        w = 9 ∧ x = 10 ∧
        wordPrefix (columnSum d K) 4 = [16,13,0,9] ∧ 7 ≤ K) := by
  have ha1 := actual_pzero_next_first_bit_one t K 0 z b 1 a l m n x w d
    hK hz hb rfl (fun _ => rfl) hd hports
  obtain ⟨hsum,hcase⟩ := aone_pzero_original_bit_correlations K z r b c k a l m n x w
    (columnSum d K) hz hr hb hc hk hbc hpositive hno hports
  refine ⟨ha1,hsum,?_⟩
  intro hb0
  obtain ⟨hr0,hc0,hk0,hl0,hm1,hn1,hw9,hx10⟩ := hcase hb0
  have hz1 : z = 1 := by omega
  obtain ⟨_ha,_hl,_hm,_hn,_hw,_ho,_hc1,_hc2,_hc3,_hr1,_hr2,_hr3,_hr4,
    hprefix,_hy2,_hy3,_hx,_horder⟩ := hports
  have hp : wordPrefix (columnSum d K) 4 = [16,13,0,9] := by
    simpa [AOneNGThird,hz1,hb0,hl0,ha1,hw9] using hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d K 1 = 13 at h1
  change columnSum d K 2 = 0 at h2
  change columnSum d K 3 = 9 at h3
  have hq := canonical_admissible _ _ _ hd
  have hwide : 7 ≤ K := by
    by_cases hw : 7 ≤ K
    · exact hw
    · have hcases : K = 5 ∨ K = 6 := by omega
      rcases hcases with hK5 | hK6
      · have hs := hq.2.2.2.1 1 (by omega)
        rw [show K-1-1 = 3 by omega,h1,h3] at hs
        omega
      · have hs := hq.2.2.2.1 2 (by omega)
        rw [show K-1-2 = 3 by omega,h2,h3] at hs
        omega
  exact ⟨hr0,hc0,hk0,hl0,hm1,hn1,hw9,hx10,hp,hwide⟩

def PZeroAOneCorrelatedHistory
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W))

theorem pzero_aone_correlated_history
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneFurtherHistory t L J7 z r b c n7 e7) :
    PZeroAOneCorrelatedHistory t L J7 z r b c n7 e7 := by
  obtain ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hports,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive⟩ := history
  have hz : z < 2 := keep.2.2.2.1
  have hr : r < 2 := keep.2.2.2.2.1
  have hb : b < 2 := keep.2.2.2.2.2.1.2.1
  have hc : c < 2 := keep.2.2.2.2.2.1.2.2.1
  have hportskeep := hports
  obtain ⟨_hp,_hj,hk,_hn0,_ho,_hc1,_hc2,_hc3,_hc4,_hr1,_hr2,_hr3,_hr4,
    _hprefix,hbc,_horder⟩ := hports
  have hcorr : p = 0 → a = 1 ∧ z+b = 1 ∧
      (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
        w = 9 ∧ x = 10 ∧
        wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W) := by
    intro hp0
    have hj1 := hpj hp0
    obtain ⟨_hg,_hHQ,_hngw,_hngcols,_hngo,_hngp,hngs,hno⟩ := hng2
    rw [hngs] at hno
    have hno' : NoOverflow [15,2,z+4*b+9,AOneSourceFourth z r b c k]
        [7,11,AOneNGThird 0 z b 1,x] 0 0 := by
      simpa only [hp0,hj1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,AOneSourceFourth]
        using hno
    have hnext' : SixteenAOneNextPorts (columnSum h W) W 0 z b 1 a l m n x w := by
      simpa only [hp0,hj1] using hnext
    exact actual_aone_pzero_correlated_case (t-11) W z r b c k a l m n x w h
      hW hz hr hb hc hk hbc (hpositive hp0) hh hno' hnext'
  exact ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hportskeep,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive,hcorr⟩

#print axioms aone_pzero_nongrowing_fourth
#print axioms aone_pzero_original_bit_correlations
#print axioms actual_aone_pzero_correlated_case
#print axioms pzero_aone_correlated_history

end Actual196TwoFourteenPZeroAOne
