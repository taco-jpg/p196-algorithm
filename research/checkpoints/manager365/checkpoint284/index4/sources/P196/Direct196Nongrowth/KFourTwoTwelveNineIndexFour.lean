import P196.Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
import P196.Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore

/-!
SAME true index4 join; room derives from the retained actual clock.
Only originala3=4/P2=11 is excluded; a3=4/P2=2 remains.
The a3=5/6 guard retains exact fifth-coordinate/reflected correlations.
No new Original13 wrapper or caller premise. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineIndexFour

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourTwoTwelveNineIncomingCore
open Direct196Nongrowth.KFourOneSixFourIncomingCore
open Direct196Nongrowth.KFourTenFourteenNineIncomingCore
open Direct196Nongrowth.KFourFiveSevenFourIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineModeSplit
open Direct196Nongrowth.KFourTwoTwelveNineFourthRefinement
open Direct196Nongrowth.KFourFourteenTwoElevenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineJointFourth
open Direct196Nongrowth.KFourSevenFiveFifteenEighteenIncomingCore
open Direct196Nongrowth.KFourTwoTwelveNineEighteenIncoming
open Direct196Nongrowth.KFourSevenFiveFifteenIndexFourCore

set_option autoImplicit false
set_option Elab.async false

def ActualIndexFourSystem
    (T S R P W : Nat → Nat) (LT LS LR LP LW : Nat) : Prop :=
  IndexFourSystem (T 2)
      (T 3)
      (carry T 3)
      (backCarry T LT 2)
      (backCarry T LT 3)
      (T 4)
      (S 4)
      (R 4)
      (P 4)
      (W 4)
      (carry T 4)
      (carry T 5)
      (carry S 5)
      (carry R 5)
      (carry P 5)
      (carry W 5)
      (backCarry T LT 4)
      (backCarry P LP 4)
      (backCarry W LW 4)
      (backCarry T LT 5)
      (backCarry S LS 5)
      (backCarry R LR 5)
      (backCarry P LP 5)
      (backCarry W LW 5)

#print axioms ActualIndexFourSystem

def GenuineSevenFiveIndexFour
    (k LR LP LW : Nat) (r p w : Nat → Nat) : Prop :=
  ∃ (s : Nat → Nat) (LS : Nat),
    Canonical (orbit 196 (k - 1)) s LS ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits s r LS LR ∧ LS = LR ∧ 4 ≤ LS ∧
    carry (columnSum s LS) LS = 0 ∧
    ThreeTwelveSeventeenEightPorts (columnSum s LS) LS ∧
    ∃ (t : Nat → Nat) (LT : Nat),
      Canonical (orbit 196 ((k - 1) - 1)) t LT ∧
      step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
      SameIncomingDigits t s LT LS ∧ LT + 1 = LS ∧ 4 ≤ LT ∧
      carry (columnSum t LT) LT = 1 ∧
      TwelveEighteenForkPorts (columnSum t LT) LT ∧
      5 ≤ LT ∧ 5 ≤ LS ∧ 5 ≤ LR ∧ 5 ≤ LP ∧ 5 ≤ LW ∧
      ActualIndexFourSystem (columnSum t LT) (columnSum s LS)
        (columnSum r LR) (columnSum p LP) (columnSum w LW) LT LS LR LP LW

#print axioms GenuineSevenFiveIndexFour

def SameFiveSevenFourIndexFour (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
    step (orbit 196 (k - 1)) = orbit 196 k ∧
    SameIncomingDigits c a K H ∧
    ((K = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum c K) (columnSum a H) K) ∨
      (K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K)) ∧
    K + 1 = H ∧ 4 ≤ K ∧ carry (columnSum c K) K = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum c K) (columnSum a H) K ∧
    columnSum a H 3 ≤ 12) ∧
    ∃ (e : Nat → Nat) (N : Nat),
      Canonical (orbit 196 ((k - 1) - 1)) e N ∧
      step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
      SameIncomingDigits e c N K ∧ N = K ∧ 4 ≤ N ∧
      carry (columnSum e N) N = 0 ∧
      SevenFourteenIncomingPorts (columnSum e N) (columnSum c K) N ∧
      JointFourteenFourth (columnSum c K) (columnSum a H) (columnSum e N) K N ∧
      (columnSum a H 3 = 11 → columnSum c K 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming ((k - 1) - 1) N e) ∧
      (columnSum a H 3 = 11 → columnSum c K 2 = 11 →
        columnSum a H 4 = 9 ∧ carry (columnSum a H) 5 = 1 ∧
          backCarry (columnSum a H) H 4 = backCarry (columnSum a H) H 5 ∧
          GenuineSevenFiveIndexFour ((k - 1) - 1) N K H e c a)

#print axioms SameFiveSevenFourIndexFour

def GenuineTwoTwelveNineIndexFour (k H : Nat) (a : Nat → Nat) : Prop :=
  ∃ (c : Nat → Nat) (K : Nat),
    (Canonical (orbit 196 (k - 1)) c K ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits c a K H ∧ K = H ∧ 4 ≤ K ∧
      carry (columnSum c K) K = 0 ∧
      OneSixFourIncomingPorts (columnSum c K) (columnSum a H) K) ∧
    ∃ (v : Nat → Nat) (J : Nat),
      (Canonical (orbit 196 ((k - 1) - 1)) v J ∧
        step (orbit 196 ((k - 1) - 1)) = orbit 196 (k - 1) ∧
        SameIncomingDigits v c J K ∧ J + 1 = K ∧ 4 ≤ J ∧
        carry (columnSum v J) J = 1 ∧
        TenFourteenNineIncomingPorts (columnSum v J) (columnSum c K) J) ∧
      ∃ (w : Nat → Nat) (N : Nat),
        (Canonical (orbit 196 (((k - 1) - 1) - 1)) w N ∧
          step (orbit 196 (((k - 1) - 1) - 1)) = orbit 196 ((k - 1) - 1) ∧
          SameIncomingDigits w v N J ∧ N = J ∧ 4 ≤ N ∧
          carry (columnSum w N) N = 0 ∧
          FiveSevenFourIncomingPorts (columnSum w N) (columnSum v J) N) ∧
        100 ≤ ((((k - 1) - 1) - 1) - 1) ∧
        GenuineFiveSevenFourIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourGrowingIncoming (((k - 1) - 1) - 1) N w ∧
        columnSum w N 3 ≤ 12 ∧
        (columnSum v J 3 = 9 →
          columnSum w N 3 = 9 ∧ backCarry (columnSum w N) N 4 = 1 ∧
            carry (columnSum w N) 4 = 0) ∧
        SameFiveSevenFourJointIncoming (((k - 1) - 1) - 1) N w ∧
        SameFiveSevenFourEighteenIncoming (((k - 1) - 1) - 1) N w ∧
  ∃ (p : Nat → Nat) (LP : Nat),
    (Canonical (orbit 196 ((((k - 1) - 1) - 1) - 1)) p LP ∧
    step (orbit 196 ((((k - 1) - 1) - 1) - 1)) = orbit 196 (((k - 1) - 1) - 1) ∧
    SameIncomingDigits p w LP N ∧
    ((LP = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 0 ∧
        TwoThirteenElevenIncomingPorts (columnSum p LP) (columnSum w N) LP) ∨
      (LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
        FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP)) ∧
    LP + 1 = N ∧ 4 ≤ LP ∧ carry (columnSum p LP) LP = 1 ∧
    FourteenTwoElevenIncomingPorts (columnSum p LP) (columnSum w N) LP ∧
    columnSum w N 3 ≤ 12) ∧
    ∃ (r : Nat → Nat) (LR : Nat),
      Canonical (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) r LR ∧
      step (orbit 196 (((((k - 1) - 1) - 1) - 1) - 1)) = orbit 196 ((((k - 1) - 1) - 1) - 1) ∧
      SameIncomingDigits r p LR LP ∧ LR = LP ∧ 4 ≤ LR ∧
      carry (columnSum r LR) LR = 0 ∧
      SevenFourteenIncomingPorts (columnSum r LR) (columnSum p LP) LR ∧
      JointFourteenFourth (columnSum p LP) (columnSum w N) (columnSum r LR) LP LR ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        GenuineSevenFiveFifteenEighteenIncoming (((((k - 1) - 1) - 1) - 1) - 1) LR r) ∧
      (columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
        columnSum w N 4 = 9 ∧ carry (columnSum w N) 5 = 1 ∧
          backCarry (columnSum w N) N 4 = backCarry (columnSum w N) N 5 ∧
          GenuineSevenFiveIndexFour (((((k - 1) - 1) - 1) - 1) - 1) LR LP N r p w) ∧
      (columnSum a H 3 = 4 → columnSum p LP 2 = 2) ∧
      (columnSum a H 3 = 5 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 9 ∧
        columnSum c K 4 = 11 + backCarry (columnSum v J) J 4 ∧
        backCarry (columnSum v J) J 4 = backCarry (columnSum v J) J 5 ∧
        columnSum a H 4 =
          3 + 2 * backCarry (columnSum v J) J 4 + backCarry (columnSum c K) K 5 ∧
        3 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6) ∧
      (columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
        columnSum v J 4 = 0 ∧ columnSum c K 4 = 3 ∧
        backCarry (columnSum v J) J 4 = 0 ∧
        columnSum a H 4 = 7 + backCarry (columnSum c K) K 5 ∧
        (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8))

#print axioms GenuineTwoTwelveNineIndexFour

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (p q : Nat → Nat) (K i : Nat)
    (ha : Admissible K p) (hNG : carry p K = 0)
    (hm : ∀ j, j < K → nextColumns p K j = q j) (hi : i < K) :
    q i + 10 * (carry p (i + 1) + backCarry p K i) =
      2 * p i + carry p i + backCarry p K (i + 1) := by
  have h := next_column_no_overflow p K i hi ha.2.2.2.1 hNG
  have idx : K - (i + 1) = K - 1 - i := by omega
  simpa only [hm i hi, backCarry, idx] using h

private theorem growing (p q : Nat → Nat) (K i : Nat)
    (ha : Admissible K p) (hGrow : carry p K = 1)
    (hm : ∀ j, j < K + 1 → nextColumns p K j = q j)
    (hi0 : 0 < i) (hi : i < K) :
    q i + 10 * (carry p (i + 1) + backCarry p K (i - 1)) =
      p i + p (i - 1) + carry p i + backCarry p K i := by
  have h := next_column_overflow_interior p K i hi0 hi ha.2.2.2.1 hGrow
  have idx : K - (i - 1) = K - i + 1 := by omega
  simpa only [hm i (by omega), backCarry, idx] using h

private theorem actual_width_five
    (k L : Nat) (d : Nat → Nat) (hk : 6 ≤ k)
    (hd : Canonical (orbit 196 k) d L) : 5 ≤ L := by
  obtain ⟨z, Z, hz, hLower, _hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hLZ : L = Z :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) z Z hz)
  omega

private theorem actual_index_four_system
    (T S R P W : Nat → Nat) (LT LS LR LP LW : Nat)
    (aT : Admissible LT T) (aS : Admissible LS S) (aR : Admissible LR R)
    (aP : Admissible LP P) (aW : Admissible LW W)
    (roomT : 5 ≤ LT) (roomS : 5 ≤ LS) (roomR : 5 ≤ LR)
    (roomP : 5 ≤ LP) (roomW : 5 ≤ LW)
    (gT : carry T LT = 1) (nS : carry S LS = 0)
    (nR : carry R LR = 0) (gP : carry P LP = 1)
    (mapTS : ∀ i, i < LT + 1 → nextColumns T LT i = S i)
    (mapSR : ∀ i, i < LS → nextColumns S LS i = R i)
    (mapRP : ∀ i, i < LR → nextColumns R LR i = P i)
    (mapPW : ∀ i, i < LP + 1 → nextColumns P LP i = W i)
    (hT : TwelveEighteenForkPorts T LT)
    (hS : ThreeTwelveSeventeenEightPorts S LS)
    (r3 : R 3 = 18) (cR3 : carry R 3 = 1) (bR4 : backCarry R LR 4 = 1)
    (p3 : P 3 = 18) (cP4 : carry P 4 = 1) (bP3 : backCarry P LP 3 = 1)
    (w3 : W 3 = 11) (cW3 : carry W 3 = 0) :
    ActualIndexFourSystem T S R P W LT LS LR LP LW := by
  rcases hT with ⟨t0, t1, ct1, ct2, bt1, bt4, ct4, bt3, oldT, forks⟩
  rcases hS with
    ⟨s0, s1, s2, s3, cs1, cs2, cs3, cs4, bs1, bs2, bs3, bs4⟩
  have cR4 : carry R 4 = 1 := by
    change (R 3 + carry R 3) / 10 = 1
    rw [r3, cR3]
  have cW4 : carry W 4 = 1 := by
    change (W 3 + carry W 3) / 10 = 1
    rw [w3, cW3]
  have ct3b := carry_bounded T LT aT.2.2.1 3 (by omega)
  have ct4b := carry_bounded T LT aT.2.2.1 4 (by omega)
  have ct5b := carry_bounded T LT aT.2.2.1 5 roomT
  have cs5b := carry_bounded S LS aS.2.2.1 5 roomS
  have cr5b := carry_bounded R LR aR.2.2.1 5 roomR
  have cp5b := carry_bounded P LP aP.2.2.1 5 roomP
  have cw5b := carry_bounded W LW aW.2.2.1 5 roomW
  have bt2b := backCarry_bounded T LT 2 aT.2.2.1
  have bt3b := backCarry_bounded T LT 3 aT.2.2.1
  have bp4b := backCarry_bounded P LP 4 aP.2.2.1
  have bw4b := backCarry_bounded W LW 4 aW.2.2.1
  have bt5b := backCarry_bounded T LT 5 aT.2.2.1
  have bs5b := backCarry_bounded S LS 5 aS.2.2.1
  have br5b := backCarry_bounded R LR 5 aR.2.2.1
  have bp5b := backCarry_bounded P LP 5 aP.2.2.1
  have bw5b := backCarry_bounded W LW 5 aW.2.2.1
  have ct5 : carry T 5 = (T 4 + carry T 4) / 10 := rfl
  have cs5 : carry S 5 = S 4 / 10 := by
    change (S 4 + carry S 4) / 10 = S 4 / 10
    rw [cs4, Nat.add_zero]
  have cr5 : carry R 5 = (R 4 + 1) / 10 := by
    change (R 4 + carry R 4) / 10 = (R 4 + 1) / 10
    rw [cR4]
  have cp5 : carry P 5 = (P 4 + 1) / 10 := by
    change (P 4 + carry P 4) / 10 = (P 4 + 1) / 10
    rw [cP4]
  have cw5 : carry W 5 = (W 4 + 1) / 10 := by
    change (W 4 + carry W 4) / 10 = (W 4 + 1) / 10
    rw [cW4]
  have bt4eq := backward T LT 4 aT (by omega)
  have bs4eq := backward S LS 4 aS (by omega)
  have br4eq := backward R LR 4 aR (by omega)
  have bp4eq := backward P LP 4 aP (by omega)
  have bw4eq := backward W LW 4 aW (by omega)
  simp only [Nat.reduceAdd] at bt4eq bs4eq br4eq bp4eq bw4eq
  rw [bs4] at bs4eq
  rw [bR4] at br4eq
  have eqTS := growing T S LT 4 aT gT mapTS (by decide) (by omega)
  have eqSR := nongrowing S R LS 4 aS nS mapSR (by omega)
  have eqRP := nongrowing R P LR 4 aR nR mapRP (by omega)
  have eqPW := growing P W LP 4 aP gP mapPW (by decide) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at eqTS eqSR eqRP eqPW
  simp only [bs4, cs4, Nat.add_zero] at eqSR
  simp only [bR4, cR4] at eqRP
  have eqPW' : W 4 + 10 * (carry P 5 + 1) = P 4 + 19 + backCarry P LP 4 := by
    simpa only [bP3, p3, cP4, Nat.add_assoc, Nat.reduceAdd] using eqPW
  exact ⟨aT.2.2.1 4 (by omega), aS.2.2.1 4 (by omega),
    aR.2.2.1 4 (by omega), aP.2.2.1 4 (by omega), aW.2.2.1 4 (by omega),
    ct3b, bt2b, bt3b, ct4b, ct5b, cs5b, cr5b, cp5b, cw5b,
    bt4, bp4b, bw4b, bt5b, bs5b, br5b, bp5b, bw5b,
    ct4, bt3, oldT, forks, ct5, cs5, cr5, cp5, cw5,
    bt4eq, bs4eq, br4eq, bp4eq, bw4eq, eqTS, eqSR, eqRP, eqPW'⟩

private theorem initial_four_five_six_transport
    (A C V W : Nat → Nat) (K J N : Nat)
    (hC : OneSixFourIncomingPorts C A K)
    (hV : TenFourteenNineIncomingPorts V C J)
    (hW : FiveSevenFourIncomingPorts W V N) :
    (A 3 = 4 → C 3 = 12 ∧ backCarry C K 4 = 0 ∧
      V 3 = 2 ∧ W 3 = 11 ∧ backCarry W N 4 = 0) ∧
    (A 3 = 5 → C 3 = 12 ∧ backCarry C K 4 = 1 ∧
      V 3 = 2 ∧ W 3 = 11 ∧ backCarry W N 4 = 0) ∧
    (A 3 = 6 → C 3 = 13 ∧ backCarry C K 4 = 0 ∧
      V 3 = 3 ∧ W 3 = 11 ∧ backCarry W N 4 = 1) := by
  rcases hC with
    ⟨c0, c1, c2, cc1, cc2, cc3, bc1, bc2, bc3, cl, bbC, ec, a4, a5, a6, a9⟩
  rcases hV with
    ⟨v0, v1, v2, cv1, cv2, cv3, bv1, bv2, bv3, vu, bbV, ev, c12, c13, c14, c9⟩
  rcases hW with
    ⟨w0, w1, w2, cw1, cw2, cw3, bw1, bw2, bw3, wl, bbW, ew, v2', v3, v4, v9⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := a4 h
    have hv := c12 hc.1
    have hw := v2' hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩
  · intro h
    have hc := a5 h
    have hv := c12 hc.1
    have hw := v2' hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩
  · intro h
    have hc := a6 h
    have hv := c13 hc.1
    have hw := v3 hv.1
    exact ⟨hc.1, hc.2.1, hv.1, hw.1, hw.2.1⟩

private theorem original_index_four_transfer
    (A C V W : Nat → Nat) (K J N : Nat)
    (aC : Admissible K C) (aV : Admissible J V) (aW : Admissible N W)
    (roomC : 5 ≤ K) (roomV : 5 ≤ J) (roomW : 5 ≤ N)
    (nC : carry C K = 0) (gV : carry V J = 1) (nW : carry W N = 0)
    (mapCA : ∀ i, i < K → nextColumns C K i = A i)
    (mapVC : ∀ i, i < J + 1 → nextColumns V J i = C i)
    (mapWV : ∀ i, i < N → nextColumns W N i = V i)
    (hC : OneSixFourIncomingPorts C A K)
    (hV : TenFourteenNineIncomingPorts V C J)
    (hW : FiveSevenFourIncomingPorts W V N)
    (w3 : W 3 = 11) (w4 : W 4 = 9) (cw5 : carry W 5 = 1)
    (bw : backCarry W N 4 = backCarry W N 5) :
    (A 3 = 4 → False) ∧
    (A 3 = 5 →
      V 4 = 9 ∧ C 4 = 11 + backCarry V J 4 ∧
      backCarry V J 4 = backCarry V J 5 ∧
      A 4 = 3 + 2 * backCarry V J 4 + backCarry C K 5 ∧
      3 ≤ A 4 ∧ A 4 ≤ 6) ∧
    (A 3 = 6 →
      V 4 = 0 ∧ C 4 = 3 ∧ backCarry V J 4 = 0 ∧
      A 4 = 7 + backCarry C K 5 ∧ (A 4 = 7 ∨ A 4 = 8)) := by
  have hTransport := initial_four_five_six_transport A C V W K J N hC hV hW
  have cc3 : carry C 3 = 0 := hC.2.2.2.2.2.1
  have cv3 : carry V 3 = 1 := hV.2.2.2.2.2.1
  have bv3 : backCarry V J 3 = 0 := hV.2.2.2.2.2.2.2.2.1
  have cw3 : carry W 3 = 0 := hW.2.2.2.2.2.1
  have cw4 : carry W 4 = 1 := by
    change (W 3 + carry W 3) / 10 = 1
    rw [w3, cw3]
  have bbV4 := backCarry_bounded V J 4 aV.2.2.1
  have bbV5 := backCarry_bounded V J 5 aV.2.2.1
  have bbC5 := backCarry_bounded C K 5 aC.2.2.1
  have bV4eq := backward V J 4 aV (by omega)
  have bC4eq := backward C K 4 aC (by omega)
  simp only [Nat.reduceAdd] at bV4eq bC4eq
  have eWV := nongrowing W V N 4 aW nW mapWV (by omega)
  have eVC := growing V C J 4 aV gV mapVC (by decide) (by omega)
  have eCA := nongrowing C A K 4 aC nC mapCA (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at eWV eVC eCA
  simp only [w4, cw5, cw4] at eWV
  simp only [bv3, Nat.add_zero] at eVC
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    rcases hTransport.1 hA with ⟨c3, bc4, v3, hw3, bw4⟩
    have bw5 : backCarry W N 5 = 0 := by omega
    have v4 : V 4 = 9 := by omega
    have cv4 : carry V 4 = 0 := by
      change (V 3 + carry V 3) / 10 = 0
      rw [v3, cv3]
    have cv5 : carry V 5 = 0 := by
      change (V 4 + carry V 4) / 10 = 0
      rw [v4, cv4]
    have e : C 4 = 11 + backCarry V J 4 := by omega
    omega
  · intro hA
    rcases hTransport.2.1 hA with ⟨c3, bc4, v3, hw3, bw4⟩
    have bw5 : backCarry W N 5 = 0 := by omega
    have v4 : V 4 = 9 := by omega
    have cv4 : carry V 4 = 0 := by
      change (V 3 + carry V 3) / 10 = 0
      rw [v3, cv3]
    have cv5 : carry V 5 = 0 := by
      change (V 4 + carry V 4) / 10 = 0
      rw [v4, cv4]
    have c4 : C 4 = 11 + backCarry V J 4 := by omega
    have bV : backCarry V J 4 = backCarry V J 5 := by omega
    have cc4 : carry C 4 = 1 := by
      change (C 3 + carry C 3) / 10 = 1
      rw [c3, cc3]
    have cc5 : carry C 5 = 1 := by
      change (C 4 + carry C 4) / 10 = 1
      omega
    have a4 : A 4 = 3 + 2 * backCarry V J 4 + backCarry C K 5 := by omega
    exact ⟨v4, c4, bV, a4, by omega, by omega⟩
  · intro hA
    rcases hTransport.2.2 hA with ⟨c3, bc4, v3, hw3, bw4⟩
    have bw5 : backCarry W N 5 = 1 := by omega
    have v4 : V 4 = 0 := by omega
    have cv4 : carry V 4 = 0 := by
      change (V 3 + carry V 3) / 10 = 0
      rw [v3, cv3]
    have cv5 : carry V 5 = 0 := by
      change (V 4 + carry V 4) / 10 = 0
      rw [v4, cv4]
    have bV : backCarry V J 4 = 0 := by omega
    have c4 : C 4 = 3 := by omega
    have cc4 : carry C 4 = 1 := by
      change (C 3 + carry C 3) / 10 = 1
      rw [c3, cc3]
    have cc5 : carry C 5 = 0 := by
      change (C 4 + carry C 4) / 10 = 0
      rw [c4, cc4]
    have a4 : A 4 = 7 + backCarry C K 5 := by omega
    exact ⟨v4, c4, bV, a4, by omega⟩

theorem supplied_five_seven_four_index_four
    (k H : Nat) (a : Nat → Nat) (hClock : 10 ≤ k)
    (ha : Canonical (orbit 196 k) a H)
    (hLowThree : carry (columnSum a H) 3 = 0)
    (hOld : SameFiveSevenFourEighteenIncoming k H a) :
    SameFiveSevenFourEighteenIncoming k H a ∧ SameFiveSevenFourIndexFour k H a := by
  refine ⟨hOld, ?_⟩
  rcases hOld with
    ⟨c, K, hSource, e, N, he, hStepE, hDigitsE, hNK, hN, hNGE, hPortsE,
      hJoint, hEarlier⟩
  have hNew : columnSum a H 3 = 11 → columnSum c K 2 = 11 →
      columnSum a H 4 = 9 ∧ carry (columnSum a H) 5 = 1 ∧
        backCarry (columnSum a H) H 4 = backCarry (columnSum a H) H 5 ∧
        GenuineSevenFiveIndexFour ((k - 1) - 1) N K H e c a := by
    intro hW hP
    have hForced := hJoint.2.2.2 hW hP
    rcases hForced with
      ⟨hP1, hP3, hCP4, hBP3, hR0, hR1, hR2, hCR3, hBR3, hR3, hBR4⟩
    rcases hSource with
      ⟨hc, hStepP, hDigitsP, hModesP, hKH, hK, hGrowP, hPortsP, hUpperW⟩
    rcases hEarlier hW hP with
      ⟨s, LS, hs, hStepS, hDigitsS, hSN, hSRoom, hNGS, hSPorts, hBefore⟩
    rcases hBefore with
      ⟨t, LT, ht, hStepT, hDigitsT, hTLS, hTRoom, hGrowT, hTPorts⟩
    have roomT := actual_width_five ((((k - 1) - 1) - 1) - 1) LT t (by omega) ht
    have roomS : 5 ≤ LS := by omega
    have roomR : 5 ≤ N := by omega
    have roomP : 5 ≤ K := by omega
    have roomW : 5 ≤ H := by omega
    have aT := NormalizationBridge.canonical_admissible _ _ _ ht
    have aS := NormalizationBridge.canonical_admissible _ _ _ hs
    have aR := NormalizationBridge.canonical_admissible _ _ _ he
    have aP := NormalizationBridge.canonical_admissible _ _ _ hc
    have aW := NormalizationBridge.canonical_admissible _ _ _ ha
    have mapTS : ∀ i, i < LT + 1 →
        nextColumns (columnSum t LT) LT i = columnSum s LS i := by
      intro i hi
      exact hDigitsT.columns i (by omega)
    have mapSR : ∀ i, i < LS →
        nextColumns (columnSum s LS) LS i = columnSum e N i := by
      intro i hi
      exact hDigitsS.columns i (by omega)
    have mapRP : ∀ i, i < N →
        nextColumns (columnSum e N) N i = columnSum c K i := by
      intro i hi
      exact hDigitsE.columns i (by omega)
    have mapPW : ∀ i, i < K + 1 →
        nextColumns (columnSum c K) K i = columnSum a H i := by
      intro i hi
      exact hDigitsP.columns i (by omega)
    have hSys := actual_index_four_system
      (columnSum t LT) (columnSum s LS) (columnSum e N) (columnSum c K) (columnSum a H)
      LT LS N K H aT aS aR aP aW roomT roomS roomR roomP roomW
      hGrowT hNGS hNGE hGrowP mapTS mapSR mapRP mapPW hTPorts hSPorts
      hR3 hCR3 hBR4 hP3 hCP4 hBP3 hW hLowThree
    have hReduced := index_four_system_restriction
      ((columnSum t LT) 2)
      ((columnSum t LT) 3)
      (carry (columnSum t LT) 3)
      (backCarry (columnSum t LT) LT 2)
      (backCarry (columnSum t LT) LT 3)
      ((columnSum t LT) 4)
      ((columnSum s LS) 4)
      ((columnSum e N) 4)
      ((columnSum c K) 4)
      ((columnSum a H) 4)
      (carry (columnSum t LT) 4)
      (carry (columnSum t LT) 5)
      (carry (columnSum s LS) 5)
      (carry (columnSum e N) 5)
      (carry (columnSum c K) 5)
      (carry (columnSum a H) 5)
      (backCarry (columnSum t LT) LT 4)
      (backCarry (columnSum c K) K 4)
      (backCarry (columnSum a H) H 4)
      (backCarry (columnSum t LT) LT 5)
      (backCarry (columnSum s LS) LS 5)
      (backCarry (columnSum e N) N 5)
      (backCarry (columnSum c K) K 5)
      (backCarry (columnSum a H) H 5) hSys
    rcases hReduced with
      ⟨hS4, hR4, hP4, hW4, hCS5, hCR5, hCP5, hCW5, hBS5, hBR5, hBP4, hBW, hT4⟩
    refine ⟨hW4, hCW5, hBW, ?_⟩
    exact ⟨s, LS, hs, hStepS, hDigitsS, hSN, hSRoom, hNGS, hSPorts,
      t, LT, ht, hStepT, hDigitsT, hTLS, hTRoom, hGrowT, hTPorts,
      roomT, roomS, roomR, roomP, roomW, hSys⟩
  exact ⟨c, K, hSource, e, N, he, hStepE, hDigitsE, hNK, hN, hNGE,
    hPortsE, hJoint, hEarlier, hNew⟩

#print axioms supplied_five_seven_four_index_four

theorem supplied_two_twelve_nine_index_four
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineEighteenIncoming k H a) :
    GenuineTwoTwelveNineEighteenIncoming k H a ∧ GenuineTwoTwelveNineIndexFour k H a := by
  refine ⟨hOld, ?_⟩
  rcases hOld with
    ⟨c, K, hRetained, v, J, hGrowing, w, N, hNongrowing, hClock,
      hIncoming, hForced, hUpper, hNine, hJoint, hEighteen⟩
  have keepC := hRetained
  have keepV := hGrowing
  have keepW := hNongrowing
  rcases hRetained with ⟨hc, hStepC, hDigitsC, hKH, hK, hNGC, hPortsC⟩
  rcases hGrowing with ⟨hv, hStepV, hDigitsV, hJK, hJ, hGrowV, hPortsV⟩
  rcases hNongrowing with ⟨hw, hStepW, hDigitsW, hNJ, hN, hNGW, hPortsW⟩
  have hLowW : carry (columnSum w N) 3 = 0 := hPortsW.2.2.2.2.2.1
  have hLower := supplied_five_seven_four_index_four
    (((k - 1) - 1) - 1) N w (by omega) hw hLowW hEighteen
  rcases hLower.2 with
    ⟨p, LP, hPSource, r, LR, hr, hStepR, hDigitsR, hLRP, hLR, hNGR,
      hPortsR, hJointR, hEarlierR, hIndexR⟩
  have hP2cases : columnSum p LP 2 = 2 ∨ columnSum p LP 2 = 11 := by
    rcases hPSource with
      ⟨hp, hStepP, hDigitsP, hModesP, hWidthP, hRoomP, hGrowP, hPortsP, hWUpper⟩
    rcases hPortsP.2.2.2.1 with hTwo | hEleven
    · exact Or.inl hTwo.1
    · exact Or.inr hEleven.1
  have roomW := actual_width_five (((k - 1) - 1) - 1) N w (by omega) hw
  have roomV : 5 ≤ J := by omega
  have roomC : 5 ≤ K := by omega
  have aC := NormalizationBridge.canonical_admissible _ _ _ hc
  have aV := NormalizationBridge.canonical_admissible _ _ _ hv
  have aW := NormalizationBridge.canonical_admissible _ _ _ hw
  have mapCA : ∀ i, i < K →
      nextColumns (columnSum c K) K i = columnSum a H i := by
    intro i hi
    exact hDigitsC.columns i (by omega)
  have mapVC : ∀ i, i < J + 1 →
      nextColumns (columnSum v J) J i = columnSum c K i := by
    intro i hi
    exact hDigitsV.columns i (by omega)
  have mapWV : ∀ i, i < N →
      nextColumns (columnSum w N) N i = columnSum v J i := by
    intro i hi
    exact hDigitsW.columns i (by omega)
  have hTransport := initial_four_five_six_transport
    (columnSum a H) (columnSum c K) (columnSum v J) (columnSum w N)
    K J N hPortsC hPortsV hPortsW
  have hTransfer : columnSum w N 3 = 11 → columnSum p LP 2 = 11 →
      (columnSum a H 3 = 4 → False) ∧
      (columnSum a H 3 = 5 →
        columnSum v J 4 = 9 ∧
        columnSum c K 4 = 11 + backCarry (columnSum v J) J 4 ∧
        backCarry (columnSum v J) J 4 = backCarry (columnSum v J) J 5 ∧
        columnSum a H 4 =
          3 + 2 * backCarry (columnSum v J) J 4 + backCarry (columnSum c K) K 5 ∧
        3 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6) ∧
      (columnSum a H 3 = 6 →
        columnSum v J 4 = 0 ∧ columnSum c K 4 = 3 ∧
        backCarry (columnSum v J) J 4 = 0 ∧
        columnSum a H 4 = 7 + backCarry (columnSum c K) K 5 ∧
        (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8)) := by
    intro hW3 hP2
    have hIndex := hIndexR hW3 hP2
    exact original_index_four_transfer
      (columnSum a H) (columnSum c K) (columnSum v J) (columnSum w N)
      K J N aC aV aW roomC roomV roomW hNGC hGrowV hNGW
      mapCA mapVC mapWV hPortsC hPortsV hPortsW
      hW3 hIndex.1 hIndex.2.1 hIndex.2.2.1
  have hFour : columnSum a H 3 = 4 → columnSum p LP 2 = 2 := by
    intro hA
    rcases hP2cases with hTwo | hEleven
    · exact hTwo
    · rcases hTransport.1 hA with ⟨hC3, hBC4, hV3, hW3, hBW4⟩
      exact False.elim ((hTransfer hW3 hEleven).1 hA)
  have hFive : columnSum a H 3 = 5 → columnSum p LP 2 = 11 →
      columnSum v J 4 = 9 ∧
      columnSum c K 4 = 11 + backCarry (columnSum v J) J 4 ∧
      backCarry (columnSum v J) J 4 = backCarry (columnSum v J) J 5 ∧
      columnSum a H 4 =
        3 + 2 * backCarry (columnSum v J) J 4 + backCarry (columnSum c K) K 5 ∧
      3 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6 := by
    intro hA hP2
    rcases hTransport.2.1 hA with ⟨hC3, hBC4, hV3, hW3, hBW4⟩
    exact (hTransfer hW3 hP2).2.1 hA
  have hSix : columnSum a H 3 = 6 → columnSum p LP 2 = 11 →
      columnSum v J 4 = 0 ∧ columnSum c K 4 = 3 ∧
      backCarry (columnSum v J) J 4 = 0 ∧
      columnSum a H 4 = 7 + backCarry (columnSum c K) K 5 ∧
      (columnSum a H 4 = 7 ∨ columnSum a H 4 = 8) := by
    intro hA hP2
    rcases hTransport.2.2 hA with ⟨hC3, hBC4, hV3, hW3, hBW4⟩
    exact (hTransfer hW3 hP2).2.2 hA
  exact ⟨c, K, keepC, v, J, keepV, w, N, keepW, hClock,
    hIncoming, hForced, hUpper, hNine, hJoint, hEighteen,
    p, LP, hPSource, r, LR, hr, hStepR, hDigitsR, hLRP, hLR, hNGR,
    hPortsR, hJointR, hEarlierR, hIndexR, hFour, hFive, hSix⟩

#print axioms supplied_two_twelve_nine_index_four

end Direct196Nongrowth.KFourTwoTwelveNineIndexFour
