import P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
import Lean

/-! SOURCE_ONLY_UNCOMPILED.
A strict SAME-actual return for the complete outer pair [12,9]:
[12,9] <-NG [6,4] <-NG [3,2] <-G [12,9].
The growing edge reduces width. Its actual carry overlap excludes width four,
so the return preserves width at least five. Strong width induction then
excludes the pair without fixing its third coefficient.
No assertion about all-time nonpalindromicity of 196 is made.
Accepted private suppliers are referenced, not reproved. -/

namespace P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

macro "thirteenReturnBase[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private abbrev NgCell := thirteenReturnBase[NgCell]
private abbrev ng_cell := thirteenReturnBase[ng_cell]
private abbrev growing_head := thirteenReturnBase[growing_head]
private abbrev growing_emission := thirteenReturnBase[growing_emission]
private abbrev actual_predecessor := thirteenReturnBase[actual_predecessor]
private abbrev actual_positive_clock := thirteenReturnBase[actual_positive_clock]
private abbrev ng_zero_zero := thirteenReturnBase[ng_zero_zero]
private abbrev high_transition := thirteenReturnBase[high_transition]

private theorem ng_zero_one_two
    (x a b : Nat) (h : NgCell x 0 1 2 a b) :
    x = 11 ∧ a = 1 ∧ b = 0 := by
  rcases h with ⟨_hx,_ha,_hb,_hl,_hu,_he⟩
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_six_second_four_impossible
    (x a : Nat) (_ha : a ≤ 1)
    (_he : 4 = (x+1)%10+(15+a)%10) : False := by
  omega

private theorem growing_three_two_second
    (x a b : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_ht : a = (x+b)/10)
    (_he : 2 = (x+1)%10+(12+a)%10) :
    x = 9 ∧ a = 0 ∧ b = 0 := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem twelve_nine_nongrowing_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 9) :
    ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ 5 ≤ L ∧ L = W ∧
      columnSum p L 0 = 6 ∧ columnSum p L 1 = 4 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    have hn0 := ng_cell (columnSum p L) L 0 0 0 12 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 12
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 6 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 0 9 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1raw,_hl2,_hh2⟩ := ng_zero_zero
      (columnSum p L 1) 9
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hp1 : columnSum p L 1 = 4 := by omega
    exact ⟨p,L,hp,by omega,hLW,hp0,hp1⟩
  · exfalso
    have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ :=
      growing_head (columnSum p L) L 12 hpa hpg ep0
    have hlow : carry (columnSum p L) 1 = columnSum p L 0/10 := rfl
    omega

private theorem six_four_nongrowing_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 4) :
    ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ 5 ≤ L ∧ L = W ∧
      columnSum p L 0 = 3 ∧ columnSum p L 1 = 2 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hpng : carry (columnSum p L) L = 0
  · have hLW : L = W := by
      simpa only [nextWidth,if_pos hpng] using hpnext
    have hn0 := ng_cell (columnSum p L) L 0 0 0 6 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 6
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 3 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 0 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 0 4 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1raw,_hl2,_hh2⟩ := ng_zero_zero
      (columnSum p L 1) 4
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hp1 : columnSum p L 1 = 2 := by omega
    exact ⟨p,L,hp,by omega,hLW,hp0,hp1⟩
  · exfalso
    have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ :=
      growing_head (columnSum p L) L 6 hpa hpg ep0
    have hp0 : columnSum p L 0 = 15 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    have hab : carry (columnSum p L) (L-1) ≤ 1 :=
      carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
    have he1 : 4 = (columnSum p L 1+1)%10+
        (15+carry (columnSum p L) (L-1))%10 := by
      simpa only [ep1,hp0,hl1,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    exact growing_six_second_four_impossible
      (columnSum p L 1) (carry (columnSum p L) (L-1)) hab he1

private theorem three_two_growing_predecessor
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 2) :
    ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧ 5 ≤ L ∧ L+1 = W ∧
      columnSum p L 0 = 12 ∧ columnSum p L 1 = 9 := by
  have hkpos := actual_positive_clock k W d hcanon hW
  obtain ⟨p,L,hp,hpa,hL,hpnext,hpjoin⟩ :=
    actual_predecessor k W d hkpos hcanon hW
  have ep0 := (hpjoin 0 (by omega)).trans h0
  have ep1 := (hpjoin 1 (by omega)).trans h1
  by_cases hpng : carry (columnSum p L) L = 0
  · exfalso
    have hn0 := ng_cell (columnSum p L) L 0 0 0 3 hpa (by omega)
      hpng rfl (by simpa only [Nat.sub_zero] using hpng) ep0
    obtain ⟨hp0raw,hl1,hh1raw⟩ := ng_zero_zero
      (columnSum p L 0) 3
      (carry (columnSum p L) 1) (carry (columnSum p L) (L-1)) hn0
    have hp0 : columnSum p L 0 = 1 := by omega
    have hh1 : carry (columnSum p L) (L-1) = 1 := by omega
    have hn1 := ng_cell (columnSum p L) L 1 0 1 2 hpa (by omega)
      hpng hl1 hh1 ep1
    obtain ⟨hp1,_hl2,_hh2⟩ := ng_zero_one_two
      (columnSum p L 1)
      (carry (columnSum p L) 2) (carry (columnSum p L) (L-2)) hn1
    have hsecond :=
      (Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) p L hp hp0).1
    omega
  · have hb := carry_bounded (columnSum p L) L hpa.2.2.1 L (Nat.le_refl L)
    have hpg : carry (columnSum p L) L = 1 := by omega
    have hLW : L+1 = W := by
      simpa only [nextWidth,if_neg hpng] using hpnext
    obtain ⟨_hx,_hl,_hh,_he,_ht⟩ :=
      growing_head (columnSum p L) L 3 hpa hpg ep0
    have hp0 : columnSum p L 0 = 12 := by omega
    have hl1 : carry (columnSum p L) 1 = 1 := by omega
    have hab : carry (columnSum p L) (L-1) ≤ 1 :=
      carry_bounded (columnSum p L) L hpa.2.2.1 (L-1) (Nat.sub_le L 1)
    have hbb : carry (columnSum p L) (L-2) ≤ 1 :=
      carry_bounded (columnSum p L) L hpa.2.2.1 (L-2) (Nat.sub_le L 2)
    have ht1 : carry (columnSum p L) (L-1) =
        (columnSum p L 1+carry (columnSum p L) (L-2))/10 := by
      simpa only [Nat.reduceAdd] using
        (high_transition (columnSum p L) L 1 hpa (by omega))
    have he1 : 2 = (columnSum p L 1+1)%10+
        (12+carry (columnSum p L) (L-1))%10 := by
      simpa only [ep1,hp0,hl1,Nat.reduceSub] using
        (growing_emission (columnSum p L) L 1 hpa (by decide) (by omega) hpg)
    obtain ⟨hp1,_hh1,hh2⟩ := growing_three_two_second
      (columnSum p L 1) (carry (columnSum p L) (L-1))
      (carry (columnSum p L) (L-2))
      (hpa.2.2.1 1 (by omega)) hab hbb ht1 he1
    have hl2 : carry (columnSum p L) 2 = 1 := by
      change (columnSum p L 1+carry (columnSum p L) 1)/10 = 1
      rw [hp1,hl1]
    have hL5 : 5 ≤ L := by
      by_cases hlarge : 5 ≤ L
      · exact hlarge
      · have hL4 : L = 4 := by omega
        have hi : L-2 = 2 := by omega
        rw [hi] at hh2
        omega
    exact ⟨p,L,hp,hL5,hLW,hp0,hp1⟩

theorem actual196_twelve_nine_width_descent
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 9) :
    ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-3)) p L ∧ 5 ≤ L ∧ L+1 = W ∧
      columnSum p L 0 = 12 ∧ columnSum p L 1 = 9 := by
  obtain ⟨p,L,hp,hL,hLW,hp0,hp1⟩ :=
    twelve_nine_nongrowing_predecessor k W d hcanon hW h0 h1
  obtain ⟨q,M,hq,hM,hML,hq0,hq1⟩ :=
    six_four_nongrowing_predecessor (k-1) L p hp hL hp0 hp1
  obtain ⟨r,N,hr,hN,hNM,hr0,hr1⟩ :=
    three_two_growing_predecessor (k-1-1) M q hq hM hq0 hq1
  have hclock : k-1-1-1 = k-3 := by omega
  rw [hclock] at hr
  exact ⟨r,N,hr,hN,by omega,hr0,hr1⟩

theorem actual196_twelve_nine_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 12) (h1 : columnSum d W 1 = 9) :
    False := by
  have hAll : ∀ n : Nat, ∀ t : Nat, ∀ f : Nat → Nat,
      Canonical (orbit 196 t) f n → 5 ≤ n →
      columnSum f n 0 = 12 → columnSum f n 1 = 9 → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t f hf hn hf0 hf1
      obtain ⟨p,L,hp,hL,hLn,hp0,hp1⟩ :=
        actual196_twelve_nine_width_descent t n f hf hn hf0 hf1
      exact ih L (by omega) (t-3) p hp hL hp0 hp1
  exact hAll W k d hcanon hW h0 h1

theorem actual196_three_two_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 2) :
    False := by
  obtain ⟨p,L,hp,hL,_hLW,hp0,hp1⟩ :=
    three_two_growing_predecessor k W d hcanon hW h0 h1
  exact actual196_twelve_nine_impossible (k-1) L p hp hL hp0 hp1

theorem actual196_six_four_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 4) :
    False := by
  obtain ⟨p,L,hp,hL,_hLW,hp0,hp1⟩ :=
    six_four_nongrowing_predecessor k W d hcanon hW h0 h1
  exact actual196_three_two_impossible (k-1) L p hp hL hp0 hp1

#print axioms P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn.actual196_twelve_nine_width_descent
#print axioms P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn.actual196_twelve_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn.actual196_three_two_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn.actual196_six_four_impossible

end P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn
