import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A five-row necessary-condition obstruction for one original column.
The row order is P,L,K,J,I. A growing P with delay at least7 cannot
feed nongrowing L10, K11 and J00 followed by a source I with high1.
All original transitions and the four adjacent emissions are retained.
There is no binary-output, centre, root-row or history assumption.
-/
namespace Direct196Overflow.AZeroLowHUpperStrip
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem strip_scalar
    (l k j i bl bk bj bi : Nat)
    (_hbl : bl ≤ 1) (_hbk : bk ≤ 1) (_hbj : bj ≤ 1) (_hbi : bi ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 1)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : (k+1)%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (hl : 7 ≤ l) : False := by
  have hl9 : l ≤ 9 := by omega
  by_cases hn : l = 9
  · have hbl : bl = 0 := by omega
    have hk : k = 9 := by
      simpa only [hn,hbl,Nat.reduceAdd,Nat.reduceMod] using el.symm
    have hbk : bk = 1 := by omega
    have hj : j = 0 := by
      simpa only [hk,hbk,Nat.reduceAdd,Nat.reduceMod] using ek.symm
    have hei : bj%10 = i := by
      simpa only [hj,Nat.zero_mod,Nat.zero_add] using ej
    omega
  · have hl8 : l ≤ 8 := by omega
    have hk : 15 ≤ k ∧ k ≤ 18 := by omega
    have hj : 11 ≤ j := by omega
    omega

/-- A single original P/L/K/J/I column already excludes these ports. -/
theorem large_delay_upper_strip_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 5 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1)
    (hdelay : 7 ≤ (s 0).delay.toNat)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).high = 1) : False := by
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hP,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hl : 7 ≤ a 1 := by omega
  have ql := (ht 1 (by decide)).2.2.2.1.trans hL.2.2
  have qk := (ht 2 (by decide)).2.2.2.1.trans hK.2.2
  have qj := (ht 3 (by decide)).2.2.2.1.trans hJ.2.2
  have qi := (ht 4 (by decide)).2.2.2.1.trans hI
  have el : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,hL.1,if_true,hL.2.1] using he 1 (by decide)
  have ek : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hK.1,if_true,hK.2.1] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,hJ.1,if_true,hJ.2.1,Nat.add_zero] using he 3 (by decide)
  exact strip_scalar (a 1) (a 2) (a 3) (a 4)
    (t 1).high (t 2).high (t 3).high (t 4).high
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1
    ql qk qj qi el ek ej hl

#print axioms large_delay_upper_strip_impossible
end Direct196Overflow.AZeroLowHUpperStrip
