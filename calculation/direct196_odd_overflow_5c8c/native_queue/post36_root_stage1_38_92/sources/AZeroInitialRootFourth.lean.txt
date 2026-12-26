import P196.Direct196Overflow.AZeroNineBalance
import P196.Direct196Overflow.AZeroFullColumns

/-! The initial R/P column-three consequence of the original growing edge.
The accepted bounded-output balance theorem is reused directly. -/
namespace Direct196Overflow.AZeroInitialRootFourth
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

theorem initial_root_fourth_from_emission :
    ∀ (r s : State) (x y : Nat)
    (_ht : Transition r x s) (_he : emit r x s.high = y)
    (_hg : r.overflow = 1) (_hl : r.low = 1)
    (_hd : r.delay.toNat = 1+r.high) (_hy : y = 2 ∨ y = 11),
    r.high ≤ 1 ∧ s.low = r.high ∧
    ((y = 2 ∧ x = 9*r.high) ∨ (y = 11 ∧ x = 18 ∧ r.high = 1)) := by
  intro r s x y ht he hg hl hd hy
  have hb : r.high ≤ 1 := by
    have hx := ht.1
    have hs := ht.2.2.1
    have hq := ht.2.2.2.1
    omega
  have bal : r.delay.toNat+r.low = 2+r.high := by omega
  have em : (x+r.low)%10+r.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have b := bounded_output_balance x s.high r.low r.high r.delay.toNat 2 y
    ht.1 ht.2.2.1 (by omega) ht.2.2.2.1 bal em (by omega) (by omega)
  have nextLow : s.low = r.high := by
    have hs := congrArg State.low ht.2.2.2.2
    have hn : s.low = (x+r.low)/10 := by
      simpa only [nextState] using hs
    exact hn.trans b.1
  have eqn : x+2 = y+9*r.high := by
    have hm := Nat.mod_add_div (x+r.low) 10
    rw [b.1] at hm
    omega
  refine ⟨hb,nextLow,?_⟩
  rcases hy with h2 | h11
  · exact Or.inl ⟨h2,by omega⟩
  · have hi : r.high = 1 := by
      by_cases hz : r.high = 0
      · have xx : x = 9 := by omega
        have q := b.1
        rw [xx,hl,hz] at q
        omega
      · omega
    exact Or.inr ⟨h11,by omega,hi⟩

theorem actual_initial_root_fourth :
    ∀ (W : Nat) (r p : Nat → Nat)
    (_ha : Admissible W r) (_hfit : 3 < W)
    (_hmap : ∀ k, k < W+1 → p k = nextColumns r W k)
    (_h0 : r 0 = 9) (_h1 : r 1 = 9) (_h2 : r 2 = 11)
    (_hg : carry r W = 1)
    (_hd : extended r W (W-3) = 1+carry r (W-3))
    (_hp : p 3 = 2 ∨ p 3 = 11),
    carry r (W-3) ≤ 1 ∧ carry r 4 = carry r (W-3) ∧
    ((p 3 = 2 ∧ r 3 = 9*carry r (W-3)) ∨
      (p 3 = 11 ∧ r 3 = 18 ∧ carry r (W-3) = 1)) := by
  intro W r p ha hfit hmap h0 h1 h2 hg hd hp
  have low : carry r 3 = 1 := by simp [carry,h0,h1,h2]
  have delay : (actualState W r 3).delay.toNat =
      1+(actualState W r 3).high := by
    change (if carry r W = 0 then (-1 : Int)
      else Int.ofNat (extended r W (W-3))).toNat = 1+carry r (W-3)
    rw [hg]
    change extended r W (W-3) = 1+carry r (W-3)
    exact hd
  exact initial_root_fourth_from_emission
    (actualState W r 3) (actualState W r 4) (r 3) (p 3)
    (actual_transition_full W r ha 3 hfit)
    ((actual_emit_full W r ha 3 hfit).trans (hmap 3 (by omega)).symm)
    hg low delay hp

#print axioms Direct196Overflow.AZeroInitialRootFourth.initial_root_fourth_from_emission
#print axioms Direct196Overflow.AZeroInitialRootFourth.actual_initial_root_fourth

end Direct196Overflow.AZeroInitialRootFourth
