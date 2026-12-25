import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! A fixed-width obstruction at the center of the required earlier j row.
This is conditional on the SAME canonical numeric predecessor and successor.
It excludes a supplied width14 successor with seventh paired coefficient12.
It makes no arbitrary-width or orbit196 conclusion by itself. -/
namespace P196.Direct196Nongrowth.QIncomingWidth13GrowthBound
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem numeric_growth_middle_le_eleven
    (n : Nat) (d e : Nat → Nat)
    (hd : Canonical n d 13)
    (he : Canonical (step n) e 14)
    (hg : carry (columnSum d 13) 13 = 1)
    (hp : [columnSum d 13 0,columnSum d 13 1,columnSum d 13 2,
      columnSum d 13 3,columnSum d 13 4,columnSum d 13 5]=[9,16,11,9,7,2]) :
    columnSum e 14 6 ≤ 11 := by
  let q : Nat → Nat := columnSum d 13
  have h0 : q 0=9 := by
    simpa [q] using congrArg (fun w : List Nat => w[0]!) hp
  have h1 : q 1=16 := by
    simpa [q] using congrArg (fun w : List Nat => w[1]!) hp
  have h2 : q 2=11 := by
    simpa [q] using congrArg (fun w : List Nat => w[2]!) hp
  have h3 : q 3=9 := by
    simpa [q] using congrArg (fun w : List Nat => w[3]!) hp
  have h4 : q 4=7 := by
    simpa [q] using congrArg (fun w : List Nat => w[4]!) hp
  have h5 : q 5=2 := by
    simpa [q] using congrArg (fun w : List Nat => w[5]!) hp
  have h7 : q 7=2 := by
    have hs := columnSum_symmetric d 13 7 (by decide)
    change q 7=q 5 at hs
    exact hs.trans h5
  have hb : q 6≤18 := columnSum_bounded d 13 hd.2.1 6 (by decide)
  have hc6 : carry q 6=0 := by
    simp [carry,h0,h1,h2,h3,h4,h5]
  have hc7 : carry q 7=q 6/10 := by
    change (q 6+carry q 6)/10=q 6/10
    rw [hc6,Nat.add_zero]
  have hraw :
      nextColumns q 13 6=q 6%10+(2+q 6/10)%10 := by
    have hs : nextColumns q 13 6=columnSum (extended q 13) 14 6 := by
      have hqg : carry q 13 = 1 := hg
      simp only [nextColumns,hqg,Nat.one_ne_zero,if_false]
    rw [hs]
    change (q 6+carry q 6)%10+(q 7+carry q 7)%10=_
    rw [hc6,hc7,h7,Nat.add_zero]
  have hquot : q 6/10≤1 := by omega
  have hmod : (2+q 6/10)%10=2+q 6/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hsmall : nextColumns q 13 6≤11 := by
    rw [hraw,hmod]
    omega
  have hn : Canonical (step n) (extended q 13) 14 :=
    canonical_next_overflow n d 13 hd hg
  have hx : ∀ i : Nat, i<14 → e i=extended q 13 i :=
    value_injective e (extended q 13) 14 he.2.1 hn.2.1
      (he.2.2.2.trans hn.2.2.2.symm)
  have hnumeric : columnSum e 14 6=nextColumns q 13 6 := by
    have hx6 := hx 6 (by decide)
    have hx7 := hx 7 (by decide)
    have hqg : carry q 13 = 1 := hg
    simp only [nextColumns,hqg,Nat.one_ne_zero,if_false]
    change e 6+e 7=extended q 13 6+extended q 13 7
    rw [hx6,hx7]
  rw [hnumeric]
  exact hsmall

#print axioms numeric_growth_middle_le_eleven
end P196.Direct196Nongrowth.QIncomingWidth13GrowthBound
