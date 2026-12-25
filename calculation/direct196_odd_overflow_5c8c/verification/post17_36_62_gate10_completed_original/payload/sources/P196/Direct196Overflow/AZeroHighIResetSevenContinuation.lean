import P196.Direct196Overflow.AZeroHighIResetNext

/-!
The G7 alternative retains an I14 upper branch. Two other upper
branches lead to PostSeven and fail at the next binary-D column.
Every original state and coefficient tuple remains shared.
-/
namespace Direct196Overflow.AZeroHighIResetSevenContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroBalanceZeroNext
open Direct196Overflow.AZeroLowHUpperFour
open Direct196Overflow.AZeroHighIResetNext
set_option autoImplicit false
set_option Elab.async false

private def SevenSuccessor (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).delay.toNat+1 = 7+(s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).delay.toNat = 4+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 1)

private def PostSeven (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ 4 ≤ (s 1).delay.toNat ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low ≤ 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low ≤ 1 ∧
    (s 6).delay.toNat+(s 6).low = (s 6).high) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).delay.toNat = 4+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 1 ∧ (s 9).high = 0)

private theorem upper_small_L
    (l k j i h bl bk bj bi il : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_il : il ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+il)%10+(i+bi)%10 = h)
    (_hh : h ≤ 13) : l ≤ 3 := by
  have hi16 : i ≤ 16 := by
    by_cases hi : i ≤ 16
    · exact hi
    · have d1 : (i+il)/10 = 1 := by omega
      have d2 : (i+bi)/10 = 1 := by omega
      have r1 := Nat.mod_add_div (i+il) 10
      have r2 := Nat.mod_add_div (i+bi) 10
      rw [d1] at r1
      rw [d2] at r2
      omega
  have hj17 : j ≤ 17 := by
    by_cases hj : j ≤ 17
    · exact hj
    · have j18 : j = 18 := by omega
      have d2 : (j+bj)/10 = 1 := by omega
      have r2 := Nat.mod_add_div (j+bj) 10
      rw [d2] at r2
      rw [j18] at r2
      simp only [j18,Nat.reduceAdd,Nat.reduceMod] at ej
      omega
  have kl : k < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl,Nat.mod_eq_of_lt klb] at ek
  have k8 : k ≤ 8 := by omega
  have ln9 : l ≠ 9 := by
    intro hl9
    have bl0 : bl = 0 := by omega
    simp only [hl9,bl0,Nat.reduceAdd,Nat.reduceMod] at el
    omega
  have ll1 : l+1 < 10 := by omega
  have llb : l+bl < 10 := by omega
  rw [Nat.mod_eq_of_lt ll1,Nat.mod_eq_of_lt llb] at el
  omega

private theorem post_seven_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : PostSeven s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨pg,pd,l,k,j,i,h,g,f,e⟩
  have be := (ht 9 (by decide) (by decide)).2.2.1
  have qe := (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2
  have ee : (a 9+1)%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1]
      using he 9 (by decide) (by decide)
  have en9 : a 9 ≠ 9 := by
    intro he9
    have eb0 : (t 9).high = 0 := by omega
    simp only [he9,eb0,Nat.reduceAdd,Nat.reduceMod] at ee
    rcases hb with hb0 | hb11 <;> omega
  have el1 : a 9+1 < 10 := by omega
  have elb : a 9+(t 9).high < 10 := by omega
  rw [Nat.mod_eq_of_lt el1,Nat.mod_eq_of_lt elb] at ee
  have e5 : a 9 = 5 := by rcases hb with hb0 | hb11 <;> omega
  have fbal : (s 8).delay.toNat+(s 8).low = 5+(s 8).high := by
    rw [f.2.1,f.2.2]
    omega
  have ef : (a 8+(s 8).low)%10+(s 8).delay.toNat = 5 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,e5]
      using he 8 (by decide) (by decide)
  have fn := bounded_output_balance
    (a 8) (t 8).high (s 8).low (s 8).high (s 8).delay.toNat 5 5
    (ht 8 (by decide) (by decide)).1
    (ht 8 (by decide) (by decide)).2.2.1
    (by simpa only [f.2.1] using Nat.le_refl 1)
    (ht 8 (by decide) (by decide)).2.2.2.1 fbal ef
    (by decide) (by decide)
  have fi : a 8 = 9*(s 8).high := by
    have hm := Nat.mod_add_div (a 8+(s 8).low) 10
    rw [fn.1] at hm
    omega
  have fh : (s 8).high ≤ 1 := by
    have qa := (ht 8 (by decide) (by decide)).1
    have qb := (ht 8 (by decide) (by decide)).2.2.1
    have qq := (ht 8 (by decide) (by decide)).2.2.2.1
    omega
  have fc : a 8 = 0 ∨ a 8 = 9 := by omega
  have bg := (ht 7 (by decide) (by decide)).2.2.1
  have qg := (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have gl : a 7 < 10 := by omega
  have glb : a 7+(t 7).high < 10 := by omega
  rw [Nat.mod_eq_of_lt gl,Nat.mod_eq_of_lt glb] at eg
  have gc : a 7 = 0 ∨ a 7 = 4 := by rcases fc with f0 | f9 <;> omega
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false]
      using he 6 (by decide) (by decide)
  have hn := bounded_output_balance
    (a 6) (t 6).high (s 6).low (s 6).high (s 6).delay.toNat 0 (a 7)
    (ht 6 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).2.2.1 h.2.1
    (ht 6 (by decide) (by decide)).2.2.2.1
    (by simpa only [Nat.zero_add] using h.2.2) eh
    (by omega) (by omega)
  have hi : a 6 = a 7+9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+(s 6).low) 10
    rw [hn.1] at hm
    have hb0 := h.2.2
    omega
  have hh : (s 6).high ≤ 1 := by
    have qa := (ht 6 (by decide) (by decide)).1
    have qb := (ht 6 (by decide) (by decide)).2.2.1
    have qq := (ht 6 (by decide) (by decide)).2.2.2.1
    omega
  have h13 : a 6 ≤ 13 := by omega
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2]
      using he 4 (by decide) (by decide)
  have ei : (a 5+(s 5).low)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true]
      using he 5 (by decide) (by decide)
  have small := upper_small_L (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high (s 5).low
    (ht 2 (by decide) (by decide)).1 (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1 (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 i.2
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    el ek ej ei h13
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  omega

def SevenRetained (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 7+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).high = 1 ∧ (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧
    (s 8).delay.toNat = 4+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 1 ∧ (s 9).high = 0)

private theorem seven_upper_numbers
    (l k j i h bl bk bj bi : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_ql : (l+bl)/10 = 1) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : i%10+(i+bi)%10 = h)
    (hc : h = 0 ∨ h = 9) :
    l = 13 ∧ bk = 0 ∧
      ((k = 7 ∧ j = 14 ∧ bl = 0) ∨
       (h = 9 ∧ i = 14 ∧ j = 16 ∧ k = 8 ∧ bl = 1 ∧ bj = 1 ∧ bi = 1)) := by
  have iv : (h = 0 ∧ i = 10 ∧ bi = 0) ∨
      (h = 9 ∧ i = 9 ∧ bi = 1) ∨ (h = 9 ∧ i = 14 ∧ bi = 1) := by
    by_cases hi9 : i = 9
    · have bi1 : bi = 1 := by omega
      simp only [hi9,bi1,Nat.reduceAdd,Nat.reduceMod] at ei
      exact Or.inr (Or.inl ⟨by omega,hi9,bi1⟩)
    · have id : i/10 = 1 := by omega
      have ir1 := Nat.mod_add_div i 10
      have ir2 := Nat.mod_add_div (i+bi) 10
      rw [id] at ir1
      rw [_qi] at ir2
      rcases hc with h0 | h9
      · exact Or.inl ⟨h0,by omega,by omega⟩
      · exact Or.inr (Or.inr ⟨h9,by omega,by omega⟩)
  have jd : (j+1)/10 = 1 := by omega
  have jr1 := Nat.mod_add_div (j+1) 10
  have jr2 := Nat.mod_add_div (j+bj) 10
  rw [jd] at jr1
  rw [_qj] at jr2
  have kl : k < 10 := by omega
  have klb : k+bk < 10 := by omega
  rw [Nat.mod_eq_of_lt kl,Nat.mod_eq_of_lt klb] at ek
  have ld : (l+1)/10 = 1 := by omega
  have lr1 := Nat.mod_add_div (l+1) 10
  have lr2 := Nat.mod_add_div (l+bl) 10
  rw [ld] at lr1
  rw [_ql] at lr2
  rcases iv with hi | hi | hi
  · exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega,by omega⟩⟩
  · exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega,by omega⟩⟩
  · exact ⟨by omega,by omega,Or.inr
      ⟨hi.1,hi.2.1,by omega,by omega,by omega,by omega,hi.2.2⟩⟩

private theorem seven_successor_next_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : SevenSuccessor s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 1 = 7+9*(s 1).high ∧ a 2 = 13 ∧ a 7 = 7 ∧
    a 8 = 14 ∧ a 9 = 10 ∧ a 10 = 0 ∧
    (PostSeven t ∨ (a 3 = 8 ∧ a 4 = 16 ∧ a 5 = 14 ∧ a 6 = 9 ∧
      SevenRetained t)) := by
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have fh : (s 8).high ≤ 1 := by
    have qa := (ht 8 (by decide) (by decide)).1
    have qb := (ht 8 (by decide) (by decide)).2.2.1
    have qq := (ht 8 (by decide) (by decide)).2.2.2.1
    omega
  have ef : (a 8+1)%10+(s 8).delay.toNat = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1]
      using he 8 (by decide) (by decide)
  have emax : a 9 ≤ 14 := by
    have hm := Nat.mod_lt (a 8+1) (by decide : 0 < 10)
    have fd := f.2.2
    omega
  have be := (ht 9 (by decide) (by decide)).2.2.1
  have qe := (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2
  have ee : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 9 (by decide) (by decide)
  have en9 : a 9 ≠ 9 := by
    intro he9
    have eb1 : (t 9).high = 1 := by omega
    simp only [he9,eb1,Nat.reduceAdd,Nat.reduceMod] at ee
    rcases hb with hb0 | hb11 <;> omega
  have ed : a 9/10 = 1 := by omega
  have er1 := Nat.mod_add_div (a 9) 10
  have er2 := Nat.mod_add_div (a 9+(t 9).high) 10
  rw [ed] at er1
  rw [qe] at er2
  have e10 : a 9 = 10 := by rcases hb with hb0 | hb11 <;> omega
  have be0 : (t 9).high = 0 := by omega
  have d0 : a 10 = 0 := by omega
  have fbal : (s 8).delay.toNat+(s 8).low = 5+(s 8).high := by
    rw [f.2.1,f.2.2]
    omega
  have fn := bounded_output_balance
    (a 8) (t 8).high (s 8).low (s 8).high (s 8).delay.toNat 5 10
    (ht 8 (by decide) (by decide)).1
    (ht 8 (by decide) (by decide)).2.2.1
    (by simpa only [f.2.1] using Nat.le_refl 1)
    (ht 8 (by decide) (by decide)).2.2.2.1 fbal
    (by simpa only [f.2.1,e10] using ef) (by decide) (by decide)
  have fi : a 8 = 5+9*(s 8).high := by
    have hm := Nat.mod_add_div (a 8+(s 8).low) 10
    rw [fn.1] at hm
    rw [e10] at ef
    omega
  have fc : a 8 = 5 ∨ a 8 = 14 := by omega
  have bg := (ht 7 (by decide) (by decide)).2.2.1
  have qg := (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2
  have eg : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero]
      using he 7 (by decide) (by decide)
  have gl : a 7 < 10 := by omega
  have glb : a 7+(t 7).high < 10 := by omega
  rw [Nat.mod_eq_of_lt gl,Nat.mod_eq_of_lt glb] at eg
  have gc : a 7 = 2 ∨ a 7 = 7 := by rcases fc with f5 | f14 <;> omega
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false]
      using he 6 (by decide) (by decide)
  have g7 : a 7 = 7 := by have hd := h.2.2; omega
  have bg0 : (t 7).high = 0 := by omega
  have f14 : a 8 = 14 := by omega
  have hbal : (s 6).delay.toNat+(s 6).low = 7+(s 6).high := by
    simpa only [h.2.1] using h.2.2
  have hn := bounded_output_balance
    (a 6) (t 6).high (s 6).low (s 6).high (s 6).delay.toNat 7 7
    (ht 6 (by decide) (by decide)).1
    (ht 6 (by decide) (by decide)).2.2.1
    (by simpa only [h.2.1] using Nat.le_refl 1)
    (ht 6 (by decide) (by decide)).2.2.2.1 hbal
    (by simpa only [g7] using eh) (by decide) (by decide)
  have hi : a 6 = 9*(s 6).high := by
    have hm := Nat.mod_add_div (a 6+(s 6).low) 10
    rw [hn.1] at hm
    rw [g7] at eh
    omega
  have hh : (s 6).high ≤ 1 := by
    have qa := (ht 6 (by decide) (by decide)).1
    have qb := (ht 6 (by decide) (by decide)).2.2.1
    have qq := (ht 6 (by decide) (by decide)).2.2.2.1
    omega
  have hc : a 6 = 0 ∨ a 6 = 9 := by omega
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1]
      using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1]
      using he 4 (by decide) (by decide)
  have ei : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero]
      using he 5 (by decide) (by decide)
  have vals := seven_upper_numbers (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).1 (ht 3 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1 (ht 5 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei hc
  obtain ⟨l13,bk0,arms⟩ := vals
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow := by
    intro r hr hrl
    have hx := congrArg State.overflow (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, 1 ≤ r → r < 10 → (t r).low = (a r+(s r).low)/10 := by
    intro r hr hrl
    have hx := congrArg State.low (ht r hr hrl).2.2.2.2
    simpa only [nextState] using hx
  have nd : ∀ r, 1 ≤ r → r < 10 → (s r).overflow = 1 →
      (t r).delay.toNat = (a r+(t r).high)%10 := by
    intro r hr hrl hg
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht r hr hrl).2.2.2.2
    simpa [nextState,hg] using hx
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = 13 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,l13]
      using he 1 (by decide) (by decide)
  have pn := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 6 13
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1 pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb ep
    (by decide) (by decide)
  have pi : a 1 = 7+9*(s 1).high := by
    have hm := Nat.mod_add_div (a 1+(s 1).low) 10
    rw [pn.1] at hm
    omega
  have pnlow : (t 1).low = (s 1).high :=
    (nl 1 (by decide) (by decide)).trans pn.1
  have pnb : (t 1).delay.toNat+(t 1).low = 7+(t 1).high := by
    have hx := pn.2
    rw [← nd 1 (by decide) (by decide) pg,
      ← nl 1 (by decide) (by decide)] at hx
    omega
  have pnext : (t 1).overflow = 1 ∧ (t 1).low ≤ 1 ∧
      (t 1).high ≤ 1 ∧ (t 1).delay.toNat+(t 1).low = 7+(t 1).high :=
    ⟨(no 1 (by decide) (by decide)).trans pg,by omega,
      (ht 1 (by decide) (by decide)).2.2.1,pnb⟩
  have pdelay : 4 ≤ (t 1).delay.toNat := by have hpl := pnext.2.1; omega
  have hnlow : (t 6).low = (s 6).high :=
    (nl 6 (by decide) (by decide)).trans hn.1
  have hnb : (t 6).delay.toNat+(t 6).low = (t 6).high := by
    have hx := hn.2
    rw [← nd 6 (by decide) (by decide) h.1,
      ← nl 6 (by decide) (by decide)] at hx
    omega
  have hnext : (t 6).overflow = 1 ∧ (t 6).low ≤ 1 ∧
      (t 6).delay.toNat+(t 6).low = (t 6).high :=
    ⟨(no 6 (by decide) (by decide)).trans h.1,by omega,hnb⟩
  have gnext : (t 7).overflow = 0 ∧ (t 7).low = 0 ∧ (t 7).high = 0 := by
    refine ⟨(no 7 (by decide) (by decide)).trans g.1,?_,bg0⟩
    simpa only [g7,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 7 (by decide) (by decide)
  have fnext : (t 8).overflow = 1 ∧ (t 8).low = 1 ∧
      (t 8).delay.toNat = 4+(t 8).high := by
    refine ⟨(no 8 (by decide) (by decide)).trans f.1,?_,?_⟩
    · simpa only [f14,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 8 (by decide) (by decide)
    · have hx := nd 8 (by decide) (by decide) f.1
      have bb := (ht 8 (by decide) (by decide)).2.2.1
      rw [f14] at hx
      omega
  have enext : (t 9).overflow = 0 ∧ (t 9).low = 1 ∧ (t 9).high = 0 := by
    refine ⟨(no 9 (by decide) (by decide)).trans e.1,?_,be0⟩
    simpa only [e10,e.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 9 (by decide) (by decide)
  have lnextlow : (t 2).low = 1 := by
    simpa only [l13,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 2 (by decide) (by decide)
  have ilow : (t 5).low ≤ 1 := by
    have qa := (ht 5 (by decide) (by decide)).1
    have hx := nl 5 (by decide) (by decide)
    rw [i.2.1] at hx
    omega
  refine ⟨pi,l13,g7,f14,e10,d0,?_⟩
  rcases arms with ⟨k7,j14,bl0⟩ | ⟨h9,i14,j16,k8,bl1,bj1,bi1⟩
  · apply Or.inl
    refine ⟨pnext.1,pdelay,
      ⟨(no 2 (by decide) (by decide)).trans l.1,lnextlow,bl0⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,ilow⟩,
      hnext,gnext,fnext,enext⟩
    · simpa only [k7,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j14,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
  · apply Or.inr
    have hnl1 : (t 6).low = 1 := by
      simpa only [h9,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 6 (by decide) (by decide)
    have hnh : (t 6).high ≤ 1 := (ht 6 (by decide) (by decide)).2.2.1
    have hfull : (t 6).overflow = 1 ∧ (t 6).low = 1 ∧
        (t 6).high = 1 ∧ (t 6).delay.toNat = 0 :=
      ⟨hnext.1,hnl1,by omega,by omega⟩
    refine ⟨k8,j16,i14,h9,pnext.1,pnext.2.1,pnext.2.2.1,pnext.2.2.2,
      ⟨(no 2 (by decide) (by decide)).trans l.1,lnextlow,bl1⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk0⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj1⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi1⟩,
      hfull,gnext,fnext,enext⟩
    · simpa only [k8,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [j16,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [i14,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)

theorem high_I_reset_seven_three_column_continuation :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, 1 ≤ r → r < 10 →
      emit (u r) (c r) (v r).high = c (r+1))
    (_hp : HighIReset s) (_hg : a 7 = 7)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11)
    (_hbm : c 10 = 0 ∨ c 10 = 11),
    b 1 = 7+9*(t 1).high ∧ b 2 = 13 ∧ b 3 = 8 ∧ b 4 = 16 ∧
    b 5 = 14 ∧ b 6 = 9 ∧ b 7 = 7 ∧ b 8 = 14 ∧ b 9 = 10 ∧
    b 10 = 0 ∧ SevenRetained u := by
  intro s t u v a b c ht he htn hen htm hem hp hg hb hbn hbm
  have sh : (s 6).high = 1 := by
    rcases hp with ⟨_,_,_,_,_,_,_,_,h,_,_,_⟩
    exact h.2.2.1
  obtain ⟨_pi,_li,_ki,_ji,pt,lt,kt,z,arms⟩ :=
    high_I_reset_binary_next_cases s t a ht he hp hb
  rcases arms with ⟨_i6,_h13,g4,_j4,_i4⟩ | ⟨_i7,_h16,_g7,j7,i7⟩
  · omega
  · obtain ⟨ptg,_ptlo,ptl,pth,ptb⟩ := pt
    obtain ⟨_hin,hnext,zcases⟩ := z
    obtain ⟨htg,htlo,_htl,_hth,htb⟩ := hnext
    have hl1 : (t 6).low = 1 := htlo.trans sh
    have hbal : (t 6).delay.toNat+1 = 7+(t 6).high := by
      have hx : (t 6).delay.toNat+(t 6).low = a 7+(t 6).high := htb
      simpa only [hl1,hg] using hx
    rcases zcases with four | seven
    · have g4 : a 7 = 4 := four.1
      omega
    · obtain ⟨_g,_f,_e,_d,gn,fn,en⟩ := seven
      have next : SevenSuccessor t :=
        ⟨ptg,ptl,pth,ptb,lt,kt,j7,i7,⟨htg,hl1,hbal⟩,gn,fn,en⟩
      obtain ⟨bp,bl,bg,bf,be,bd,bcases⟩ :=
        seven_successor_next_cases t u b htn hen next hbn
      rcases bcases with bad | good
      · exact (post_seven_binary_impossible u v c htm hem bad hbm).elim
      · obtain ⟨bk,bj,bi,bh,ports⟩ := good
        exact ⟨bp,bl,bk,bj,bi,bh,bg,bf,be,bd,ports⟩

theorem physical_high_I_reset_seven_continuation :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hg : q 7 j = 7)
    (_hb : ∀ k, k < 3 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11),
    q 1 (j+1) = 7+9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 13 ∧ q 3 (j+1) = 8 ∧ q 4 (j+1) = 16 ∧
    q 5 (j+1) = 14 ∧ q 6 (j+1) = 9 ∧ q 7 (j+1) = 7 ∧
    q 8 (j+1) = 14 ∧ q 9 (j+1) = 10 ∧ q 10 (j+1) = 0 ∧
    SevenRetained (fun r => actualState (W r) (q r) (j+2)) := by
  intro W q j ha hcols hfit hp hg hb
  have fits : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 11 → j+k < W r := by
    intro k hk r hr hrl
    have hx := hfit r hr hrl
    omega
  have th : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))) := by
    intro k hk r hr hrl
    simpa only [Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+k)
        (fits k hk r hr (by omega))
  have eh : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))).high = q (r+1) (j+k) := by
    intro k hk r hr hrl
    have hx := (actual_emit_full (W r) (q r) (ha r (by omega)) (j+k)
      (fits k hk r hr (by omega))).trans
        (hcols r hrl (j+k) (fits k hk (r+1) (by omega) (by omega))).symm
    simpa only [Nat.add_assoc] using hx
  simpa only [Nat.add_zero,Nat.reduceAdd] using
    high_I_reset_seven_three_column_continuation
      (fun r => actualState (W r) (q r) (j+0))
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => actualState (W r) (q r) (j+3))
      (fun r => q r (j+0)) (fun r => q r (j+1)) (fun r => q r (j+2))
      (th 0 (by decide)) (eh 0 (by decide))
      (th 1 (by decide)) (eh 1 (by decide))
      (th 2 (by decide)) (eh 2 (by decide))
      hp hg (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))

#print axioms high_I_reset_seven_three_column_continuation
#print axioms physical_high_I_reset_seven_continuation
end Direct196Overflow.AZeroHighIResetSevenContinuation
