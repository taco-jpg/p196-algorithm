import P196Research13.BMiddleActual
import P196.X07WideBMiddleFour

/-!
The four-digit wide-B middle is bound to the supplied canonical predecessor
and successor. The middle keeps its full padded width. Only accepted actual
carry intervals, canonical uniqueness, and final-palindrome interfaces are
used; no independent middle numeral or ordinary orbit is selected.
-/

namespace X07WideBMiddleFourActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow P196Research13.BMiddleActual

set_option autoImplicit false
set_option Elab.async false

private theorem supplied_middle_four_contract
    (t m : Nat) (d e : Nat → Nat) (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2*(m+4)+4))
    (he : Canonical (orbit 196 (t-1)) e (2*(m+4)+4))
    (hce : carry (columnSum e (2*(m+4)+4)) (2*(m+4)+4) = 0)
    (h : MiddleHistory t m 4 d) :
    let L := 2*(m+4)+4
    let r := m+4
    let P := columnSum e L
    let p := fun i => P (r+i)
    carry P r = 0 ∧ carry P (r+4) = 0 ∧ carry p 4 = 0 ∧
      ∀ i, i < 4 → output p i = d (r+i) := by
  let L := 2*(m+4)+4
  let r := m+4
  let P := columnSum e L
  let p := fun i => P (r+i)
  change carry P r = 0 ∧ carry P (r+4) = 0 ∧ carry p 4 = 0 ∧
    ∀ i, i < 4 → output p i = d (r+i)
  have hcanonical : Canonical (orbit 196 (t-1)) h.source L :=
    h.canonical_source
  have hagree := (SevenColumnKernel.PalindromeBridge.canonical_unique
    hcanonical he).2
  have hcolumns : ∀ i, i < L → columnSum h.source L i = P i := by
    intro i hi
    change h.source i + h.source (L-1-i) = e i + e (L-1-i)
    rw [hagree i hi, hagree (L-1-i) (by omega)]
  have hcarries := carry_congr_upto (columnSum h.source L) P L hcolumns
  have hleft : carry P r = 0 :=
    (hcarries r (by dsimp [L, r]; omega)).symm.trans h.left_boundary
  have hright : carry P (r+4) = 0 :=
    (hcarries (r+4) (by dsimp [L, r]; omega)).symm.trans h.right_boundary
  have hcore : carry p 4 = 0 := by
    have hi : carry p 4 = carry P (r+4) := by
      simpa only [hleft, IncomingCarry.carryIn_zero_eq_carry] using
        IncomingCarry.carryIn_actual_interval P r 4
    exact hi.trans hright
  have hnext := canonical_next_no_overflow (orbit 196 (t-1)) e L he hce
  change Canonical (orbit 196 (t-1+1)) (output P) L at hnext
  rw [show t-1+1=t by omega] at hnext
  have hdigits := (SevenColumnKernel.PalindromeBridge.canonical_unique
    hnext hcan).2
  refine ⟨hleft, hright, hcore, ?_⟩
  intro i hi
  have ho : output p i = output P (r+i) := by
    simpa only [hleft, IncomingCarry.outputIn_zero_eq_output] using
      IncomingCarry.outputIn_actual_interval P r i
  exact ho.trans (hdigits (r+i) (by dsimp [L, r]; omega))

private theorem target_middle_four_contract
    (t m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d (2*(m+4)+4))
    (hov : carry (columnSum d (2*(m+4)+4)) (2*(m+4)+4) = 1)
    (hp : wordPrefix (columnSum d (2*(m+4)+4)) (m+4) =
      ZeroGapB.target m 11)
    (hpal : Palindrome (orbit 196 (t+1))) :
    let L := 2*(m+4)+4
    let r := m+4
    let Q := columnSum d L
    let q := fun i => Q (r+i)
    let c := IncomingCarry.carryIn q 1
    let y := IncomingCarry.outputIn q 1
    carry Q r = 1 ∧
      (∀ i, c i = carry Q (r+i)) ∧
      (∀ i, y i = output Q (r+i)) ∧
      y 0 = 1+c 4 ∧ y 1 = y 3 := by
  let L := 2*(m+4)+4
  let r := m+4
  let Q := columnSum d L
  let q := fun i => Q (r+i)
  let c := IncomingCarry.carryIn q 1
  let y := IncomingCarry.outputIn q 1
  change carry Q r = 1 ∧
    (∀ i, c i = carry Q (r+i)) ∧
    (∀ i, y i = output Q (r+i)) ∧
    y 0 = 1+c 4 ∧ y 1 = y 3
  have hQb : ∀ i, i < L → Q i ≤ 18 := columnSum_bounded d L hcan.2.1
  have hlast0 : Q (m+3) = 11 :=
    (ZeroGapBWhole.prefix_value Q r (ZeroGapB.target m 11) hp (m+3)
      (by dsimp [r]; omega)).trans
        (P196Research13.BDeltaOneFullWord.target_last m)
  have hlast : Q (r-1) = 11 := by
    rw [show r-1=m+3 by dsimp [r]]
    exact hlast0
  have hcprev := carry_bounded Q L hQb (r-1) (by dsimp [L, r]; omega)
  have hin : carry Q r = 1 := by
    calc
      carry Q r = carry Q ((r-1)+1) :=
        congrArg (carry Q) (by dsimp [r])
      _ = (Q (r-1)+carry Q (r-1))/10 := rfl
      _ = 1 := by rw [hlast]; omega
  have hec (i : Nat) : c i = carry Q (r+i) := by
    simpa only [hin] using IncomingCarry.carryIn_actual_interval Q r i
  have heout (i : Nat) : y i = output Q (r+i) := by
    simpa only [hin] using IncomingCarry.outputIn_actual_interval Q r i
  have hpstep : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  have hpattern := (step_palindrome_iff_overflow d L hcan.1 hcan.2.1
    hcan.2.2.1 hov).mp hpstep
  have hsym := ((overflow_palindrome_iff d L hcan.1 hcan.2.1).mpr hpattern).2.2
  have hright : Q (r+4) = 11 := by
    have hs := columnSum_symmetric d L (r+4) (by dsimp [L, r]; omega)
    change Q (r+4) = Q (L-1-(r+4)) at hs
    rw [show L-1-(r+4)=r-1 by dsimp [L, r]; omega] at hs
    exact hs.trans hlast
  have hc4 : c 4 ≤ 1 := by
    rw [hec 4]
    exact carry_bounded Q L hQb (r+4) (by dsimp [L, r]; omega)
  have hpal0 : y 0 = 1+c 4 := by
    calc
      y 0 = output Q r := by simpa only [Nat.add_zero] using heout 0
      _ = output Q (L-r) :=
        hsym r (by dsimp [r]; omega) (by dsimp [L, r]; omega)
      _ = output Q (r+4) :=
        congrArg (output Q) (by dsimp [L, r]; omega)
      _ = 1+c 4 := by
        change (Q (r+4)+carry Q (r+4))%10=1+c 4
        rw [hright, ← hec 4]
        omega
  have hpal1 : y 1 = y 3 := by
    calc
      y 1 = output Q (r+1) := heout 1
      _ = output Q (L-(r+1)) :=
        hsym (r+1) (by omega) (by dsimp [L, r]; omega)
      _ = output Q (r+3) :=
        congrArg (output Q) (by dsimp [L, r]; omega)
      _ = y 3 := (heout 3).symm
  exact ⟨hin, hec, heout, hpal0, hpal1⟩

/-- The explicit four-digit case of the original full wide-B tuple.
The conclusion classifies the middle of the SAME supplied predecessor e. -/
theorem actual_four_middle_word_cases
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (_hm : 4 ≤ m)
    (_hml : m+4 ≤ L) (_hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hov : carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hce : carry (columnSum e L) L = 0)
    (_hsource : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∨
      wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [5,15,15,5] := by
  subst L
  obtain ⟨history⟩ := actual_B_middle_contract t m 4 d
    (by omega) (by decide) hcan hp
  have hsource := supplied_middle_four_contract t m d e (by omega)
    hcan he hce history
  have htarget := target_middle_four_contract t m d hcan hov hp hpal
  let L := 2*(m+4)+4
  let r := m+4
  let P := columnSum e L
  let p := fun i => P (r+i)
  let Q := columnSum d L
  let q := fun i => Q (r+i)
  let x := output p
  let c := IncomingCarry.carryIn q 1
  let y := IncomingCarry.outputIn q 1
  change wordPrefix p 4 = [0,0,0,0] ∨ wordPrefix p 4 = [5,15,15,5]
  have hpcarry : carry p 4 = 0 := hsource.2.2.1
  have hxd : ∀ i, i < 4 → x i = d (r+i) := hsource.2.2.2
  have hypal0 : y 0 = 1+c 4 := htarget.2.2.2.1
  have hypal1 : y 1 = y 3 := htarget.2.2.2.2
  have hpb (i : Nat) (hi : i < 4) : p i ≤ 18 :=
    columnSum_bounded e L he.2.1 (r+i) (by dsimp [L, r]; omega)
  have hxb (i : Nat) : x i ≤ 9 := output_bounded p i
  have hyb (i : Nat) : y i ≤ 9 := by
    calc
      y i = output Q (r+i) := htarget.2.2.1 i
      _ ≤ 9 := output_bounded Q (r+i)
  have hp21 : p 2 = p 1 := by
    simpa only [show L-1-(r+2)=r+1 by dsimp [L, r]; omega] using
      columnSum_symmetric e L (r+2) (by dsimp [L, r]; omega)
  have hp30 : p 3 = p 0 := by
    simpa only [show L-1-(r+3)=r by dsimp [L, r]; omega] using
      columnSum_symmetric e L (r+3) (by dsimp [L, r]; omega)
  have hq21 : q 2 = q 1 := by
    simpa only [show L-1-(r+2)=r+1 by dsimp [L, r]; omega] using
      columnSum_symmetric d L (r+2) (by dsimp [L, r]; omega)
  have hq30 : q 3 = q 0 := by
    simpa only [show L-1-(r+3)=r by dsimp [L, r]; omega] using
      columnSum_symmetric d L (r+3) (by dsimp [L, r]; omega)
  have hA : q 0 = x 0+x 3 := by
    change d r+d (L-1-r)=x 0+x 3
    rw [show L-1-r=r+3 by dsimp [L, r]; omega,
      ← hxd 0 (by decide), ← hxd 3 (by decide)]
  have hB : q 1 = x 1+x 2 := by
    change d (r+1)+d (L-1-(r+1))=x 1+x 2
    rw [show L-1-(r+1)=r+2 by dsimp [L, r]; omega,
      ← hxd 1 (by decide), ← hxd 2 (by decide)]
  have h0 : p 0 = x 0+10*carry p 1 := (column_equation p 0).symm
  have h1 : p 1+carry p 1 = x 1+10*carry p 2 :=
    (column_equation p 1).symm
  have h2 : p 1+carry p 2 = x 2+10*carry p 3 := by
    have h := (column_equation p 2).symm
    rw [hp21] at h
    exact h
  have h3 : p 0+carry p 3 = x 3 := by
    have h := (column_equation p 3).symm
    rw [hp30, hpcarry] at h
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hg (i : Nat) : y i+10*c (i+1) = q i+c i :=
    Nat.mod_add_div (q i+c i) 10
  have g0 : q 0+1 = y 0+10*c 1 := (hg 0).symm
  have g1 : q 1+c 1 = y 1+10*c 2 := (hg 1).symm
  have g2 : q 1+c 2 = y 2+10*c 3 := by
    have h := (hg 2).symm
    rw [hq21] at h
    exact h
  have g3 : q 0+c 3 = y 3+10*c 4 := by
    have h := (hg 3).symm
    rw [hq30] at h
    exact h
  have hcases := X07WideBMiddleFour.four_digit_middle_cases
    (p 0) (p 1) (x 0) (x 1) (x 2) (x 3)
    (carry p 1) (carry p 2) (carry p 3) (q 0) (q 1)
    (y 0) (y 1) (y 2) (y 3) (c 1) (c 2) (c 3) (c 4)
    (hpb 0 (by decide)) (hpb 1 (by decide))
    (hxb 0) (hxb 1) (hxb 2) (hxb 3)
    (hyb 0) (hyb 1) (hyb 2) (hyb 3)
    h0 h1 h2 h3 hA hB g0 g1 g2 g3 hypal0 hypal1
  rcases hcases with hz | hn
  · left
    rw [wordPrefix_eq_range_map]
    change [p 0,p 1,p 2,p 3]=[0,0,0,0]
    rw [hp21, hp30, hz.1, hz.2.1]
  · right
    rw [wordPrefix_eq_range_map]
    change [p 0,p 1,p 2,p 3]=[5,15,15,5]
    rw [hp21, hp30, hn.1, hn.2.1]

end X07WideBMiddleFourActual

#print axioms X07WideBMiddleFourActual.actual_four_middle_word_cases
