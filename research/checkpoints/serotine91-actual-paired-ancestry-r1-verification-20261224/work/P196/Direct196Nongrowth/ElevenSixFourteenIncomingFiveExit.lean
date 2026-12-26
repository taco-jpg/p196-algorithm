import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh

/-! Exact incoming coefficient-five exit on the SAME three predecessor rows.
Both complete parent conclusions are retained. Source-only until original
strict compilation, same-object replay and full imported-type audit. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem five_exit_from_eleventh
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu10 : u 10 = 5)
    (hprevious : 10 < F ∧ e 9 = 9 ∧
    carry e 10 = 0 ∧ carry e (E-10) = 1 ∧
    ((a 9 = 14 ∧
      ((f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0) ∨
       (f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1)) ∧
      carry a 10 = 1 ∧ carry a (A-9) = 1) ∨
     (a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧
      carry f 9 = 1 ∧ carry f 10 = 1 ∧
      carry f (F-9) = 0 ∧ carry f (F-10) = 0 ∧
      carry a 10 = 0 ∧ carry a (A-9) = 0)) ∧
    9 ≤ e 10 ∧ e 10 ≤ 15 ∧
    u 10 = e 10 % 10 ∧ (u 10 ≤ 5 ∨ u 10 = 9)) :
    11 < F ∧ a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧ f 10 = 9 ∧
    a 10 = 9 ∧ e 10 = 15 ∧
    carry f 10 = 1 ∧ carry f 11 = 1 ∧
    carry f (F-10) = 0 ∧ carry f (F-11) = 0 ∧
    carry a 10 = 0 ∧ carry a 11 = 0 ∧
    carry a (A-10) = 1 ∧ carry a (A-11) = 1 ∧
    carry e 10 = 0 ∧ carry e 11 = 1 ∧
    e 11 = f 11 ∧ f 11 ≤ 9 ∧
    a 11 = (f 11+1) % 10+9 ∧
    u 11 = (e 11+1) % 10+5+carry e (E-11) ∧
    5 ≤ u 11 ∧ u 11 ≤ 14 ∧
    (9 ≤ u 11 → e 11 ≤ 8 ∧ f 11 ≤ 8 ∧
      carry e (E-11) = 0 ∧ u 11 = e 11+6 ∧ 3 ≤ e 11) := by
  obtain ⟨hF11,_he9,heLow10,heBack10,hbranches,he10lo,he10hi,hu10Rem,_hu10Cases⟩ :=
    hprevious
  have he10 : e 10 = 15 := by omega
  have aBack10Bound := carry_bounded a A ha.2.2.1 (A-10) (Nat.sub_le A 10)
  have aBack11Bound := carry_bounded a A ha.2.2.1 (A-11) (Nat.sub_le A 11)
  have aOut10Bound := output_bounded a 10
  have aToE10 := growth_identity a A 10 ha hag (by decide) (by omega)
  change nextColumns a A 10 + 10*carry a (A-9) =
    output a 10 + a 9 + carry a (A-10) at aToE10
  rw [← hae 10 (by omega)] at aToE10
  have hB : a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧
      carry f 9 = 1 ∧ carry f 10 = 1 ∧
      carry f (F-9) = 0 ∧ carry f (F-10) = 0 ∧
      carry a 10 = 0 ∧ carry a (A-9) = 0 := by
    rcases hbranches with hA | hB
    · obtain ⟨ha9,_hf9,_haLow10,haBack9⟩ := hA
      have h := aToE10
      rw [he10,ha9,haBack9] at h
      omega
    · exact hB
  obtain ⟨ha9,hf8,hf9,_hfLow9,hfLow10,hfBack9,hfBack10,haLow10,haBack9⟩ := hB
  have haOut10 : output a 10 = 9 := by omega
  have haBack10 : carry a (A-10) = 1 := by omega
  have aCol10 := column_equation a 10
  change output a 10 + 10*carry a 11 = a 10 + carry a 10 at aCol10
  have a10Bound := ha.2.2.1 10 (by omega)
  have haLow11 : carry a 11 = 0 := by omega
  have ha10 : a 10 = 9 := by omega
  have aBack10 := back_equation a A 10 ha (by omega)
  change carry a (A-10) = (a 10+carry a (A-11))/10 at aBack10
  have haBack11 : carry a (A-11) = 1 := by omega
  have fToA10 := growth_identity f F 10 hf hfg (by decide) hF11
  change nextColumns f F 10 + 10*carry f (F-9) =
    output f 10 + f 9 + carry f (F-10) at fToA10
  rw [← hfa 10 (by omega)] at fToA10
  have hfOut10 : output f 10 = 0 := by omega
  have fCol10 := column_equation f 10
  change output f 10 + 10*carry f 11 = f 10 + carry f 10 at fCol10
  have f10Bound := hf.2.2.1 10 hF11
  have hfLow11 : carry f 11 = 1 := by omega
  have hf10 : f 10 = 9 := by omega
  have fBack10 := back_equation f F 10 hf hF11
  change carry f (F-10) = (f 10+carry f (F-11))/10 at fBack10
  have hfBack11 : carry f (F-11) = 0 := by omega
  have heLow11 : carry e 11 = 1 := by
    change (e 10+carry e 10)/10 = 1
    rw [he10,heLow10]
  have hF12 : 11 < F := by
    by_cases h : 11 < F
    · exact h
    · have hF : F = 11 := by omega
      have hs := hf.2.2.2.1 10 hF11
      rw [hF] at hs
      change f 10 = f 0 at hs
      omega
  have fBack11 := back_equation f F 11 hf hF12
  change carry f (F-11) = (f 11+carry f (F-12))/10 at fBack11
  have hf11Bound : f 11 ≤ 9 := by omega
  have fOut11 : output f 11 = (f 11+1)%10 := by
    change (f 11+carry f 11)%10 = (f 11+1)%10
    rw [hfLow11]
  have fToA11 := growth_identity f F 11 hf hfg (by decide) hF12
  change nextColumns f F 11 + 10*carry f (F-10) =
    output f 11 + f 10 + carry f (F-11) at fToA11
  rw [← hfa 11 (by omega)] at fToA11
  have ha11 : a 11 = (f 11+1)%10+9 := by omega
  have aOut11 : output a 11 = a 11%10 := by
    change (a 11+carry a 11)%10 = a 11%10
    rw [haLow11,Nat.add_zero]
  have aToE11 := growth_identity a A 11 ha hag (by decide) (by omega)
  change nextColumns a A 11 + 10*carry a (A-10) =
    output a 11 + a 10 + carry a (A-11) at aToE11
  rw [← hae 11 (by omega)] at aToE11
  have he11 : e 11 = f 11 := by
    by_cases hnine : f 11 = 9
    · have ha11Nine : a 11 = 9 := by omega
      have haOut11Nine : output a 11 = 9 := by omega
      omega
    · have hf11Small : f 11 ≤ 8 := by omega
      have ha11Eq : a 11 = f 11+10 := by omega
      have haOut11Eq : output a 11 = f 11 := by omega
      omega
  have eBack11Bound := carry_bounded e E he.2.2.1 (E-11) (Nat.sub_le E 11)
  have eBack12Bound := carry_bounded e E he.2.2.1 (E-12) (Nat.sub_le E 12)
  have eBack11 := back_equation e E 11 he (by omega)
  change carry e (E-11) = (e 11+carry e (E-12))/10 at eBack11
  have eOut11 : output e 11 = (e 11+1)%10 := by
    change (e 11+carry e 11)%10 = (e 11+1)%10
    rw [heLow11]
  have eToU11 := growth_identity e E 11 he heg (by decide) (by omega)
  change nextColumns e E 11 + 10*carry e (E-10) =
    output e 11 + e 10 + carry e (E-11) at eToU11
  rw [← heu 11 (by omega)] at eToU11
  have hu11 : u 11 = (e 11+1)%10+5+carry e (E-11) := by omega
  have he11Bound : e 11 ≤ 9 := by omega
  have hRange : 5 ≤ u 11 ∧ u 11 ≤ 14 := by
    by_cases hnine : e 11 = 9
    · have hu11Eq : u 11 = 5+carry e (E-11) := by omega
      exact ⟨by omega,by omega⟩
    · have he11Small : e 11 ≤ 8 := by omega
      have heBack11Zero : carry e (E-11) = 0 := by omega
      have hu11Eq : u 11 = e 11+6 := by omega
      exact ⟨by omega,by omega⟩
  have hConditional : 9 ≤ u 11 → e 11 ≤ 8 ∧ f 11 ≤ 8 ∧
      carry e (E-11) = 0 ∧ u 11 = e 11+6 ∧ 3 ≤ e 11 := by
    intro hu11Lower
    have he11Small : e 11 ≤ 8 := by
      by_cases hnine : e 11 = 9
      · have hu11Eq : u 11 = 5+carry e (E-11) := by omega
        omega
      · omega
    have hf11Small : f 11 ≤ 8 := by omega
    have heBack11Zero : carry e (E-11) = 0 := by omega
    have hu11Eq : u 11 = e 11+6 := by omega
    exact ⟨he11Small,hf11Small,heBack11Zero,hu11Eq,by omega⟩
  exact ⟨hF12,ha9,hf8,hf9,hf10,ha10,he10,hfLow10,hfLow11,
    hfBack10,hfBack11,haLow10,haLow11,haBack10,haBack11,heLow10,
    heLow11,he11,hf11Bound,ha11,hu11,hRange.1,hRange.2,hConditional⟩

theorem physical_three_growths_five_exit
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 6 ≤ F) (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf4 : f 4 = 8 ∨ f 4 = 17) (hfdiff : f 2 ≠ f 3)
    (ha4 : a 4 = 13) (he4 : e 4 = 4) (hu5 : u 5 = 14)
    (hf0 : f 0 = 18) (hu6 : u 6 = 9)
    (hu7 : u 7 = 9)
    (hu8 : u 8 = 9)
    (hu9 : u 9 = 9) :
    (
    ((((6 < F ∧ (f 4 = 8 ∨ f 4 = 17) ∧ a 5 = 14 ∧
    (f 5 = 6 ∨ f 5 = 15) ∧ a 6 ≤ 16 ∧ e 5 = 9 ∧
    9 ≤ e 6 ∧ e 6 ≤ 13 ∧ u 6 = e 6 % 10 ∧
    (u 6 ≤ 3 ∨ u 6 = 9) ∧
    carry a 6 = 1 ∧ carry a (A-5) = 1 ∧
    carry e 6 = 0 ∧ carry e (E-5) = 1 ∧ carry e (E-6) = 1) ∧
    7 < F ∧ e 6 = 9 ∧ a 6 = 13 ∧
    (f 6 = 7 ∨ f 6 = 16) ∧
    carry e 7 = 0 ∧ carry e (E-7) = 1 ∧
    carry a 7 = 1 ∧ carry a (A-6) = 1 ∧
    6 ≤ a 7 ∧ a 7 ≤ 17 ∧
    9 ≤ e 7 ∧ e 7 ≤ 12 ∧
    u 7 = e 7 % 10 ∧ (u 7 ≤ 2 ∨ u 7 = 9)) ∧
    8 < F ∧ e 7 = 9 ∧ a 7 = 14 ∧
    (f 7 = 7 ∨ f 7 = 16) ∧
    carry e 8 = 0 ∧ carry e (E-8) = 1 ∧
    carry a 8 = 1 ∧ carry a (A-7) = 1 ∧
    6 ≤ a 8 ∧ a 8 ≤ 17 ∧
    9 ≤ e 8 ∧ e 8 ≤ 13 ∧
    u 8 = e 8 % 10 ∧ (u 8 ≤ 3 ∨ u 8 = 9)) ∧
    9 < F ∧ e 8 = 9 ∧ a 8 = 13 ∧
    (f 8 = 6 ∨ f 8 = 15) ∧
    carry e 9 = 0 ∧ carry e (E-9) = 1 ∧
    carry a 9 = 1 ∧ carry a (A-8) = 1 ∧
    5 ≤ a 9 ∧ a 9 ≤ 16 ∧
    9 ≤ e 9 ∧ e 9 ≤ 12 ∧
    u 9 = e 9 % 10 ∧ (u 9 ≤ 2 ∨ u 9 = 9)) ∧
    10 < F ∧ e 9 = 9 ∧
    carry e 10 = 0 ∧ carry e (E-10) = 1 ∧
    ((a 9 = 14 ∧
      ((f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0) ∨
       (f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1)) ∧
      carry a 10 = 1 ∧ carry a (A-9) = 1) ∨
     (a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧
      carry f 9 = 1 ∧ carry f 10 = 1 ∧
      carry f (F-9) = 0 ∧ carry f (F-10) = 0 ∧
      carry a 10 = 0 ∧ carry a (A-9) = 0)) ∧
    9 ≤ e 10 ∧ e 10 ≤ 15 ∧
    u 10 = e 10 % 10 ∧ (u 10 ≤ 5 ∨ u 10 = 9)
    ) ∧ (u 10 = 5 →
    11 < F ∧ a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧ f 10 = 9 ∧
    a 10 = 9 ∧ e 10 = 15 ∧
    carry f 10 = 1 ∧ carry f 11 = 1 ∧
    carry f (F-10) = 0 ∧ carry f (F-11) = 0 ∧
    carry a 10 = 0 ∧ carry a 11 = 0 ∧
    carry a (A-10) = 1 ∧ carry a (A-11) = 1 ∧
    carry e 10 = 0 ∧ carry e 11 = 1 ∧
    e 11 = f 11 ∧ f 11 ≤ 9 ∧
    a 11 = (f 11+1) % 10+9 ∧
    u 11 = (e 11+1) % 10+5+carry e (E-11) ∧
    5 ≤ u 11 ∧ u 11 ≤ 14 ∧
    (9 ≤ u 11 → e 11 ≤ 8 ∧ f 11 ≤ 8 ∧
      carry e (E-11) = 0 ∧ u 11 = e 11+6 ∧ 3 ≤ e 11)
    ) := by
  have hprevious := ElevenSixFourteenIncomingEleventh.physical_three_growths_eleventh
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7 hu8 hu9
  refine ⟨hprevious,?_⟩
  intro hu10
  exact five_exit_from_eleventh f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu10 hprevious.2

theorem actual196_same_predecessors_five_exit
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9)
    (hu8 : columnSum d L 8 = 9)
    (hu9 : columnSum d L 9 = 9) :
    (
    ((((L = F+3 ∧ 6 < F ∧
    (columnSum f F 4 = 8 ∨ columnSum f F 4 = 17) ∧
    columnSum a A 5 = 14 ∧
    (columnSum f F 5 = 6 ∨ columnSum f F 5 = 15) ∧
    columnSum a A 6 ≤ 16 ∧ columnSum e E 5 = 9 ∧
    9 ≤ columnSum e E 6 ∧ columnSum e E 6 ≤ 13 ∧
    columnSum d L 6 = columnSum e E 6 % 10 ∧
    (columnSum d L 6 ≤ 3 ∨ columnSum d L 6 = 9) ∧
    carry (columnSum a A) 6 = 1 ∧ carry (columnSum a A) (A-5) = 1 ∧
    carry (columnSum e E) 6 = 0 ∧ carry (columnSum e E) (E-5) = 1 ∧
    carry (columnSum e E) (E-6) = 1) ∧
    7 < F ∧ (columnSum e E) 6 = 9 ∧ (columnSum a A) 6 = 13 ∧
    ((columnSum f F) 6 = 7 ∨ (columnSum f F) 6 = 16) ∧
    carry (columnSum e E) 7 = 0 ∧ carry (columnSum e E) (E-7) = 1 ∧
    carry (columnSum a A) 7 = 1 ∧ carry (columnSum a A) (A-6) = 1 ∧
    6 ≤ (columnSum a A) 7 ∧ (columnSum a A) 7 ≤ 17 ∧
    9 ≤ (columnSum e E) 7 ∧ (columnSum e E) 7 ≤ 12 ∧
    (columnSum d L) 7 = (columnSum e E) 7 % 10 ∧ ((columnSum d L) 7 ≤ 2 ∨ (columnSum d L) 7 = 9)) ∧
    8 < F ∧ (columnSum e E) 7 = 9 ∧ (columnSum a A) 7 = 14 ∧
    ((columnSum f F) 7 = 7 ∨ (columnSum f F) 7 = 16) ∧
    carry (columnSum e E) 8 = 0 ∧ carry (columnSum e E) (E-8) = 1 ∧
    carry (columnSum a A) 8 = 1 ∧ carry (columnSum a A) (A-7) = 1 ∧
    6 ≤ (columnSum a A) 8 ∧ (columnSum a A) 8 ≤ 17 ∧
    9 ≤ (columnSum e E) 8 ∧ (columnSum e E) 8 ≤ 13 ∧
    (columnSum d L) 8 = (columnSum e E) 8 % 10 ∧ ((columnSum d L) 8 ≤ 3 ∨ (columnSum d L) 8 = 9)) ∧
    9 < F ∧ (columnSum e E) 8 = 9 ∧ (columnSum a A) 8 = 13 ∧
    ((columnSum f F) 8 = 6 ∨ (columnSum f F) 8 = 15) ∧
    carry (columnSum e E) 9 = 0 ∧ carry (columnSum e E) (E-9) = 1 ∧
    carry (columnSum a A) 9 = 1 ∧ carry (columnSum a A) (A-8) = 1 ∧
    5 ≤ (columnSum a A) 9 ∧ (columnSum a A) 9 ≤ 16 ∧
    9 ≤ (columnSum e E) 9 ∧ (columnSum e E) 9 ≤ 12 ∧
    (columnSum d L) 9 = (columnSum e E) 9 % 10 ∧ ((columnSum d L) 9 ≤ 2 ∨ (columnSum d L) 9 = 9)) ∧
    10 < F ∧ (columnSum e E) 9 = 9 ∧
    carry (columnSum e E) 10 = 0 ∧ carry (columnSum e E) (E-10) = 1 ∧
    (((columnSum a A) 9 = 14 ∧
      (((columnSum f F) 9 = 8 ∧ carry (columnSum f F) 10 = 0 ∧ carry (columnSum f F) (F-9) = 0) ∨
       ((columnSum f F) 9 = 17 ∧ carry (columnSum f F) 10 = 1 ∧ carry (columnSum f F) (F-9) = 1)) ∧
      carry (columnSum a A) 10 = 1 ∧ carry (columnSum a A) (A-9) = 1) ∨
     ((columnSum a A) 9 = 5 ∧ (columnSum f F) 8 = 15 ∧ (columnSum f F) 9 = 9 ∧
      carry (columnSum f F) 9 = 1 ∧ carry (columnSum f F) 10 = 1 ∧
      carry (columnSum f F) (F-9) = 0 ∧ carry (columnSum f F) (F-10) = 0 ∧
      carry (columnSum a A) 10 = 0 ∧ carry (columnSum a A) (A-9) = 0)) ∧
    9 ≤ (columnSum e E) 10 ∧ (columnSum e E) 10 ≤ 15 ∧
    (columnSum d L) 10 = (columnSum e E) 10 % 10 ∧ ((columnSum d L) 10 ≤ 5 ∨ (columnSum d L) 10 = 9)
    ) ∧ ((columnSum d L) 10 = 5 →
    11 < F ∧ (columnSum a A) 9 = 5 ∧ (columnSum f F) 8 = 15 ∧ (columnSum f F) 9 = 9 ∧ (columnSum f F) 10 = 9 ∧
    (columnSum a A) 10 = 9 ∧ (columnSum e E) 10 = 15 ∧
    carry (columnSum f F) 10 = 1 ∧ carry (columnSum f F) 11 = 1 ∧
    carry (columnSum f F) (F-10) = 0 ∧ carry (columnSum f F) (F-11) = 0 ∧
    carry (columnSum a A) 10 = 0 ∧ carry (columnSum a A) 11 = 0 ∧
    carry (columnSum a A) (A-10) = 1 ∧ carry (columnSum a A) (A-11) = 1 ∧
    carry (columnSum e E) 10 = 0 ∧ carry (columnSum e E) 11 = 1 ∧
    (columnSum e E) 11 = (columnSum f F) 11 ∧ (columnSum f F) 11 ≤ 9 ∧
    (columnSum a A) 11 = ((columnSum f F) 11+1) % 10+9 ∧
    (columnSum d L) 11 = ((columnSum e E) 11+1) % 10+5+carry (columnSum e E) (E-11) ∧
    5 ≤ (columnSum d L) 11 ∧ (columnSum d L) 11 ≤ 14 ∧
    (9 ≤ (columnSum d L) 11 → (columnSum e E) 11 ≤ 8 ∧ (columnSum f F) 11 ≤ 8 ∧
      carry (columnSum e E) (E-11) = 0 ∧ (columnSum d L) 11 = (columnSum e E) 11+6 ∧ 3 ≤ (columnSum e E) 11)
    ) := by
  have hprevious := ElevenSixFourteenIncomingEleventh.actual196_same_predecessors_eleventh
    t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8 hu9
  refine ⟨hprevious,?_⟩
  intro hu10
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hcurrent
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd hL (by decide) (by decide) hcurrent5
  obtain ⟨hbase,_hap,hF,hf0,hfg,hAF,hLF,_hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hIncoming,_hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hIncoming.2.2.1
  obtain ⟨z,N,hz,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N := (DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) d z L N hd hz).1
  have ht3 : 3 ≤ t := by omega
  have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2) := by
    change orbit 196 (t-3+1) = orbit 196 (t-2)
    have hi : t-3+1 = t-2 := by omega
    rw [hi]
  have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := by omega
    rw [hi]
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := by omega
    rw [hi]
  have haStep : Canonical (step (orbit 196 (t-3))) a A := by
    rw [hstepFA]
    exact ha
  have heStep : Canonical (step (orbit 196 (t-2))) e E := by
    rw [hstepAE]
    exact he
  have hdStep : Canonical (step (orbit 196 (t-1))) d L := by
    rw [hstepED]
    exact hd
  have hfa := (next_agrees (orbit 196 (t-3)) f a F A hf haStep).2
  have hae := (next_agrees (orbit 196 (t-2)) a e A E ha heStep).2
  have hed := (next_agrees (orbit 196 (t-1)) e d E L he hdStep).2
  have hfadm := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf
  have haadm := NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have headm := NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  exact five_exit_from_eleventh
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu10 hprevious.2

#print axioms physical_three_growths_five_exit
#print axioms actual196_same_predecessors_five_exit
end P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit
