import P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth

/-!
Conditional incoming-only continuation through the eleventh current coefficient.
With the SAME current coordinates six through nine all nine, the predecessor
coefficient a9 splits into fourteen or five. The five branch is retained with
its exact f8/f9 and low/reflected carry correlations. The complete IncomingTenth
conclusion is retained. Interior room is F>=11, proved from reflection; this
source does not claim F>=12. The next current coefficient is at most five or
is nine, leaving the value five possible in the stated conclusion.
No future clock, palindrome, additional actual age, or periodic invariant is used.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh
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

private theorem age_from_ancestral_width
    (t F L N : Nat) (hF : 6 ≤ F) (hLF : L = F+3)
    (hLN : L = N) (hhi : 2*N ≤ t+7) : 3 ≤ t := by
  omega

private theorem predecessor_time_indices (t : Nat) (ht3 : 3 ≤ t) :
    t-3+1 = t-2 ∧ t-2+1 = t-1 ∧ t-1+1 = t := by
  omega

private theorem width_from_eleventh_room
    (F L : Nat) (hF : 10 < F) (hLF : L = F+3) : 14 ≤ L := by
  omega

private theorem eleventh_from_tenth
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu9 : u 9 = 9)
    (hprevious : 9 < F ∧ e 8 = 9 ∧ a 8 = 13 ∧
    (f 8 = 6 ∨ f 8 = 15) ∧
    carry e 9 = 0 ∧ carry e (E-9) = 1 ∧
    carry a 9 = 1 ∧ carry a (A-8) = 1 ∧
    5 ≤ a 9 ∧ a 9 ≤ 16 ∧
    9 ≤ e 9 ∧ e 9 ≤ 12 ∧
    u 9 = e 9 % 10 ∧ (u 9 ≤ 2 ∨ u 9 = 9)) :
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
    u 10 = e 10 % 10 ∧ (u 10 ≤ 5 ∨ u 10 = 9) := by
  obtain ⟨hF10,_he8,ha8,hf8,heLow9,heBack9,haLow9,haBack8,
    ha9Lower,ha9Upper,he9Lower,he9Upper,hu9Rem,_hu9Cases⟩ := hprevious
  have e9Nine : e 9 = 9 := by omega
  have fLow8Bound := carry_bounded f F hf.2.2.1 8 (by omega)
  have fLow9Bound := carry_bounded f F hf.2.2.1 9 (by omega)
  have fLow10Bound := carry_bounded f F hf.2.2.1 10 (by omega)
  have fBack9Bound := carry_bounded f F hf.2.2.1 (F-9) (Nat.sub_le F 9)
  have fBack10Bound := carry_bounded f F hf.2.2.1 (F-10) (Nat.sub_le F 10)
  have aLow10Bound := carry_bounded a A ha.2.2.1 10 (by omega)
  have aBack9Bound := carry_bounded a A ha.2.2.1 (A-9) (Nat.sub_le A 9)
  have aBack10Bound := carry_bounded a A ha.2.2.1 (A-10) (Nat.sub_le A 10)
  have eBack10Bound := carry_bounded e E he.2.2.1 (E-10) (Nat.sub_le E 10)
  have fLow9 : carry f 9 = (f 8 + carry f 8) / 10 := rfl
  have fLow10 : carry f 10 = (f 9 + carry f 9) / 10 := rfl
  have fBack8 := back_equation f F 8 hf (by omega)
  change carry f (F-8) = (f 8 + carry f (F-9)) / 10 at fBack8
  have fBack9 := back_equation f F 9 hf hF10
  change carry f (F-9) = (f 9 + carry f (F-10)) / 10 at fBack9
  have aBack9 := back_equation a A 9 ha (by omega)
  change carry a (A-9) = (a 9 + carry a (A-10)) / 10 at aBack9
  have eBack9 := back_equation e E 9 he (by omega)
  change carry e (E-9) = (e 9 + carry e (E-10)) / 10 at eBack9
  have eLow10Zero : carry e 10 = 0 := by
    change (e 9 + carry e 9) / 10 = 0
    omega
  have eBack10One : carry e (E-10) = 1 := by omega
  have aToE9 := growth_identity a A 9 ha hag (by decide) (by omega)
  change nextColumns a A 9 + 10 * carry a (A-8) =
    output a 9 + a 8 + carry a (A-9) at aToE9
  rw [← hae 9 (by omega)] at aToE9
  have aOut9Bound := output_bounded a 9
  have aCol9 := column_equation a 9
  change output a 9 + 10 * carry a 10 = a 9 + carry a 9 at aCol9
  have a9Cases : a 9 = 14 ∨ a 9 = 5 := by
    by_cases hsmall : a 9 ≤ 8
    · right
      have hzero : carry a (A-9) = 0 := by omega
      omega
    · left
      by_cases hnine : a 9 = 9
      · have hout : output a 9 = 0 := by omega
        omega
      · have hone : carry a (A-9) = 1 := by omega
        omega
  have fToA9 := growth_identity f F 9 hf hfg (by decide) hF10
  change nextColumns f F 9 + 10 * carry f (F-8) =
    output f 9 + f 8 + carry f (F-9) at fToA9
  rw [← hfa 9 (by omega)] at fToA9
  have fCol9 := column_equation f 9
  change output f 9 + 10 * carry f 10 = f 9 + carry f 9 at fCol9
  have hbranches : ((a 9 = 14 ∧
      ((f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0) ∨
       (f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1)) ∧
      carry a 10 = 1 ∧ carry a (A-9) = 1) ∨
     (a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9 ∧
      carry f 9 = 1 ∧ carry f 10 = 1 ∧
      carry f (F-9) = 0 ∧ carry f (F-10) = 0 ∧
      carry a 10 = 0 ∧ carry a (A-9) = 0)) := by
    rcases a9Cases with hfourteen | hfive
    · left
      have aLow10One : carry a 10 = 1 := by omega
      have aBack9One : carry a (A-9) = 1 := by omega
      have f9Balance : f 9 + carry f (F-9) = 8 + 10 * carry f 10 := by
        rcases hf8 with hsix | hfifteen <;> omega
      have f9Cases : f 9 = 8 ∨ f 9 = 17 := by
        have hbit : carry f 10 = 0 ∨ carry f 10 = 1 := by omega
        rcases hbit with hzero | hone
        · left
          omega
        · right
          omega
      refine ⟨hfourteen,?_,aLow10One,aBack9One⟩
      rcases f9Cases with height | hseventeen
      · left
        exact ⟨height,by omega,by omega⟩
      · right
        exact ⟨hseventeen,by omega,by omega⟩
    · right
      have f8Fifteen : f 8 = 15 := by
        rcases hf8 with hsix | hfifteen
        · omega
        · exact hfifteen
      have fLow9One : carry f 9 = 1 := by omega
      have fOut9Zero : output f 9 = 0 := by omega
      have fBack9Zero : carry f (F-9) = 0 := by omega
      have f9Nine : f 9 = 9 := by omega
      have fLow10One : carry f 10 = 1 := by omega
      have fBack10Zero : carry f (F-10) = 0 := by omega
      have aLow10Zero : carry a 10 = 0 := by omega
      have aBack9Zero : carry a (A-9) = 0 := by omega
      exact ⟨hfive,f8Fifteen,f9Nine,fLow9One,fLow10One,
        fBack9Zero,fBack10Zero,aLow10Zero,aBack9Zero⟩
  have f9Cases : f 9 = 8 ∨ f 9 = 17 ∨ f 9 = 9 := by
    rcases hbranches with hA | hB
    · rcases hA.2.1 with height | hseventeen
      · exact Or.inl height.1
      · exact Or.inr (Or.inl hseventeen.1)
    · exact Or.inr (Or.inr hB.2.2.1)
  have hF11 : 10 < F := by
    by_cases h : 10 < F
    · exact h
    · have hFexact : F = 10 := by omega
      have hs := hf.2.2.2.1 9 hF10
      rw [hFexact] at hs
      change f 9 = f 0 at hs
      rcases f9Cases with height | hseventeen | hnine <;> omega
  have fToA10 := growth_identity f F 10 hf hfg (by decide) hF11
  change nextColumns f F 10 + 10 * carry f (F-9) =
    output f 10 + f 9 + carry f (F-10) at fToA10
  rw [← hfa 10 (by omega)] at fToA10
  have fOut10Bound := output_bounded f 10
  have aBack11Bound := carry_bounded a A ha.2.2.1 (A-11) (Nat.sub_le A 11)
  have aLow11Bound := carry_bounded a A ha.2.2.1 11 (by omega)
  have eBack11Bound := carry_bounded e E he.2.2.1 (E-11) (Nat.sub_le E 11)
  have aBack10 := back_equation a A 10 ha (by omega)
  change carry a (A-10) = (a 10 + carry a (A-11)) / 10 at aBack10
  have eBack10 := back_equation e E 10 he (by omega)
  change carry e (E-10) = (e 10 + carry e (E-11)) / 10 at eBack10
  have e10Lower : 9 ≤ e 10 := by omega
  have aToE10 := growth_identity a A 10 ha hag (by decide) (by omega)
  change nextColumns a A 10 + 10 * carry a (A-9) =
    output a 10 + a 9 + carry a (A-10) at aToE10
  rw [← hae 10 (by omega)] at aToE10
  have aOut10Bound := output_bounded a 10
  have aCol10 := column_equation a 10
  change output a 10 + 10 * carry a 11 = a 10 + carry a 10 at aCol10
  have e10Upper : e 10 ≤ 15 := by
    rcases hbranches with hA | hB
    · obtain ⟨ha9,hf9,haLow10,haBack9⟩ := hA
      have a10Lower : 7 ≤ a 10 := by
        rcases hf9 with ⟨height,hfLow,hfBack⟩ | ⟨hseventeen,hfLow,hfBack⟩ <;> omega
      have a10Upper : a 10 ≤ 18 := by
        rcases hf9 with ⟨height,hfLow,hfBack⟩ | ⟨hseventeen,hfLow,hfBack⟩ <;> omega
      by_cases hsmall : a 10 ≤ 8
      · have hzero : carry a (A-10) = 0 := by omega
        omega
      · by_cases hnine : a 10 = 9
        · have hout : output a 10 = 0 := by omega
          omega
        · have hone : carry a (A-10) = 1 := by omega
          omega
    · obtain ⟨ha9,_hf8,hf9,_hfLow9,_hfLow10,hfBack9,hfBack10,haLow10,haBack9⟩ := hB
      have a10Lower : 9 ≤ a 10 := by omega
      have a10Upper : a 10 ≤ 18 := by omega
      by_cases hnine : a 10 = 9
      · have hout : output a 10 = 9 := by omega
        omega
      · have hone : carry a (A-10) = 1 := by omega
        omega
  have eToU10 := growth_identity e E 10 he heg (by decide) (by omega)
  change nextColumns e E 10 + 10 * carry e (E-9) =
    output e 10 + e 9 + carry e (E-10) at eToU10
  rw [← heu 10 (by omega)] at eToU10
  have u10Output : u 10 = output e 10 := by omega
  have eOutput : output e 10 = e 10 % 10 := by
    change (e 10 + carry e 10) % 10 = e 10 % 10
    rw [eLow10Zero,Nat.add_zero]
  have u10Remainder : u 10 = e 10 % 10 := u10Output.trans eOutput
  have u10Cases : u 10 ≤ 5 ∨ u 10 = 9 := by omega
  exact ⟨hF11,e9Nine,eLow10Zero,eBack10One,hbranches,
    e10Lower,e10Upper,u10Remainder,u10Cases⟩


theorem physical_three_growths_eleventh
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
    u 10 = e 10 % 10 ∧ (u 10 ≤ 5 ∨ u 10 = 9) := by
  have hprevious := ElevenSixFourteenIncomingTenth.physical_three_growths_tenth
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7 hu8
  refine ⟨hprevious,?_⟩
  exact eleventh_from_tenth f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu9 hprevious.2

theorem actual196_same_predecessors_eleventh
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
    (columnSum d L) 10 = (columnSum e E) 10 % 10 ∧ ((columnSum d L) 10 ≤ 5 ∨ (columnSum d L) 10 = 9) := by
  have hprevious := ElevenSixFourteenIncomingTenth.actual196_same_predecessors_tenth
    t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8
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
  have ht3 : 3 ≤ t := age_from_ancestral_width t F L N hF hLF hLN hhi
  have hTimes := predecessor_time_indices t ht3
  have hstepFA : step (orbit 196 (t-3)) = orbit 196 (t-2) := by
    change orbit 196 (t-3+1) = orbit 196 (t-2)
    have hi : t-3+1 = t-2 := hTimes.1
    rw [hi]
  have hstepAE : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    change orbit 196 (t-2+1) = orbit 196 (t-1)
    have hi : t-2+1 = t-1 := hTimes.2.1
    rw [hi]
  have hstepED : step (orbit 196 (t-1)) = orbit 196 t := by
    change orbit 196 (t-1+1) = orbit 196 t
    have hi : t-1+1 = t := hTimes.2.2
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
  have hphysical := eleventh_from_tenth
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by simpa only [hLE] using hi)).symm)
    hf0 hu9 hprevious.2
  exact ⟨hprevious,hphysical⟩

theorem actual196_eleventh_restriction
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9)
    (hu8 : columnSum d L 8 = 9)
    (hu9 : columnSum d L 9 = 9) :
    14 ≤ L ∧ (columnSum d L 10 ≤ 5 ∨ columnSum d L 10 = 9) := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF11,_he9,_heLow10,_heBack10,_hbranches,
    _he10lo,_he10hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_eleventh t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8 hu9
  have hLF : L = F+3 := hprevious.1.1.1.1
  exact ⟨width_from_eleventh_room F L hF11 hLF,hcases⟩

#print axioms physical_three_growths_eleventh
#print axioms actual196_same_predecessors_eleventh
#print axioms actual196_eleventh_restriction
end P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh
