import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth

/-!
Conditional continuation of the SAME three incoming growths through the ninth
current coefficient. When current coefficients six and seven are both nine,
the oldest eighth coefficient is seven or sixteen, and the two intermediate
eighth coefficients are fourteen and nine. The current ninth coefficient is
at most three or is nine. The complete IncomingEighth conclusion is retained.
The actual statements add no age, future-clock or palindrome premise. Interior
room follows from reflection of the SAME oldest row and its outer coefficient.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth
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

private theorem ninth_from_eighth
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu7 : u 7 = 9)
    (hprevious : 7 < F ∧ e 6 = 9 ∧ a 6 = 13 ∧
    (f 6 = 7 ∨ f 6 = 16) ∧
    carry e 7 = 0 ∧ carry e (E-7) = 1 ∧
    carry a 7 = 1 ∧ carry a (A-6) = 1 ∧
    6 ≤ a 7 ∧ a 7 ≤ 17 ∧
    9 ≤ e 7 ∧ e 7 ≤ 12 ∧
    u 7 = e 7 % 10 ∧ (u 7 ≤ 2 ∨ u 7 = 9)) :
    8 < F ∧ e 7 = 9 ∧ a 7 = 14 ∧
    (f 7 = 7 ∨ f 7 = 16) ∧
    carry e 8 = 0 ∧ carry e (E-8) = 1 ∧
    carry a 8 = 1 ∧ carry a (A-7) = 1 ∧
    6 ≤ a 8 ∧ a 8 ≤ 17 ∧
    9 ≤ e 8 ∧ e 8 ≤ 13 ∧
    u 8 = e 8 % 10 ∧ (u 8 ≤ 3 ∨ u 8 = 9) := by
  obtain ⟨hF8,_he6,ha6,hf6,heLow7,heBack7,haLow7,haBack6,
    ha7Lower,ha7Upper,he7Lower,he7Upper,hu7Rem,_hu7Cases⟩ := hprevious
  have e7Nine : e 7 = 9 := by omega
  have fLow6Bound := carry_bounded f F hf.2.2.1 6 (by omega)
  have fLow8Bound := carry_bounded f F hf.2.2.1 8 (by omega)
  have fBack7Bound := carry_bounded f F hf.2.2.1 (F-7) (Nat.sub_le F 7)
  have fBack8Bound := carry_bounded f F hf.2.2.1 (F-8) (Nat.sub_le F 8)
  have aLow8Bound := carry_bounded a A ha.2.2.1 8 (by omega)
  have aBack7Bound := carry_bounded a A ha.2.2.1 (A-7) (Nat.sub_le A 7)
  have aBack8Bound := carry_bounded a A ha.2.2.1 (A-8) (Nat.sub_le A 8)
  have eBack8Bound := carry_bounded e E he.2.2.1 (E-8) (Nat.sub_le E 8)
  have fLow7 : carry f 7 = (f 6 + carry f 6) / 10 := rfl
  have fBack6 := back_equation f F 6 hf (by omega)
  change carry f (F-6) = (f 6 + carry f (F-7)) / 10 at fBack6
  have fBack7 := back_equation f F 7 hf hF8
  change carry f (F-7) = (f 7 + carry f (F-8)) / 10 at fBack7
  have aBack7 := back_equation a A 7 ha (by omega)
  change carry a (A-7) = (a 7 + carry a (A-8)) / 10 at aBack7
  have eBack7 := back_equation e E 7 he (by omega)
  change carry e (E-7) = (e 7 + carry e (E-8)) / 10 at eBack7
  have eLow8Zero : carry e 8 = 0 := by
    change (e 7 + carry e 7) / 10 = 0
    omega
  have eBack8One : carry e (E-8) = 1 := by omega
  have aToE7 := growth_identity a A 7 ha hag (by decide) (by omega)
  change nextColumns a A 7 + 10 * carry a (A-6) =
    output a 7 + a 6 + carry a (A-7) at aToE7
  rw [← hae 7 (by omega)] at aToE7
  have aOut7Bound := output_bounded a 7
  have aCol7 := column_equation a 7
  change output a 7 + 10 * carry a 8 = a 7 + carry a 7 at aCol7
  have a7Fourteen : a 7 = 14 := by
    by_cases hsmall : a 7 ≤ 8
    · have hzero : carry a (A-7) = 0 := by omega
      omega
    · by_cases hnine : a 7 = 9
      · have hout : output a 7 = 0 := by omega
        omega
      · have hone : carry a (A-7) = 1 := by omega
        omega
  have aLow8One : carry a 8 = 1 := by omega
  have aBack7One : carry a (A-7) = 1 := by omega
  have fToA7 := growth_identity f F 7 hf hfg (by decide) hF8
  change nextColumns f F 7 + 10 * carry f (F-6) =
    output f 7 + f 6 + carry f (F-7) at fToA7
  rw [← hfa 7 (by omega)] at fToA7
  have fCol7 := column_equation f 7
  change output f 7 + 10 * carry f 8 = f 7 + carry f 7 at fCol7
  have f7Balance : f 7 + carry f (F-7) = 7 + 10 * carry f 8 := by
    rcases hf6 with hseven | hsixteen <;> omega
  have f7Cases : f 7 = 7 ∨ f 7 = 16 := by
    have hbit : carry f 8 = 0 ∨ carry f 8 = 1 := by omega
    rcases hbit with hzero | hone
    · left
      omega
    · right
      omega
  have hF9 : 8 < F := by
    by_cases h : 8 < F
    · exact h
    · have hFexact : F = 8 := by omega
      have hs := hf.2.2.2.1 7 hF8
      rw [hFexact] at hs
      change f 7 = f 0 at hs
      rcases f7Cases with hseven | hsixteen <;> omega
  have fToA8 := growth_identity f F 8 hf hfg (by decide) hF9
  change nextColumns f F 8 + 10 * carry f (F-7) =
    output f 8 + f 7 + carry f (F-8) at fToA8
  rw [← hfa 8 (by omega)] at fToA8
  have fOut8Bound := output_bounded f 8
  have a8Lower : 6 ≤ a 8 := by
    rcases f7Cases with hseven | hsixteen <;> omega
  have a8Upper : a 8 ≤ 17 := by
    rcases f7Cases with hseven | hsixteen <;> omega
  have aBack9Bound := carry_bounded a A ha.2.2.1 (A-9) (Nat.sub_le A 9)
  have aLow9Bound := carry_bounded a A ha.2.2.1 9 (by omega)
  have eBack9Bound := carry_bounded e E he.2.2.1 (E-9) (Nat.sub_le E 9)
  have aBack8 := back_equation a A 8 ha (by omega)
  change carry a (A-8) = (a 8 + carry a (A-9)) / 10 at aBack8
  have eBack8 := back_equation e E 8 he (by omega)
  change carry e (E-8) = (e 8 + carry e (E-9)) / 10 at eBack8
  have e8Lower : 9 ≤ e 8 := by omega
  have aToE8 := growth_identity a A 8 ha hag (by decide) (by omega)
  change nextColumns a A 8 + 10 * carry a (A-7) =
    output a 8 + a 7 + carry a (A-8) at aToE8
  rw [← hae 8 (by omega)] at aToE8
  have aOut8Bound := output_bounded a 8
  have aCol8 := column_equation a 8
  change output a 8 + 10 * carry a 9 = a 8 + carry a 8 at aCol8
  have e8Upper : e 8 ≤ 13 := by
    by_cases hsmall : a 8 ≤ 8
    · have hzero : carry a (A-8) = 0 := by omega
      omega
    · by_cases hnine : a 8 = 9
      · have hout : output a 8 = 0 := by omega
        omega
      · have hone : carry a (A-8) = 1 := by omega
        omega
  have eToU8 := growth_identity e E 8 he heg (by decide) (by omega)
  change nextColumns e E 8 + 10 * carry e (E-7) =
    output e 8 + e 7 + carry e (E-8) at eToU8
  rw [← heu 8 (by omega)] at eToU8
  have u8Output : u 8 = output e 8 := by omega
  have eOutput : output e 8 = e 8 % 10 := by
    change (e 8 + carry e 8) % 10 = e 8 % 10
    rw [eLow8Zero,Nat.add_zero]
  have u8Remainder : u 8 = e 8 % 10 := u8Output.trans eOutput
  have u8Cases : u 8 ≤ 3 ∨ u 8 = 9 := by omega
  exact ⟨hF9,e7Nine,a7Fourteen,f7Cases,eLow8Zero,eBack8One,
    aLow8One,aBack7One,a8Lower,a8Upper,e8Lower,e8Upper,u8Remainder,u8Cases⟩

theorem physical_three_growths_ninth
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
    (hu7 : u 7 = 9) :
    ((6 < F ∧ (f 4 = 8 ∨ f 4 = 17) ∧ a 5 = 14 ∧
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
    u 8 = e 8 % 10 ∧ (u 8 ≤ 3 ∨ u 8 = 9) := by
  have hprevious := ElevenSixFourteenIncomingEighth.physical_three_growths_eighth
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6
  refine ⟨hprevious,?_⟩
  exact ninth_from_eighth f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu7 hprevious.2

theorem actual196_same_predecessors_ninth
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9) :
    ((L = F+3 ∧ 6 < F ∧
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
    (columnSum d L) 8 = (columnSum e E) 8 % 10 ∧ ((columnSum d L) 8 ≤ 3 ∨ (columnSum d L) 8 = 9) := by
  have hprevious := ElevenSixFourteenIncomingEighth.actual196_same_predecessors_eighth
    t f a e d F A E L hf ha he hd hL hcurrent hu6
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
  have hphysical := ninth_from_eighth
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu7 hprevious.2
  exact ⟨hprevious,hphysical⟩

theorem actual196_ninth_restriction
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9) :
    12 ≤ L ∧ (columnSum d L 8 ≤ 3 ∨ columnSum d L 8 = 9) := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF9,_he7,_ha7,_hf7,_heLow8,_heBack8,
    _haLow8,_haBack7,_ha8lo,_ha8hi,_he8lo,_he8hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_ninth t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7
  have hLF : L = F+3 := hprevious.1.1
  exact ⟨by omega,hcases⟩

#print axioms physical_three_growths_ninth
#print axioms actual196_same_predecessors_ninth
#print axioms actual196_ninth_restriction
end P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth
