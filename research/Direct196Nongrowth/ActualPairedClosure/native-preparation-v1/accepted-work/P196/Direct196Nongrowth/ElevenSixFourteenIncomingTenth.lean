import P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth

/-!
Conditional continuation of the SAME three incoming growths through the tenth
current coefficient. With current coordinates six, seven and eight all nine,
the oldest ninth coefficient is six or fifteen, and the two intermediate ninth
coefficients are thirteen and nine. The current tenth coefficient is at most
two or is nine. The complete IncomingNinth conclusion is retained. The next
intermediate corridor is five through sixteen; the value five is not removed.
No periodic invariant, future-clock, palindrome or additional actual age premise
is asserted. Interior room follows from reflection of the SAME oldest row.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth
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

private theorem tenth_from_ninth
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf0 : f 0 = 18) (hu8 : u 8 = 9)
    (hprevious : 8 < F ∧ e 7 = 9 ∧ a 7 = 14 ∧
    (f 7 = 7 ∨ f 7 = 16) ∧
    carry e 8 = 0 ∧ carry e (E-8) = 1 ∧
    carry a 8 = 1 ∧ carry a (A-7) = 1 ∧
    6 ≤ a 8 ∧ a 8 ≤ 17 ∧
    9 ≤ e 8 ∧ e 8 ≤ 13 ∧
    u 8 = e 8 % 10 ∧ (u 8 ≤ 3 ∨ u 8 = 9)) :
    9 < F ∧ e 8 = 9 ∧ a 8 = 13 ∧
    (f 8 = 6 ∨ f 8 = 15) ∧
    carry e 9 = 0 ∧ carry e (E-9) = 1 ∧
    carry a 9 = 1 ∧ carry a (A-8) = 1 ∧
    5 ≤ a 9 ∧ a 9 ≤ 16 ∧
    9 ≤ e 9 ∧ e 9 ≤ 12 ∧
    u 9 = e 9 % 10 ∧ (u 9 ≤ 2 ∨ u 9 = 9) := by
  obtain ⟨hF9,_he7,ha7,hf7,heLow8,heBack8,haLow8,haBack7,
    ha8Lower,ha8Upper,he8Lower,he8Upper,hu8Rem,_hu8Cases⟩ := hprevious
  have e8Nine : e 8 = 9 := by omega
  have fLow7Bound := carry_bounded f F hf.2.2.1 7 (by omega)
  have fLow9Bound := carry_bounded f F hf.2.2.1 9 (by omega)
  have fBack8Bound := carry_bounded f F hf.2.2.1 (F-8) (Nat.sub_le F 8)
  have fBack9Bound := carry_bounded f F hf.2.2.1 (F-9) (Nat.sub_le F 9)
  have aLow9Bound := carry_bounded a A ha.2.2.1 9 (by omega)
  have aBack8Bound := carry_bounded a A ha.2.2.1 (A-8) (Nat.sub_le A 8)
  have aBack9Bound := carry_bounded a A ha.2.2.1 (A-9) (Nat.sub_le A 9)
  have eBack9Bound := carry_bounded e E he.2.2.1 (E-9) (Nat.sub_le E 9)
  have fLow8 : carry f 8 = (f 7 + carry f 7) / 10 := rfl
  have fBack7 := back_equation f F 7 hf (by omega)
  change carry f (F-7) = (f 7 + carry f (F-8)) / 10 at fBack7
  have fBack8 := back_equation f F 8 hf hF9
  change carry f (F-8) = (f 8 + carry f (F-9)) / 10 at fBack8
  have aBack8 := back_equation a A 8 ha (by omega)
  change carry a (A-8) = (a 8 + carry a (A-9)) / 10 at aBack8
  have eBack8 := back_equation e E 8 he (by omega)
  change carry e (E-8) = (e 8 + carry e (E-9)) / 10 at eBack8
  have eLow9Zero : carry e 9 = 0 := by
    change (e 8 + carry e 8) / 10 = 0
    omega
  have eBack9One : carry e (E-9) = 1 := by omega
  have aToE8 := growth_identity a A 8 ha hag (by decide) (by omega)
  change nextColumns a A 8 + 10 * carry a (A-7) =
    output a 8 + a 7 + carry a (A-8) at aToE8
  rw [← hae 8 (by omega)] at aToE8
  have aOut8Bound := output_bounded a 8
  have aCol8 := column_equation a 8
  change output a 8 + 10 * carry a 9 = a 8 + carry a 8 at aCol8
  have a8Thirteen : a 8 = 13 := by
    by_cases hsmall : a 8 ≤ 8
    · have hzero : carry a (A-8) = 0 := by omega
      omega
    · by_cases hnine : a 8 = 9
      · have hout : output a 8 = 0 := by omega
        omega
      · have hone : carry a (A-8) = 1 := by omega
        omega
  have aLow9One : carry a 9 = 1 := by omega
  have aBack8One : carry a (A-8) = 1 := by omega
  have fToA8 := growth_identity f F 8 hf hfg (by decide) hF9
  change nextColumns f F 8 + 10 * carry f (F-7) =
    output f 8 + f 7 + carry f (F-8) at fToA8
  rw [← hfa 8 (by omega)] at fToA8
  have fCol8 := column_equation f 8
  change output f 8 + 10 * carry f 9 = f 8 + carry f 8 at fCol8
  have f8Balance : f 8 + carry f (F-8) = 6 + 10 * carry f 9 := by
    rcases hf7 with hseven | hsixteen <;> omega
  have f8Cases : f 8 = 6 ∨ f 8 = 15 := by
    have hbit : carry f 9 = 0 ∨ carry f 9 = 1 := by omega
    rcases hbit with hzero | hone
    · left
      omega
    · right
      omega
  have hF10 : 9 < F := by
    by_cases h : 9 < F
    · exact h
    · have hFexact : F = 9 := by omega
      have hs := hf.2.2.2.1 8 hF9
      rw [hFexact] at hs
      change f 8 = f 0 at hs
      rcases f8Cases with hsix | hfifteen <;> omega
  have fToA9 := growth_identity f F 9 hf hfg (by decide) hF10
  change nextColumns f F 9 + 10 * carry f (F-8) =
    output f 9 + f 8 + carry f (F-9) at fToA9
  rw [← hfa 9 (by omega)] at fToA9
  have fOut9Bound := output_bounded f 9
  have a9Lower : 5 ≤ a 9 := by
    rcases f8Cases with hsix | hfifteen <;> omega
  have a9Upper : a 9 ≤ 16 := by
    rcases f8Cases with hsix | hfifteen <;> omega
  have aBack10Bound := carry_bounded a A ha.2.2.1 (A-10) (Nat.sub_le A 10)
  have aLow10Bound := carry_bounded a A ha.2.2.1 10 (by omega)
  have eBack10Bound := carry_bounded e E he.2.2.1 (E-10) (Nat.sub_le E 10)
  have aBack9 := back_equation a A 9 ha (by omega)
  change carry a (A-9) = (a 9 + carry a (A-10)) / 10 at aBack9
  have eBack9 := back_equation e E 9 he (by omega)
  change carry e (E-9) = (e 9 + carry e (E-10)) / 10 at eBack9
  have e9Lower : 9 ≤ e 9 := by omega
  have aToE9 := growth_identity a A 9 ha hag (by decide) (by omega)
  change nextColumns a A 9 + 10 * carry a (A-8) =
    output a 9 + a 8 + carry a (A-9) at aToE9
  rw [← hae 9 (by omega)] at aToE9
  have aOut9Bound := output_bounded a 9
  have aCol9 := column_equation a 9
  change output a 9 + 10 * carry a 10 = a 9 + carry a 9 at aCol9
  have e9Upper : e 9 ≤ 12 := by
    by_cases hsmall : a 9 ≤ 8
    · have hzero : carry a (A-9) = 0 := by omega
      omega
    · by_cases hnine : a 9 = 9
      · have hout : output a 9 = 0 := by omega
        omega
      · have hone : carry a (A-9) = 1 := by omega
        omega
  have eToU9 := growth_identity e E 9 he heg (by decide) (by omega)
  change nextColumns e E 9 + 10 * carry e (E-8) =
    output e 9 + e 8 + carry e (E-9) at eToU9
  rw [← heu 9 (by omega)] at eToU9
  have u9Output : u 9 = output e 9 := by omega
  have eOutput : output e 9 = e 9 % 10 := by
    change (e 9 + carry e 9) % 10 = e 9 % 10
    rw [eLow9Zero,Nat.add_zero]
  have u9Remainder : u 9 = e 9 % 10 := u9Output.trans eOutput
  have u9Cases : u 9 ≤ 2 ∨ u 9 = 9 := by omega
  exact ⟨hF10,e8Nine,a8Thirteen,f8Cases,eLow9Zero,eBack9One,
    aLow9One,aBack8One,a9Lower,a9Upper,e9Lower,e9Upper,u9Remainder,u9Cases⟩


theorem physical_three_growths_tenth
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
    (hu8 : u 8 = 9) :
    (((6 < F ∧ (f 4 = 8 ∨ f 4 = 17) ∧ a 5 = 14 ∧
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
    u 9 = e 9 % 10 ∧ (u 9 ≤ 2 ∨ u 9 = 9) := by
  have hprevious := ElevenSixFourteenIncomingNinth.physical_three_growths_ninth
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7
  refine ⟨hprevious,?_⟩
  exact tenth_from_ninth f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu8 hprevious.2

theorem actual196_same_predecessors_tenth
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
    (hu8 : columnSum d L 8 = 9) :
    (((L = F+3 ∧ 6 < F ∧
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
    (columnSum d L) 9 = (columnSum e E) 9 % 10 ∧ ((columnSum d L) 9 ≤ 2 ∨ (columnSum d L) 9 = 9) := by
  have hprevious := ElevenSixFourteenIncomingNinth.actual196_same_predecessors_ninth
    t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7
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
  have hphysical := tenth_from_ninth
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu8 hprevious.2
  exact ⟨hprevious,hphysical⟩

theorem actual196_tenth_restriction
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hu6 : columnSum d L 6 = 9)
    (hu7 : columnSum d L 7 = 9)
    (hu8 : columnSum d L 8 = 9) :
    13 ≤ L ∧ (columnSum d L 9 ≤ 2 ∨ columnSum d L 9 = 9) := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF10,_he8,_ha8,_hf8,_heLow9,_heBack9,
    _haLow9,_haBack8,_ha9lo,_ha9hi,_he9lo,_he9hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_tenth t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8
  have hLF : L = F+3 := hprevious.1.1.1
  exact ⟨by omega,hcases⟩

#print axioms physical_three_growths_tenth
#print axioms actual196_same_predecessors_tenth
#print axioms actual196_tenth_restriction
end P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth
