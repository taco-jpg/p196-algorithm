import P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth

/-!
The SAME three incoming growths for current [1,7,15,11,6,14] constrain its
seventh coefficient to {0,1,2,3,9}. All age and interior room are derived
internally from accepted history. No future or palindrome premise.
Source-only until original strict compilation, same-object replay and full audit.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh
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

private theorem retained_signature :
    ElevenGrandparentGrowth.retainedPairs.all (fun p =>
      decide (p.1.getD 4 0 = 13 →
        (p.2.getD 4 0 = 8 ∨ p.2.getD 4 0 = 17) ∧
        p.2.getD 2 0 ≠ p.2.getD 3 0)) = true := by
  decide

theorem physical_three_growths_seventh
    (f a e u : Nat → Nat) (F A E : Nat)
    (hf : Admissible F f) (ha : Admissible A a) (he : Admissible E e)
    (hF : 6 ≤ F) (hAF : A = F+1) (hEA : E = A+1)
    (hfg : carry f F = 1) (hag : carry a A = 1) (heg : carry e E = 1)
    (hfa : ∀ i, i < A → a i = nextColumns f F i)
    (hae : ∀ i, i < E → e i = nextColumns a A i)
    (heu : ∀ i, i < E+1 → u i = nextColumns e E i)
    (hf4 : f 4 = 8 ∨ f 4 = 17) (hfdiff : f 2 ≠ f 3)
    (ha4 : a 4 = 13) (he4 : e 4 = 4) (hu5 : u 5 = 14) :
    6 < F ∧ (f 4 = 8 ∨ f 4 = 17) ∧ a 5 = 14 ∧
    (f 5 = 6 ∨ f 5 = 15) ∧ a 6 ≤ 16 ∧ e 5 = 9 ∧
    9 ≤ e 6 ∧ e 6 ≤ 13 ∧ u 6 = e 6 % 10 ∧
    (u 6 ≤ 3 ∨ u 6 = 9) ∧
    carry a 6 = 1 ∧ carry a (A-5) = 1 ∧
    carry e 6 = 0 ∧ carry e (E-5) = 1 ∧ carry e (E-6) = 1 := by
  have hF7 : 6 < F := by
    by_cases h : 6 < F
    · exact h
    · have hF6 : F = 6 := by omega
      have hs := hf.2.2.2.1 2 (by omega)
      rw [hF6] at hs
      change f 2 = f 3 at hs
      exact False.elim (hfdiff hs)
  have hA7 : 6 < A := by omega
  have hE7 : 6 < E := by omega
  have fLow4Bound := carry_bounded f F hf.2.2.1 4 (by omega)
  have fLow6Bound := carry_bounded f F hf.2.2.1 6 (by omega)
  have fBack5Bound := carry_bounded f F hf.2.2.1 (F-5) (Nat.sub_le F 5)
  have fBack6Bound := carry_bounded f F hf.2.2.1 (F-6) (Nat.sub_le F 6)
  have aLow4Bound := carry_bounded a A ha.2.2.1 4 (by omega)
  have aLow6Bound := carry_bounded a A ha.2.2.1 6 (by omega)
  have aLow7Bound := carry_bounded a A ha.2.2.1 7 (by omega)
  have aBack5Bound := carry_bounded a A ha.2.2.1 (A-5) (Nat.sub_le A 5)
  have aBack6Bound := carry_bounded a A ha.2.2.1 (A-6) (Nat.sub_le A 6)
  have aBack7Bound := carry_bounded a A ha.2.2.1 (A-7) (Nat.sub_le A 7)
  have eLow4Bound := carry_bounded e E he.2.2.1 4 (by omega)
  have eLow6Bound := carry_bounded e E he.2.2.1 6 (by omega)
  have eBack5Bound := carry_bounded e E he.2.2.1 (E-5) (Nat.sub_le E 5)
  have eBack6Bound := carry_bounded e E he.2.2.1 (E-6) (Nat.sub_le E 6)
  have eBack7Bound := carry_bounded e E he.2.2.1 (E-7) (Nat.sub_le E 7)
  have fBack4 := back_equation f F 4 hf (by omega)
  change carry f (F-4) = (f 4 + carry f (F-5)) / 10 at fBack4
  have fBack5 := back_equation f F 5 hf (by omega)
  change carry f (F-5) = (f 5 + carry f (F-6)) / 10 at fBack5
  have aBack4 := back_equation a A 4 ha (by omega)
  change carry a (A-4) = (a 4 + carry a (A-5)) / 10 at aBack4
  have aBack5 := back_equation a A 5 ha (by omega)
  change carry a (A-5) = (a 5 + carry a (A-6)) / 10 at aBack5
  have aBack6 := back_equation a A 6 ha (by omega)
  change carry a (A-6) = (a 6 + carry a (A-7)) / 10 at aBack6
  have eBack4 := back_equation e E 4 he (by omega)
  change carry e (E-4) = (e 4 + carry e (E-5)) / 10 at eBack4
  have eBack5 := back_equation e E 5 he (by omega)
  change carry e (E-5) = (e 5 + carry e (E-6)) / 10 at eBack5
  have eBack6 := back_equation e E 6 he (by omega)
  change carry e (E-6) = (e 6 + carry e (E-7)) / 10 at eBack6
  have fLow5 : carry f 5 = (f 4 + carry f 4) / 10 := rfl
  have aLow5 : carry a 5 = 1 := by
    change (a 4 + carry a 4) / 10 = 1
    omega
  have eLow5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    omega
  have aBack4One : carry a (A-4) = 1 := by omega
  have eBack4Zero : carry e (E-4) = 0 := by omega
  have fToA5 := growth_identity f F 5 hf hfg (by decide) (by omega)
  change nextColumns f F 5 + 10 * carry f (F-4) =
    output f 5 + f 4 + carry f (F-5) at fToA5
  rw [← hfa 5 (by omega)] at fToA5
  have a5Lower : 7 ≤ a 5 := by
    rcases hf4 with hf8 | hf17 <;> omega
  have eToU5 := growth_identity e E 5 he heg (by decide) (by omega)
  change nextColumns e E 5 + 10 * carry e (E-4) =
    output e 5 + e 4 + carry e (E-5) at eToU5
  rw [← heu 5 (by omega)] at eToU5
  have eOut5Bound := output_bounded e 5
  have e5Bound := he.2.2.1 5 (by omega)
  have eCol5 := column_equation e 5
  change output e 5 + 10 * carry e 6 = e 5 + carry e 5 at eCol5
  have e5Nine : e 5 = 9 := by omega
  have eLow6Zero : carry e 6 = 0 := by omega
  have eBack5One : carry e (E-5) = 1 := by omega
  have eBack6One : carry e (E-6) = 1 := by omega
  have aToE5 := growth_identity a A 5 ha hag (by decide) (by omega)
  change nextColumns a A 5 + 10 * carry a (A-4) =
    output a 5 + a 4 + carry a (A-5) at aToE5
  rw [← hae 5 (by omega)] at aToE5
  have a5Bound := ha.2.2.1 5 (by omega)
  have aOut5Bound := output_bounded a 5
  have aCol5 := column_equation a 5
  change output a 5 + 10 * carry a 6 = a 5 + carry a 5 at aCol5
  have a5Fourteen : a 5 = 14 := by
    by_cases hzero : carry a 6 = 0 <;> omega
  have aLow6One : carry a 6 = 1 := by omega
  have aBack5One : carry a (A-5) = 1 := by omega
  have f5Bound := hf.2.2.1 5 (by omega)
  have fOut5Bound := output_bounded f 5
  have fCol5 := column_equation f 5
  change output f 5 + 10 * carry f 6 = f 5 + carry f 5 at fCol5
  have f5Cases : f 5 = 6 ∨ f 5 = 15 := by
    have fLinear : f 5 + carry f (F-5) = 6 + 10 * carry f 6 := by
      rcases hf4 with hf8 | hf17
      · rw [hf8] at fLow5 fBack4 fToA5
        have fLow5Zero : carry f 5 = 0 := by omega
        have fBack4Zero : carry f (F-4) = 0 := by omega
        omega
      · rw [hf17] at fLow5 fBack4 fToA5
        have fLow5One : carry f 5 = 1 := by omega
        have fBack4One : carry f (F-4) = 1 := by omega
        omega
    by_cases hzero : carry f 6 = 0
    · have hf5small : f 5 ≤ 6 := by omega
      have fBack5Zero : carry f (F-5) = 0 := by
        rw [fBack5]
        omega
      exact Or.inl (by omega)
    · have fLow6One : carry f 6 = 1 := by omega
      have hf5large : 15 ≤ f 5 := by omega
      have fBack5One : carry f (F-5) = 1 := by
        rw [fBack5]
        omega
      exact Or.inr (by omega)
  have fToA6 := growth_identity f F 6 hf hfg (by decide) (by omega)
  change nextColumns f F 6 + 10 * carry f (F-5) =
    output f 6 + f 5 + carry f (F-6) at fToA6
  rw [← hfa 6 (by omega)] at fToA6
  have fOut6Bound := output_bounded f 6
  have a6Upper : a 6 ≤ 16 := by
    rcases f5Cases with hf6 | hf15 <;> omega
  have aToE6 := growth_identity a A 6 ha hag (by decide) (by omega)
  change nextColumns a A 6 + 10 * carry a (A-5) =
    output a 6 + a 5 + carry a (A-6) at aToE6
  rw [← hae 6 (by omega)] at aToE6
  have aOut6Bound := output_bounded a 6
  have aCol6 := column_equation a 6
  change output a 6 + 10 * carry a 7 = a 6 + carry a 6 at aCol6
  have e6Lower : 9 ≤ e 6 := by omega
  have e6Upper : e 6 ≤ 13 := by
    by_cases hsmall : a 6 ≤ 8
    · have hzero : carry a (A-6) = 0 := by omega
      omega
    · by_cases hnine : a 6 = 9
      · have hout : output a 6 = 0 := by omega
        omega
      · have hout : output a 6 ≤ 7 := by
          by_cases hzero : carry a 7 = 0 <;> omega
        omega
  have eToU6 := growth_identity e E 6 he heg (by decide) (by omega)
  change nextColumns e E 6 + 10 * carry e (E-5) =
    output e 6 + e 5 + carry e (E-6) at eToU6
  rw [← heu 6 (by omega)] at eToU6
  have u6Output : u 6 = output e 6 := by omega
  have eOutput : output e 6 = e 6 % 10 := by
    change (e 6 + carry e 6) % 10 = e 6 % 10
    rw [eLow6Zero,Nat.add_zero]
  have u6Remainder : u 6 = e 6 % 10 := u6Output.trans eOutput
  have u6Cases : u 6 ≤ 3 ∨ u 6 = 9 := by omega
  exact ⟨hF7,hf4,a5Fourteen,f5Cases,a6Upper,e5Nine,e6Lower,e6Upper,
    u6Remainder,u6Cases,aLow6One,aBack5One,eLow6Zero,eBack5One,eBack6One⟩

theorem actual196_same_predecessors_seventh
    (t : Nat) (f a e d : Nat → Nat) (F A E L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f F)
    (ha : Canonical (orbit 196 (t-2)) a A)
    (he : Canonical (orbit 196 (t-1)) e E)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14]) :
    L = F+3 ∧ 6 < F ∧
    (columnSum f F 4 = 8 ∨ columnSum f F 4 = 17) ∧
    columnSum a A 5 = 14 ∧
    (columnSum f F 5 = 6 ∨ columnSum f F 5 = 15) ∧
    columnSum a A 6 ≤ 16 ∧ columnSum e E 5 = 9 ∧
    9 ≤ columnSum e E 6 ∧ columnSum e E 6 ≤ 13 ∧
    columnSum d L 6 = columnSum e E 6 % 10 ∧
    (columnSum d L 6 ≤ 3 ∨ columnSum d L 6 = 9) ∧
    carry (columnSum a A) 6 = 1 ∧ carry (columnSum a A) (A-5) = 1 ∧
    carry (columnSum e E) 6 = 0 ∧ carry (columnSum e E) (E-5) = 1 ∧
    carry (columnSum e E) (E-6) = 1 := by
  have hcurrent5 := congrArg (fun w : List Nat => w.take 5) hcurrent
  change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
    columnSum d L 3,columnSum d L 4] = [1,7,15,11,6] at hcurrent5
  have hu5 := congrArg (fun w : List Nat => w.getD 5 0) hcurrent
  change columnSum d L 5 = 14 at hu5
  have hthree := ActualElevenFifthThirdGrowth.actual196_three_incoming_growths
    t f a e d F A E L 6 hf ha he hd hL (by decide) (by decide) hcurrent5
  obtain ⟨hbase,hap,hF,_hf0,hfg,hAF,hLF,hpairs⟩ := hthree
  unfold ElevenFifthSamePredecessors.FifthHistory at hbase
  obtain ⟨_hA5,_hE6,hEA,hLE,hIncoming,hep,hag,_hel5,_heb4,_hacases⟩ := hbase
  have heg : carry (columnSum e E) E = 1 := hIncoming.2.2.1
  have ha4 := congrArg (fun w : List Nat => w.getD 4 0) hap
  change columnSum a A 4 = 13 at ha4
  have he4 := congrArg (fun w : List Nat => w.getD 4 0) hep
  change columnSum e E 4 = 4 at he4
  have hsignature := of_decide_eq_true
    ((List.all_eq_true.mp retained_signature)
      (wordPrefix (columnSum a A) 5,wordPrefix (columnSum f F) 5) hpairs)
  change columnSum a A 4 = 13 →
    (columnSum f F 4 = 8 ∨ columnSum f F 4 = 17) ∧
    columnSum f F 2 ≠ columnSum f F 3 at hsignature
  obtain ⟨hf4,hfdiff⟩ := hsignature ha4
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
  have hphysical := physical_three_growths_seventh
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hF hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf4 hfdiff ha4 he4 hu5
  exact ⟨hLF,hphysical⟩

theorem actual196_seventh_restriction
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14]) :
    10 ≤ L ∧ (columnSum d L 6 ≤ 3 ∨ columnSum d L 6 = 9) := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hLF,hF7,_hf4,_ha5,_hf5,_ha6,_he5,_he6lo,_he6hi,_hrem,
    hcases,_haLow,_haBack,_heLow,_heBack5,_heBack6⟩ :=
    actual196_same_predecessors_seventh t f a e d F A E L hf ha he hd hL hcurrent
  exact ⟨by omega,hcases⟩

#print axioms physical_three_growths_seventh
#print axioms actual196_same_predecessors_seventh
#print axioms actual196_seventh_restriction
end P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh
