import P196.Direct196Nongrowth.KFourPositiveSecondCore

/-!
Continuation of the retained nongrowing source-four quartet. All ports
are the true recursive carries of B, G, and the growing image E.
The matched-nine interval may repeat; its first departure is retained.
-/
namespace Direct196Nongrowth.KFourPositiveContinuationCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore

set_option autoImplicit false
set_option Elab.async false

structure SameEdges (B G E : Nat → Nat) (U : Nat) : Prop where
  source_admissible : Admissible U B
  middle_admissible : Admissible U G
  source_nongrowing : carry B U=0
  middle_growing : carry G U=1
  source_columns : ∀ i, i<U → nextColumns B U i=G i
  middle_columns : ∀ i, i<U+1 → nextColumns G U i=E i

structure NineCut (B G : Nat → Nat) (U i : Nat) : Prop where
  source_low : carry B i=0
  source_back : backCarry B U i=1
  middle_low : carry G i=1
  middle_back : backCarry G U i=1
  previous_middle : G (i-1)=9

structure NineExit (B G E : Nat → Nat) (U i : Nat) : Prop where
  source_lower : 14≤B i
  source_upper : B i≤18
  source_next_low : carry B (i+1)=1
  middle_lower : 9≤G i
  middle_upper : G i≤17
  middle_next_low : carry G (i+1)=1
  source_balance : G i+20=2*B i+backCarry B U (i+1)
  middle_balance : E i+9=G i
  output_small : E i≤8
  source_next_back_bound : backCarry B U (i+1)≤1
  middle_next_back_bound : backCarry G U (i+1)≤1
  source_fourteen : B i=14 → backCarry B U (i+1)=1 ∧ G i=9
  middle_nine : G i=9 → backCarry G U (i+1)=1

private theorem backward_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    backCarry q L i=(q i+backCarry q L (i+1))/10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hz : carry q L=0) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L i)=
      2*q i+carry q i+backCarry q L (i+1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L-(i+1)=L-1-i := by omega
  simpa only [backCarry, idx] using h

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1))=
      q i+q (i-1)+carry q i+backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have idx : L-(i-1)=L-i+1 := by omega
  simpa only [backCarry, idx] using h

private theorem previous_middle_back (B G : Nat → Nat) (U i : Nat)
    (ha : Admissible U G) (hi0 : 0<i) (hi : i<U)
    (hs : NineCut B G U i) : backCarry G U (i-1)=1 := by
  have h := backward_step G U (i-1) ha (by omega)
  have idx : i-1+1=i := by omega
  rw [idx, hs.previous_middle, hs.middle_back] at h
  exact h

/-- The same source-nine state renews physically at the next cut and
emits an exact zero in E. No independent reflected bit is selected. -/
theorem nine_cut_continue (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : NineCut B G U i) (h9 : B i=9) :
    NineCut B G U (i+1) ∧ G i=9 ∧ E i=0 := by
  have bbit := backCarry_bounded B U (i+1) hC.source_admissible.2.2.1
  have gbbit := backCarry_bounded G U (i+1) hC.middle_admissible.2.2.1
  have br := backward_step B U i hC.source_admissible hi
  rw [hs.source_back, h9] at br
  have bn : backCarry B U (i+1)=1 := by omega
  have bl : carry B (i+1)=0 := by
    change (B i+carry B i)/10=0
    rw [h9, hs.source_low]
  have bg := nongrowing_balance B U i hC.source_admissible hi hC.source_nongrowing
  rw [hC.source_columns i hi, bl, hs.source_back, h9, hs.source_low, bn] at bg
  have g9 : G i=9 := by omega
  have gr := backward_step G U i hC.middle_admissible hi
  rw [hs.middle_back, g9] at gr
  have gn : backCarry G U (i+1)=1 := by omega
  have gl : carry G (i+1)=1 := by
    change (G i+carry G i)/10=1
    rw [g9, hs.middle_low]
  have gb := previous_middle_back B G U i hC.middle_admissible hi0 hi hs
  have ge := growing_balance G U i hC.middle_admissible hi0 hi hC.middle_growing
  rw [hC.middle_columns i (by omega), gl, gb, g9,
    hs.previous_middle, hs.middle_low, hs.middle_back] at ge
  refine ⟨⟨bl, bn, gl, gn, ?_⟩, g9, by omega⟩
  simpa only [Nat.add_sub_cancel] using g9

/-- Every genuine departure from that same cut has source14..18 and a
low emitted E coefficient. Both physical reflected exit bits remain. -/
theorem nine_cut_depart (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : NineCut B G U i) (hne : B i≠9) : NineExit B G E U i := by
  have bB := hC.source_admissible.2.2.1 i hi
  have bbit := backCarry_bounded B U (i+1) hC.source_admissible.2.2.1
  have gbit := backCarry_bounded G U (i+1) hC.middle_admissible.2.2.1
  have br := backward_step B U i hC.source_admissible hi
  rw [hs.source_back] at br
  have blo : 10≤B i := by omega
  have bl : carry B (i+1)=1 := by
    change (B i+carry B i)/10=1
    rw [hs.source_low]
    omega
  have bg := nongrowing_balance B U i hC.source_admissible hi hC.source_nongrowing
  rw [hC.source_columns i hi, bl, hs.source_back, hs.source_low] at bg
  have bg' : G i+20=2*B i+backCarry B U (i+1) := by omega
  have gr := backward_step G U i hC.middle_admissible hi
  rw [hs.middle_back] at gr
  have gLo : 9≤G i := by omega
  have bLo : 14≤B i := by omega
  have gHi : G i≤17 := by omega
  have gl : carry G (i+1)=1 := by
    change (G i+carry G i)/10=1
    rw [hs.middle_low]
    omega
  have gb := previous_middle_back B G U i hC.middle_admissible hi0 hi hs
  have ge := growing_balance G U i hC.middle_admissible hi0 hi hC.middle_growing
  rw [hC.middle_columns i (by omega), gl, gb,
    hs.previous_middle, hs.middle_low, hs.middle_back] at ge
  have ge' : E i+9=G i := by omega
  exact ⟨bLo, bB, bl, gLo, gHi, gl, bg', ge', by omega, bbit, gbit,
    by intro hb; omega, by intro hg; omega⟩

/-- Induction over any valid interval of source nines, not a fixed width
catalogue. The same cut and exact E-zero interval are preserved. -/
theorem nine_band_walk (B G E : Nat → Nat) (U a n : Nat)
    (hC : SameEdges B G E U) (ha : 0<a) (hs : NineCut B G U a)
    (hroom : a+n≤U) (hband : ∀ k, a≤k → k<a+n → B k=9) :
    NineCut B G U (a+n) ∧ (∀ k, a≤k → k<a+n → E k=0) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro k hk hk'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut, hearly⟩ := ih (by omega) (by
        intro k hk hk'; exact hband k hk (by omega))
      obtain ⟨hnext, hnine, hzero⟩ := nine_cut_continue B G E U (a+n) hC
        (by omega) (by omega) hcut (hband (a+n) (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro k hk hk'
        by_cases hlt : k<a+n
        · exact hearly k hk hlt
        · have heq : k=a+n := by omega
          simpa only [heq] using hzero

private theorem first_not_nine (B : Nat → Nat) (a n : Nat)
    (hstop : B (a+n)≠9) :
    ∃ j, a≤j ∧ j≤a+n ∧ B j≠9 ∧ (∀ k, a≤k → k<j → B k=9) := by
  induction n generalizing a with
  | zero =>
      refine ⟨a, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hstop
      · intro k hk hk'; omega
  | succ n ih =>
      by_cases hfirst : B a=9
      · have hlast : B (a+1+n)≠9 := by
          have heq : a+1+n=a+(n+1) := by omega
          simpa only [heq] using hstop
        obtain ⟨j, hj0, hj1, hne, hprior⟩ := ih (a+1) hlast
        refine ⟨j, by omega, by omega, hne, ?_⟩
        intro k hk hk'
        by_cases heq : k=a
        · simpa only [heq] using hfirst
        · exact hprior k (by omega) hk'
      · exact ⟨a, by omega, by omega, hfirst, by intro k hk hk'; omega⟩

/-- The nongrowing-nine branch has an actual first departure. Its minimal
interval and both physical exit ports belong to the supplied B/G/E. -/
theorem first_nine_departure (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hB0 : B 0=5)
    (hB2 : B 2=9) (hs : NineCut B G U 2) :
    ∃ j, 3≤j ∧ j<U ∧ (∀ k, 2≤k → k<j → B k=9) ∧
      (∀ k, 2≤k → k<j → E k=0) ∧ NineCut B G U j ∧ NineExit B G E U j := by
  have sym := hC.source_admissible.2.2.2.1 0 (by omega)
  simp only [Nat.sub_zero] at sym
  have last : B (U-1)≠9 := by omega
  have idx : 2+(U-3)=U-1 := by omega
  obtain ⟨j, hj0, hj1, hne, hband⟩ := first_not_nine B 2 (U-3) (by
    simpa only [idx] using last)
  have hj3 : 3≤j := by
    by_cases heq : j=2
    · have h9 : B j=9 := by simpa only [heq] using hB2
      exact False.elim (hne h9)
    · omega
  have hju : j<U := by omega
  have ji : 2+(j-2)=j := by omega
  have walk := nine_band_walk B G E U 2 (j-2) hC (by omega) hs
    (by omega) (by intro k hk hk'; exact hband k hk (by omega))
  rw [ji] at walk
  exact ⟨j, hj3, hju, hband, walk.2, walk.1,
    nine_cut_depart B G E U j hC (by omega) hju walk.1 hne⟩

/-- The first-hit high witness lies strictly after the entire low E
interval, on the same reflected left half. This rules out a central
departure, while preserving arbitrarily long earlier nine intervals. -/
theorem first_nine_departure_before_high (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hB0 : B 0=5)
    (hB2 : B 2=9) (hs : NineCut B G U 2)
    (haE : Admissible (U+1) E) (hE0 : E 0=1) (hE1 : E 1=1)
    (hhigh : ∃ i, i<U+1 ∧ 10≤E i) :
    ∃ j k, 3≤j ∧ j<U ∧ 2*j+2≤U ∧
      (∀ r, 2≤r → r<j → B r=9) ∧
      (∀ r, 2≤r → r<j → E r=0) ∧
      NineCut B G U j ∧ NineExit B G E U j ∧
      j+1≤k ∧ k<U+1 ∧ 2*k<U+1 ∧ 10≤E k := by
  obtain ⟨j, hj3, hju, hBband, hEband, hcut, hexit⟩ :=
    first_nine_departure B G E U hC hU hB0 hB2 hs
  obtain ⟨i, hi, hh⟩ := hhigh
  have hleft : ∃ k, k<U+1 ∧ 2*k<U+1 ∧ 10≤E k := by
    by_cases hleft : 2*i<U+1
    · exact ⟨i, hi, hleft, hh⟩
    · have sym := haE.2.2.2.1 i hi
      have idx : U+1-1-i=U-i := by omega
      rw [idx] at sym
      exact ⟨U-i, by omega, by omega, by omega⟩
  obtain ⟨k, hk, hhalf, hlarge⟩ := hleft
  have hjk : j+1≤k := by
    by_cases hafter : j<k
    · omega
    · have hsmall : E k≤9 := by
        by_cases hk0 : k=0
        · simpa only [hk0, hE0] using (show (1:Nat)≤9 by omega)
        · by_cases hk1 : k=1
          · simpa only [hk1, hE1] using (show (1:Nat)≤9 by omega)
          · by_cases hkj : k=j
            · rw [hkj]; exact Nat.le_trans hexit.output_small (by omega)
            · have hz := hEband k (by omega) (by omega)
              omega
      omega
  exact ⟨j, k, hj3, hju, by omega, hBband, hEband, hcut, hexit,
    hjk, hk, hhalf, hlarge⟩

/-- At any reset cut with source1 and zero low E/F/H plus zero reflected
E/F ports, the next source coefficient is at most3. This is an indexed
two-cell statement, not a separately assumed next-coefficient bound. -/
theorem one_reset_next_small (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hroom : i+1<L)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0)
    (hql : carry q i=0) (hqb : backCarry q L i=0)
    (hfl : carry (row1 q L) i=0) (hfb : backCarry (row1 q L) L i=0)
    (hhl : carry (row2 q L) i=0) (h1 : q i=1)
    (hfinal : ∀ j, j<L → row3 q L j≤9) : q (i+1)≤3 := by
  have haF : Admissible L (row1 q L) := by
    simpa only [nextWidth, hc0, if_true, row1] using
      NormalizationBridge.admissible_next q L ha
  have haH : Admissible L (row2 q L) := by
    simpa only [nextWidth, hc1, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L haF
  have qa := backCarry_bounded q L (i+1) ha.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i+1) haF.2.2.1
  have ha' := backCarry_bounded (row2 q L) L (i+1) haH.2.2.1
  have ql : carry q (i+1)=0 := by
    change (q i+carry q i)/10=0
    rw [h1, hql]
  have qc := nongrowing_balance q L i ha (by omega) hc0
  rw [ql, hqb, h1, hql] at qc
  have fvalue : row1 q L i=2+backCarry q L (i+1) := by
    change row1 q L i+10*(0+0)=2*1+0+backCarry q L (i+1) at qc
    omega
  have fbound : row1 q L i≤3 := by omega
  have fl : carry (row1 q L) (i+1)=0 := by
    change (row1 q L i+carry (row1 q L) i)/10=0
    rw [hfl]
    omega
  have fc := nongrowing_balance (row1 q L) L i haF (by omega) hc1
  rw [fl, hfb, hfl] at fc
  have hvalue : row2 q L i=2*row1 q L i+backCarry (row1 q L) L (i+1) := by
    change row2 q L i+10*(0+0)=2*row1 q L i+0+backCarry (row1 q L) L (i+1) at fc
    omega
  have hbound : row2 q L i≤7 := by omega
  have hl : carry (row2 q L) (i+1)=0 := by
    change (row2 q L i+carry (row2 q L) i)/10=0
    rw [hhl]
    omega
  have hr := backward_step (row2 q L) L i haH (by omega)
  have hb : backCarry (row2 q L) L i=0 := by omega
  have hcell := nongrowing_balance (row2 q L) L i haH (by omega) hc2
  rw [hl, hb, hhl] at hcell
  have hD := hfinal i (by omega)
  change row3 q L i+10*(0+0)=2*row2 q L i+0+backCarry (row2 q L) L (i+1) at hcell
  have qback : backCarry q L (i+1)=0 := by omega
  have fback : backCarry (row1 q L) L (i+1)=0 := by omega
  have qb := backCarry_bounded q L (i+1+1) ha.2.2.1
  have fb := backCarry_bounded (row1 q L) L (i+1+1) haF.2.2.1
  have hb' := backCarry_bounded (row2 q L) L (i+1+1) haH.2.2.1
  have qnext := backward_step q L (i+1) ha hroom
  rw [qback] at qnext
  have qnextB : q (i+1)≤9 := by omega
  have ql' : carry q (i+1+1)=0 := by
    change (q (i+1)+carry q (i+1))/10=0
    rw [ql]
    omega
  have qc' := nongrowing_balance q L (i+1) ha hroom hc0
  rw [ql', qback, ql] at qc'
  have fnext := backward_step (row1 q L) L (i+1) haF hroom
  rw [fback] at fnext
  have fnextB : row1 q L (i+1)≤9 := by omega
  have fl' : carry (row1 q L) (i+1+1)=0 := by
    change (row1 q L (i+1)+carry (row1 q L) (i+1))/10=0
    rw [fl]
    omega
  have fc' := nongrowing_balance (row1 q L) L (i+1) haF hroom hc1
  rw [fl', fback, fl] at fc'
  have hnextLow := carry_bounded (row2 q L) L haH.2.2.1 (i+1+1) (by omega)
  have hcell' := nongrowing_balance (row2 q L) L (i+1) haH hroom hc2
  rw [hl] at hcell'
  have hD' := hfinal (i+1) hroom
  change row1 q L (i+1)+10*(0+0)=2*q (i+1)+0+backCarry q L (i+1+1) at qc'
  change row2 q L (i+1)+10*(0+0)=2*row1 q L (i+1)+0+backCarry (row1 q L) L (i+1+1) at fc'
  change row3 q L (i+1)+10*(carry (row2 q L) (i+1+1)+backCarry (row2 q L) L (i+1))=
    2*row2 q L (i+1)+0+backCarry (row2 q L) L (i+1+1) at hcell'
  omega

structure FourteenNext (B G E : Nat → Nat) (U : Nat) : Prop where
  source_lower : 14≤B 3
  source_upper : B 3≤18
  source_low4 : carry B 4=1
  middle_low4 : carry G 4=1
  middle_back3 : backCarry G U 3=1
  middle_lower : 9≤G 3
  middle_upper : G 3≤18
  source_balance : G 3+20=2*B 3+1+backCarry B U 4
  middle_balance : E 3+9=G 3
  output_small : E 3≤9
  source_back4_bound : backCarry B U 4≤1
  middle_back4_bound : backCarry G U 4≤1
  middle_nine : G 3=9 → B 3=14 ∧ backCarry B U 4=0 ∧ backCarry G U 4=1

/-- The source14/G9 member of the quartet forces another source at least14.
Its next reflected source bit remains free except in the exact G3=9 case. -/
theorem fourteen_next (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 4≤U)
    (hBl : carry B 3=1) (hBb : backCarry B U 3=1)
    (hG2 : G 2=9) (hGl : carry G 3=1)
    (hGb : backCarry G U 2=1) : FourteenNext B G E U := by
  have bB := hC.source_admissible.2.2.1 3 (by omega)
  have bb := backCarry_bounded B U 4 hC.source_admissible.2.2.1
  have gb := backCarry_bounded G U 4 hC.middle_admissible.2.2.1
  have gb3 := backCarry_bounded G U 3 hC.middle_admissible.2.2.1
  have br := backward_step B U 3 hC.source_admissible (by omega)
  simp only [Nat.reduceAdd, hBb] at br
  have bLo : 9≤B 3 := by omega
  have bl4 : carry B 4=1 := by
    change (B 3+carry B 3)/10=1
    rw [hBl]
    omega
  have gr2 := backward_step G U 2 hC.middle_admissible (by omega)
  simp only [Nat.reduceAdd, hG2, hGb] at gr2
  have gback : backCarry G U 3=1 := by omega
  have gr3 := backward_step G U 3 hC.middle_admissible (by omega)
  simp only [Nat.reduceAdd, gback] at gr3
  have gLo : 9≤G 3 := by omega
  have bc := nongrowing_balance B U 3 hC.source_admissible (by omega) hC.source_nongrowing
  simp only [Nat.reduceAdd, hC.source_columns 3 (by omega), bl4, hBb, hBl] at bc
  have b14 : 14≤B 3 := by omega
  have gHi : G 3≤18 := by omega
  have gl4 : carry G 4=1 := by
    change (G 3+carry G 3)/10=1
    rw [hGl]
    omega
  have gc := growing_balance G U 3 hC.middle_admissible (by omega) (by omega) hC.middle_growing
  simp only [Nat.reduceAdd, Nat.reduceSub, hC.middle_columns 3 (by omega),
    gl4, hGb, hG2, hGl, gback] at gc
  exact ⟨b14, bB, bl4, gl4, gback, gLo, gHi, by omega, by omega,
    by omega, bb, gb, by intro hg; omega⟩

/-- Four successor families for B2=15 with reflected cut3=0.
The G3=9 reflected bit is explicitly free in both source4/source9 cases. -/
def FifteenZeroNext (B G E : Nat → Nat) (U : Nat) : Prop :=
  (backCarry B U 4≤1 ∧ backCarry G U 3≤1 ∧ backCarry G U 4≤1) ∧
  ((B 3=0 ∧ carry B 4=0 ∧ G 3=1+backCarry B U 4 ∧
    backCarry G U 3=0 ∧ carry G 4=0 ∧ E 3=2+backCarry B U 4) ∨
  (B 3=4 ∧ carry B 4=0 ∧ G 3=9+backCarry B U 4 ∧
    carry G 4=1 ∧ E 3=backCarry B U 4+backCarry G U 3 ∧
    (backCarry B U 4=1 → backCarry G U 3=1) ∧
    (backCarry B U 4=0 → backCarry G U 4=backCarry G U 3)) ∨
  (B 3=5 ∧ backCarry B U 4=0 ∧ carry B 4=0 ∧ G 3=11 ∧
    backCarry G U 3=1 ∧ carry G 4=1 ∧ E 3=3) ∨
  (B 3=9 ∧ backCarry B U 4=0 ∧ carry B 4=1 ∧ G 3=9 ∧
    carry G 4=1 ∧ E 3=backCarry G U 3 ∧
    backCarry G U 4=backCarry G U 3))

private theorem binary (a : Nat) (h : a≤1) : a=0 ∨ a=1 := by omega

/-- Convert one genuine decimal quotient into its two linear bounds. -/
private theorem scalar_quotient_interval (n q : Nat) (hq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have hm := Nat.mod_lt n (by decide : 0<10)
  have he := Nat.mod_add_div n 10
  rw [← hq] at he
  omega

/-- The four families are constructed in a scalar context. The two
reflected source-nine orientations remain distinct through a=(g+s)/10. -/
private theorem scalar_fifteen_zero_next (x r g s a bl gl e : Nat)
    (hr : r≤1) (hs : s≤1) (ha : a≤1) (hgl : gl≤1) (he : e≤3)
    (hxq : 0=(x+r)/10) (hbl : bl=(x+1)/10)
    (haq : a=(g+s)/10) (hglq : gl=(g+1)/10)
    (hsource : g+10*(bl+0)=2*x+1+r)
    (himage : e+10*(gl+1)=g+10+1+a) :
    (x=0 ∧ bl=0 ∧ g=1+r ∧ a=0 ∧ gl=0 ∧ e=2+r) ∨
    (x=4 ∧ bl=0 ∧ g=9+r ∧ gl=1 ∧ e=r+a ∧
      (r=1 → a=1) ∧ (r=0 → s=a)) ∨
    (x=5 ∧ r=0 ∧ bl=0 ∧ g=11 ∧ a=1 ∧ gl=1 ∧ e=3) ∨
    (x=9 ∧ r=0 ∧ bl=1 ∧ g=9 ∧ gl=1 ∧ e=a ∧ s=a) := by
  obtain ⟨_hxlo, hxhi⟩ := scalar_quotient_interval (x+r) 0 hxq
  obtain ⟨hblo, hbhi⟩ := scalar_quotient_interval (x+1) bl hbl
  obtain ⟨halo, hahi⟩ := scalar_quotient_interval (g+s) a haq
  obtain ⟨hglo, hghi⟩ := scalar_quotient_interval (g+1) gl hglq
  clear hxq hbl haq hglq
  have hx9 : x≤9 := by omega
  by_cases hx : x=9
  · have hr0 : r=0 := by omega
    have hbl1 : bl=1 := by omega
    have hg9 : g=9 := by omega
    have hgl1 : gl=1 := by omega
    have hsa : s=a := by omega
    have hea : e=a := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hx, hr0, hbl1, hg9, hgl1, hea, hsa⟩))
  · have hx8 : x≤8 := by omega
    have hbl0 : bl=0 := by omega
    rcases binary gl hgl with hgl0 | hgl1
    · have hx0 : x=0 := by omega
      have hg : g=1+r := by omega
      have ha0 : a=0 := by omega
      have heq : e=2+r := by omega
      exact Or.inl ⟨hx0, hbl0, hg, ha0, hgl0, heq⟩
    · have hg9 : 9≤g := by omega
      have hga : g+a≤12 := by omega
      have hx45 : x=4 ∨ x=5 := by omega
      rcases hx45 with hx4 | hx5
      · have hg : g=9+r := by omega
        have heq : e=r+a := by omega
        have hr1 : r=1 → a=1 := by intro h; omega
        have hr0 : r=0 → s=a := by intro h; omega
        exact Or.inr (Or.inl ⟨hx4, hbl0, hg, hgl1, heq, hr1, hr0⟩)
      · have ha1 : a=1 := by omega
        have hr0 : r=0 := by omega
        have hg11 : g=11 := by omega
        have he3 : e=3 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hx5, hr0, hbl0, hg11, ha1, hgl1, he3⟩))

/-- Pull the newly forced E3≤3 back through both SAME physical maps.
In particular B3 cannot be1/2/3/6/7/8 in this one retained branch. -/
theorem fifteen_zero_next (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 4≤U)
    (hBl : carry B 3=1) (hBb : backCarry B U 3=0)
    (hG2 : G 2=10) (hGl : carry G 3=1)
    (hGb : backCarry G U 2=1) (hE : E 3≤3) : FifteenZeroNext B G E U := by
  have h3 : 3<U := Nat.lt_of_lt_of_le (by decide : 3<4) hU
  have h3next : 3<U+1 := Nat.lt_trans h3 (Nat.lt_succ_self U)
  have bb := backCarry_bounded B U 4 hC.source_admissible.2.2.1
  have gb := backCarry_bounded G U 4 hC.middle_admissible.2.2.1
  have gb3 := backCarry_bounded G U 3 hC.middle_admissible.2.2.1
  have gl4B := carry_bounded G U hC.middle_admissible.2.2.1 4 hU
  have br := backward_step B U 3 hC.source_admissible h3
  simp only [Nat.reduceAdd, hBb] at br
  have bl4 : carry B 4=(B 3+1)/10 := by
    change (B 3+carry B 3)/10=(B 3+1)/10
    rw [hBl]
  have gr3 := backward_step G U 3 hC.middle_admissible h3
  simp only [Nat.reduceAdd] at gr3
  have gl4 : carry G 4=(G 3+1)/10 := by
    change (G 3+carry G 3)/10=(G 3+1)/10
    rw [hGl]
  have bc := nongrowing_balance B U 3 hC.source_admissible h3 hC.source_nongrowing
  simp only [Nat.reduceAdd, hC.source_columns 3 h3, hBb, hBl] at bc
  have gc := growing_balance G U 3 hC.middle_admissible (by decide : 0<3) h3 hC.middle_growing
  simp only [Nat.reduceAdd, Nat.reduceSub, hC.middle_columns 3 h3next,
    hGb, hG2, hGl] at gc
  have hcases := scalar_fifteen_zero_next
    (B 3) (backCarry B U 4) (G 3) (backCarry G U 4) (backCarry G U 3)
    (carry B 4) (carry G 4) (E 3)
    bb gb gb3 gl4B hE br bl4 gr3 gl4 bc gc
  unfold FifteenZeroNext
  exact ⟨⟨bb, gb3, gb⟩, hcases⟩

#print axioms nine_cut_continue
#print axioms nine_cut_depart
#print axioms nine_band_walk
#print axioms first_nine_departure
#print axioms first_nine_departure_before_high
#print axioms one_reset_next_small
#print axioms fourteen_next
#print axioms fifteen_zero_next

end Direct196Nongrowth.KFourPositiveContinuationCore
