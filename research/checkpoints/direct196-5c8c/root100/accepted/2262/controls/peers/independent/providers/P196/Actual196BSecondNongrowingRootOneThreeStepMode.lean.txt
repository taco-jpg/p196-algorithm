import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

/-!
Transport five coefficients of the bit family through genuine canonical
predecessors. Retain the initial growing alternative. In the nongrowing
alternative the next mode is also nongrowing and the third equals b3.
Later coefficients remain unrestricted. Independent review and compilation
are pending.
-/
namespace Actual196BSecondNongrowingRootOneThreeStepMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem first_five_witness (b c : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) :
    NoOverflow [9,14,10,2+9*b,4+9*c]
      [4,17,4,11+4*b,10*b+1+5*c] 0 0 := by
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [2+9*b,4+9*c] [11+4*b,10*b+1+5*c] 0 1
  refine NoOverflow.cons (z := b) (by omega) (by omega)
    (by simp only [SevenColumn.carry]; omega)
    (by simp only [SevenColumn.lowDigit]; omega) ?_
  have hcarry : SevenColumn.carry (11+4*b) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  rw [hcarry]
  exact NoOverflow.cons (z := 1-c) (by omega) (by omega)
    (by simp only [SevenColumn.carry]; omega)
    (by
      have hb' : b = 0 ∨ b = 1 := by omega
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide)
    (NoOverflow.nil _ _)

private theorem first_five_unique (b c : Nat) (s : List Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (h : NoOverflow [9,14,10,2+9*b,4+9*c] s 0 0) :
    s = [4,17,4,11+4*b,10*b+1+5*c] := by
  obtain ⟨a,z,r,hs,ha,hz,hcy,hem,tail⟩ := nongrowing_uncons h
  obtain ⟨heqa,heqz,hlow⟩ := nine_zero_ports a z ha hz hcy hem
  rw [hlow,heqz] at tail
  obtain ⟨a2,z2,r2,hs2,ha2,hz2,hcy2,hem2,tail2⟩ :=
    nongrowing_uncons (first_five_witness b c hb hc)
  obtain ⟨heqa2,heqz2,hlow2⟩ := nine_zero_ports a2 z2 ha2 hz2 hcy2 hem2
  rw [hlow2,heqz2] at tail2
  have hsafety : ∀ v, v ∈ [14,10,2+9*b,4+9*c] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  have hr := interior_nongrowing_unique [14,10,2+9*b,4+9*c]
    r r2 0 1 hsafety (by decide) (by decide) tail tail2
  rw [hs,hs2,heqa,heqa2,hr]

private theorem second_five_witness (b c : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) :
    NoOverflow [4,17,4,11+4*b,10*b+1+5*c]
      [2,8,12,5+2*b,5*b+3*c] 0 0 := by
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0)
    (by decide) (by decide) (by decide) (by decide) ?_
  change NoOverflow [11+4*b,10*b+1+5*c] [5+2*b,5*b+3*c] 1 0
  refine NoOverflow.cons (z := 0) (by omega) (by decide)
    (by simp only [SevenColumn.carry]; omega)
    (by simp only [SevenColumn.lowDigit]; omega) ?_
  have hcarry : SevenColumn.carry (5+2*b) 1 = 0 := by
    simp only [SevenColumn.carry]
    omega
  rw [hcarry]
  exact NoOverflow.cons (z := 1-c) (by omega) (by omega)
    (by simp only [SevenColumn.carry]; omega)
    (by
      have hb' : b = 0 ∨ b = 1 := by omega
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide)
    (NoOverflow.nil _ _)

private theorem second_five_unique (b c : Nat) (s : List Nat)
    (hb : b ≤ 1) (hc : c ≤ 1)
    (h : NoOverflow [4,17,4,11+4*b,10*b+1+5*c] s 0 0) :
    s = [2,8,12,5+2*b,5*b+3*c] := by
  have hsafety : ∀ v, v ∈ [4,17,4,11+4*b,10*b+1+5*c] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  exact interior_nongrowing_unique [4,17,4,11+4*b,10*b+1+5*c]
    s [2,8,12,5+2*b,5*b+3*c] 0 0 hsafety (by decide) (by decide)
    h (second_five_witness b c hb hc)


private theorem nongrowing_five_from_actual_columns
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K) (hL : 5 ≤ L)
    (ho : DecimalDigits.carry q K = 0)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i)
    (hp : wordPrefix (columnSum d L) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have hactual := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at hactual
  rw [ho] at hactual
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0
    at hactual
  have himage : wordPrefix (nextColumns q K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  rw [himage,hp] at hactual
  exact hactual

/-- The actual incoming mode of a prefix beginning four,seventeen is nongrowing. -/
theorem actual_four_seventeen_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 4) (h1 : columnSum d L 1 = 17) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 2 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail [nextColumns q K 1] [q 1]
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead : nextColumns q K 0 = 4 := (hcols 0 (by omega)).trans h0
    have hnext : nextColumns q K 1 = 17 := (hcols 1 (by omega)).trans h1
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter4 : 4 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter4
    have hzero : q 0 = 13 := by
      change 13 = q 0 at heq
      exact heq.symm
    rw [hnext,hzero] at htail
    obtain ⟨a,z1,r,_hs,_ha,hz1,hy1,hv1,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 4 1 17 a z1
      (by decide) hz1 hy1 hv1
    omega


/-- A nongrowing immediate mode forces the exact second actual row. -/
theorem actual_family_two_step_transport
    (t L b3 b4 : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,10,2+9*b3,4+9*b4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K = 1 ∨
        (DecimalDigits.carry (columnSum e K) K = 0 ∧
          ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
            nextWidth (columnSum f J) J = K ∧
            (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f J) J = 0 ∧
            wordPrefix (columnSum f J) 5 = [2,8,12,5+2*b3,5*b3+3*b4])) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  have ha := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry (columnSum e K) K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hK : 5 ≤ K := by omega
    have hfirst := nongrowing_five_from_actual_columns (columnSum e K) K L d
      [9,14,10,2+9*b3,4+9*b4] ha hK hL ho hcols hp
    have hA := first_five_unique b3 b4 _ h3 h4 hfirst
    have h0 := congrArg (fun w : List Nat => w.headD 0) hA
    have h1 := congrArg (fun w : List Nat => w.tail.headD 0) hA
    change columnSum e K 0 = 4 at h0
    change columnSum e K 1 = 17 at h1
    obtain ⟨f,J,hf,hfwidth,hfcols,hfo⟩ :=
      actual_four_seventeen_nongrowing_predecessor (t-1) K e
        (by omega) (by omega) he h0 h1
    have hJeq : J = K := by simpa [nextWidth,hfo] using hfwidth
    have hJ : 5 ≤ J := by omega
    have hfa := canonical_admissible _ _ _ hf
    have hsecond := nongrowing_five_from_actual_columns (columnSum f J) J K e
      [4,17,4,11+4*b3,10*b3+1+5*b4] hfa hJ hK hfo hfcols hA
    have hB := second_five_unique b3 b4 _ h3 h4 hsecond
    have hftime : (t-1)-1 = t-2 := by omega
    exact Or.inr ⟨ho,f,J,by simpa only [hftime] using hf,
      hfwidth,hfcols,hfo,hB⟩
  · have hc := DecimalDigits.carry_bounded (columnSum e K) K ha.2.2.1 K
      (Nat.le_refl K)
    exact Or.inl (by omega)

/-- The third incoming mode equals b3 while all three genuine rows are retained. -/
theorem actual_family_three_step_modes
    (t L b3 b4 : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 7 ≤ L) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,10,2+9*b3,4+9*b4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K = 1 ∨
        (DecimalDigits.carry (columnSum e K) K = 0 ∧
          ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
            nextWidth (columnSum f J) J = K ∧
            (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f J) J = 0 ∧
            wordPrefix (columnSum f J) 5 = [2,8,12,5+2*b3,5*b3+3*b4] ∧
            ∃ g H, Canonical (orbit 196 (t-3)) g H ∧
              nextWidth (columnSum g H) H = J ∧
              (∀ i, i < J →
                nextColumns (columnSum g H) H i = columnSum f J i) ∧
              DecimalDigits.carry (columnSum g H) H = b3)) := by
  obtain ⟨e,K,he,hwidth,hcols,hmode⟩ :=
    actual_family_two_step_transport t L b3 b4 d
      (by omega) (by omega) h3 h4 hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hmode with hgrow | ⟨ho,f,J,hf,hfwidth,hfcols,hfo,hB⟩
  · exact Or.inl hgrow
  · refine Or.inr ⟨ho,f,J,hf,hfwidth,hfcols,hfo,hB,?_⟩
    have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hJeq : J = K := by simpa [nextWidth,hfo] using hfwidth
    have hJ : 7 ≤ J := by omega
    have hgtime : (t-2)-1 = t-3 := by omega
    have hbit : b3 = 0 ∨ b3 = 1 := by omega
    rcases hbit with hzero | hone
    · subst b3
      have hp0 : wordPrefix (columnSum f J) 5 = [2,8,12,5,3*b4] := by
        simpa using hB
      obtain ⟨g,H,hg,hgwidth,hgcols,hgo⟩ :=
        actual_two_eight_twelve_five_nongrowing_predecessor
          (t-2) J (3*b4) f (by omega) (by omega) (by omega) hf hp0
      exact ⟨g,H,by simpa only [hgtime] using hg,hgwidth,hgcols,hgo⟩
    · subst b3
      have hp1 : wordPrefix (columnSum f J) 5 = [2,8,12,7,5+3*b4] := by
        simpa using hB
      obtain ⟨g,H,hg,hgwidth,hgcols,hgo⟩ :=
        actual_two_eight_twelve_seven_growing_predecessor
          (t-2) J b4 f (by omega) hJ h4 hf hp1
      exact ⟨g,H,by simpa only [hgtime] using hg,hgwidth,hgcols,hgo⟩

#print axioms actual_four_seventeen_nongrowing_predecessor
#print axioms actual_family_two_step_transport
#print axioms actual_family_three_step_modes

end Actual196BSecondNongrowingRootOneThreeStepMode
