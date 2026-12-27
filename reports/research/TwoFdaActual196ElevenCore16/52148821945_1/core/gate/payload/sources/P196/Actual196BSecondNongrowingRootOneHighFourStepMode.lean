import P196.Actual196BSecondNongrowingRootOneThreeStepMode

/-!
The complementary high branch retains four actual predecessor rows.
After the first two nongrowing steps, the third incoming mode is growing.
Its source begins with eleven, forcing the fourth incoming mode nongrowing.

The four intermediate carry bits and all five source coefficients are retained.
The initial growing alternative is kept. No local witness is substituted for
an actual canonical predecessor. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneHighFourStepMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneThreeStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Four exact source coefficients retain their original adjacent carry bits. -/
theorem high_return_growing_source
    (b : Nat) (s : List Nat) (hb : b ≤ 1)
    (h : OverflowTail [8,12,7,5+3*b] s 11 1 1) :
    ∃ c1 c2 c3 c4, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1 ∧
      s = [6+9*c1,6+9*c2,1+9*c3,4+3*b+9*c4] := by
  obtain ⟨a1,z1,s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hr1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a1 z1 u1
    (by decide) (by decide) (by decide) ha1 hz1 hu1 hy1 hv1 hr1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hr2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 6 z1 a2 z2 u2
    (by decide) (by decide) hz1 ha2 hz2 hu2 hy2 hv2 hr2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hr3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 6 1 z2 a3 z3 u3
    (by decide) (by decide) hz2 ha3 hz3 hu3 hy3 hv3 hr3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨u4,hu4,hr4⟩ := tail4.outer_carry
  have hv4' : 1+(4+3*b) =
      lowDigit a4 z3 + lowDigit (1+9*z3) z4 := by omega
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 1 (4+3*b) z3 a4 z4 u4
    (by omega) (by omega) hz3 ha4 hz4 hu4 hy4 hv4' hr4
  have hs4nil : s4 = [] := by
    cases tail4
    rfl
  refine ⟨z1,z2,z3,z4,by omega,by omega,by omega,by omega,?_⟩
  rw [hs1,hs2,hs3,hs4,hs4nil,heq1,heq2,heq3,heq4]

/-- The growing source of the high return begins with eleven. -/
theorem high_return_forward_source_shape
    (q : Nat → Nat) (K b : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K) (hb : b ≤ 1)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [2,8,12,7,5+3*b]) :
    ∃ c1 c2 c3 c4, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1 ∧
      wordPrefix q 5 = [11,6+9*c1,6+9*c2,1+9*c3,4+3*b+9*c4] := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 2 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter2 : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    exact houter
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter2
  have hzero : q 0 = 11 := by
    change 11 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [8,12,7,5+3*b] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨c1,c2,c3,c4,hc1,hc2,hc3,hc4,hsource⟩ :=
    high_return_growing_source b (segment q 1 4) hb htail
  refine ⟨c1,c2,c3,c4,hc1,hc2,hc3,hc4,?_⟩
  change q 0 :: segment q 1 4 = [11,6+9*c1,6+9*c2,1+9*c3,4+3*b+9*c4]
  rw [hzero,hsource]

private theorem forward_head_eleven_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : nextColumns q K 0 = 11) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at houter
    omega

/-- The same high-return row has a growing then nongrowing actual ancestry. -/
theorem actual_high_return_two_predecessors
    (t L b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 7 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,12,7,5+3*b]) :
    ∃ g H, Canonical (orbit 196 (t-1)) g H ∧
      nextWidth (columnSum g H) H = L ∧
      (∀ i, i < L → nextColumns (columnSum g H) H i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum g H) H = 1 ∧
      (∃ c1 c2 c3 c4, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1 ∧
        wordPrefix (columnSum g H) 5 =
          [11,6+9*c1,6+9*c2,1+9*c3,4+3*b+9*c4]) ∧
      ∃ h N, Canonical (orbit 196 (t-2)) h N ∧
        nextWidth (columnSum h N) N = H ∧
        (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
        DecimalDigits.carry (columnSum h N) N = 0 := by
  obtain ⟨g,H,hg,hwidth,hcols,hgo⟩ :=
    actual_two_eight_twelve_seven_growing_predecessor t L b d ht hL hb hd hp
  have ha := canonical_admissible _ _ _ hg
  have hmax : nextWidth (columnSum g H) H ≤ H+1 := by
    unfold nextWidth
    split <;> omega
  have hH : 6 ≤ H := by omega
  have himage : wordPrefix (nextColumns (columnSum g H) H) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]
  obtain ⟨c1,c2,c3,c4,hc1,hc2,hc3,hc4,hshape⟩ :=
    high_return_forward_source_shape (columnSum g H) H b ha
      (by omega) hb hgo (himage.trans hp)
  have hhead := congrArg (fun w : List Nat => w.headD 0) hshape
  change columnSum g H 0 = 11 at hhead
  obtain ⟨h,N,hh,hhwidth,hhcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) H g (by omega) hg
  have hha := canonical_admissible _ _ _ hh
  have hhhead : nextColumns (columnSum h N) N 0 = 11 :=
    (hhcols 0 (by omega)).trans hhead
  have hho := forward_head_eleven_nongrowing (columnSum h N) N hha hhhead
  have hhtime : (t-1)-1 = t-2 := by omega
  exact ⟨g,H,hg,hwidth,hcols,hgo,
    ⟨c1,c2,c3,c4,hc1,hc2,hc3,hc4,hshape⟩,
    h,N,by simpa only [hhtime] using hh,hhwidth,hhcols,hho⟩

/-- Retain the first growing alternative or the exact four modes zero,zero,one,zero. -/
theorem actual_high_family_four_step_modes
    (t L b : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 7 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,10,11,4+9*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K = 1 ∨
        (DecimalDigits.carry (columnSum e K) K = 0 ∧
          ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
            nextWidth (columnSum f J) J = K ∧
            (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f J) J = 0 ∧
            wordPrefix (columnSum f J) 5 = [2,8,12,7,5+3*b] ∧
            ∃ g H, Canonical (orbit 196 (t-3)) g H ∧
              nextWidth (columnSum g H) H = J ∧
              (∀ i, i < J →
                nextColumns (columnSum g H) H i = columnSum f J i) ∧
              DecimalDigits.carry (columnSum g H) H = 1 ∧
              (∃ c1 c2 c3 c4, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧ c4 ≤ 1 ∧
                wordPrefix (columnSum g H) 5 =
                  [11,6+9*c1,6+9*c2,1+9*c3,4+3*b+9*c4]) ∧
              ∃ h N, Canonical (orbit 196 (t-4)) h N ∧
                nextWidth (columnSum h N) N = H ∧
                (∀ i, i < H →
                  nextColumns (columnSum h N) N i = columnSum g H i) ∧
                DecimalDigits.carry (columnSum h N) N = 0)) := by
  have hp1 : wordPrefix (columnSum d L) 5 = [9,14,10,2+9*1,4+9*b] := by
    simpa using hp
  obtain ⟨e,K,he,hwidth,hcols,hmode⟩ :=
    actual_family_two_step_transport t L 1 b d
      (by omega) (by omega) (by decide) hb hd hp1
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hmode with hgrow | ⟨ho,f,J,hf,hfwidth,hfcols,hfo,hB⟩
  · exact Or.inl hgrow
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hJeq : J = K := by simpa [nextWidth,hfo] using hfwidth
    have hB1 : wordPrefix (columnSum f J) 5 = [2,8,12,7,5+3*b] := by
      simpa using hB
    obtain ⟨g,H,hg,hgwidth,hgcols,hgo,hshape,h,N,hh,hhwidth,hhcols,hho⟩ :=
      actual_high_return_two_predecessors (t-2) J b f
        (by omega) (by omega) hb hf hB1
    have hgtime : (t-2)-1 = t-3 := by omega
    have hhtime : (t-2)-2 = t-4 := by omega
    exact Or.inr ⟨ho,f,J,hf,hfwidth,hfcols,hfo,hB1,
      g,H,by simpa only [hgtime] using hg,hgwidth,hgcols,hgo,hshape,
      h,N,by simpa only [hhtime] using hh,hhwidth,hhcols,hho⟩

#print axioms high_return_growing_source
#print axioms high_return_forward_source_shape
#print axioms actual_high_return_two_predecessors
#print axioms actual_high_family_four_step_modes

end Actual196BSecondNongrowingRootOneHighFourStepMode
