import P196.Actual196BSecondNongrowingRootOneLowFourthRowShape

/-!
The low-zero branch retains a fifth actual predecessor.
Its fourth source prefix [10,3+9*c,12,9,0] has a nongrowing predecessor
with exact prefix [5,1+5*c,16-10*c,4,10*c]. The following zero resolves
the interior-nine ambiguity. The same canonical rows, widths and all
forward coefficients are retained. Independent review and strict execution
remain pending; this does not exclude the entire root family.
-/
namespace Actual196BSecondNongrowingRootOneLowZeroFifthRow

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFourthRowShape

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The following zero rules out the exceptional source nine at the prior column. -/
theorem low_fourth_zero_nongrowing_source
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : NoOverflow [10,3+9*c,12,9,0] s 0 0) :
    s = [5,1+5*c,16-10*c,4,10*c] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (3+9*c) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1+5*c := by omega
  have hport1' : z1 = 1-c := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 (1-c) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 16-10*c := by omega
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hpair : a3 = 4 ∧ a4 = 10*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hy4 hv4 <;>
      constructor <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',hpair.1,hpair.2]

private theorem forward_head_ten_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hhead : nextColumns q K 0 = 10) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 1) (segment q 1 1)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter10 : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter10
    change 19 = q 0 at heq
    omega

/-- The supplied actual-width source is nongrowing and has this exact prefix. -/
theorem low_fourth_zero_forward_source_shape
    (q : Nat → Nat) (K c : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K) (hc : c ≤ 1)
    (hp : wordPrefix (nextColumns q K) 5 = [10,3+9*c,12,9,0]) :
    DecimalDigits.carry q K = 0 ∧
      wordPrefix q 5 = [5,1+5*c,16-10*c,4,10*c] := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have ho := forward_head_ten_nongrowing q K ha (by omega) hhead
  have hno := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hno
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at hno
  rw [hp] at hno
  exact ⟨ho,low_fourth_zero_nongrowing_source c _ hc hno⟩

/-- Preserve the genuine canonical predecessor, exact width and every column. -/
theorem actual_low_fourth_zero_predecessor
    (t L c : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3+9*c,12,9,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [5,1+5*c,16-10*c,4,10*c] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  obtain ⟨ho,hshape⟩ := low_fourth_zero_forward_source_shape
    (columnSum e K) K c (canonical_admissible _ _ _ he) hK hc (himage.trans hp)
  exact ⟨e,K,he,hwidth,hcols,ho,hshape⟩

/-- The original low-zero family has five genuine incoming modes zero,zero,zero,one,zero. -/
theorem actual_low_zero_family_five_step_modes
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,14,10,2,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ f J, Canonical (orbit 196 (t-2)) f J ∧
        nextWidth (columnSum f J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum f J) J i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f J) J = 0 ∧
        wordPrefix (columnSum f J) 5 = [2,8,12,5,0] ∧
        ∃ g H, Canonical (orbit 196 (t-3)) g H ∧
          nextWidth (columnSum g H) H = J ∧
          (∀ i, i < J → nextColumns (columnSum g H) H i = columnSum f J i) ∧
          DecimalDigits.carry (columnSum g H) H = 0 ∧
          wordPrefix (columnSum g H) 5 = [1,4,6,2,10] ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧
            nextWidth (columnSum h N) N = H ∧
            (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
            DecimalDigits.carry (columnSum h N) N = 1 ∧
            ∃ c, c ≤ 1 ∧
              wordPrefix (columnSum h N) 5 = [10,3+9*c,12,9,0] ∧
              ∃ j M, Canonical (orbit 196 (t-5)) j M ∧
                nextWidth (columnSum j M) M = N ∧
                (∀ i, i < N → nextColumns (columnSum j M) M i = columnSum h N i) ∧
                DecimalDigits.carry (columnSum j M) M = 0 ∧
                wordPrefix (columnSum j M) 5 = [5,1+5*c,16-10*c,4,10*c] := by
  have hp0 : wordPrefix (columnSum d L) 5 = [9,14,10,2,4+9*0] := by
    simpa using hp
  obtain ⟨e,K,he,hewidth,hecols,heo,f,J,hf,hfwidth,hfcols,hfo,hF,
      g,H,hg,hgwidth,hgcols,hgo,hG,h,N,hh,hhwidth,hhcols,hho⟩ :=
    actual_low_family_four_step_modes t L 0 d
      (by omega) hL (by decide) hd hp0
  have hKeq : K = L := by simpa [nextWidth,heo] using hewidth
  have hJeq : J = K := by simpa [nextWidth,hfo] using hfwidth
  have hHeq : H = J := by simpa [nextWidth,hgo] using hgwidth
  have hNeq : N+1 = H := by simpa [nextWidth,hho] using hhwidth
  have hF0 : wordPrefix (columnSum f J) 5 = [2,8,12,5,0] := by simpa using hF
  have hG0 : wordPrefix (columnSum g H) 5 = [1,4,6,2,10] := by simpa using hG
  have himage : wordPrefix (nextColumns (columnSum h N) N) 5 =
      wordPrefix (columnSum g H) 5 := by
    rw [prefix_five,prefix_five,
      hhcols 0 (by omega),hhcols 1 (by omega),hhcols 2 (by omega),
      hhcols 3 (by omega),hhcols 4 (by omega)]
  obtain ⟨c,hc,hshape⟩ := low_return_forward_source_shape
    (columnSum h N) N 0 (canonical_admissible _ _ _ hh)
    (by omega) (by decide) hho (himage.trans hG0)
  obtain ⟨j,M,hj,hjwidth,hjcols,hjo,hjshape⟩ :=
    actual_low_fourth_zero_predecessor (t-4) N c h
      (by omega) (by omega) hc hh hshape
  have hjtime : (t-4)-1 = t-5 := by omega
  exact ⟨e,K,he,hewidth,hecols,heo,f,J,hf,hfwidth,hfcols,hfo,hF0,
    g,H,hg,hgwidth,hgcols,hgo,hG0,h,N,hh,hhwidth,hhcols,hho,c,hc,hshape,
    j,M,by simpa only [hjtime] using hj,hjwidth,hjcols,hjo,hjshape⟩

#print axioms low_fourth_zero_nongrowing_source
#print axioms low_fourth_zero_forward_source_shape
#print axioms actual_low_fourth_zero_predecessor
#print axioms actual_low_zero_family_five_step_modes

end Actual196BSecondNongrowingRootOneLowZeroFifthRow
