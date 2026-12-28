import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
import P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort

/-!
Refine only the third-growing alternative of the same actual zero-port history.
The same growing row has prefix [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k].
Its own actual predecessor is nongrowing; the existing public [11,17]
obstruction removes the first extra carry bit. All other bits, all full
forward links, the third-nongrowing branch, and the initial-growing branch
are retained. Four private structural utilities below are exact attributed
copies from the current BZeroTailModes source. No inverse queries or finite
census is used. Source review and strict compilation remain required.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

theorem two_ten_fourteen_growing_source
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (s : List Nat)
    (h : OverflowTail [10,14,11+2*r,5+5*r+3*z] s 11 1 1) :
    ∃ u v w k, u < 2 ∧ v < 2 ∧ w < 2 ∧ k < 2 ∧
      s = [8+9*u,6+9*v,5+2*r+9*w,3*r+3*z+9*k] := by
  obtain ⟨a1,c1,_s1,hs1,ha1,hc1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 8 1 a1 c1 u1
    (by decide) (by decide) (by decide) ha1 hc1 hu1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,c2,_s2,hs2,ha2,hc2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 8 6 c1 a2 c2 u2
    (by decide) (by decide) hc1 ha2 hc2 hu2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,c3,_s3,hs3,ha3,hc3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
  have hv3' : 6+(5+2*r) = lowDigit a3 c2 + lowDigit (6+9*c2) c3 := by
    omega
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 6 (5+2*r) c2 a3 c3 u3
    (by omega) (by omega) hc2 ha3 hc3 hu3 hy3 hv3' hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,c4,_s4,hs4,ha4,hc4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨u4,hu4,hrev4⟩ := tail4.outer_carry
  have heq4 : a4 = 3*r+3*z+9*c4 := by
    by_cases hb : 3*r+3*z = 0
    · have hv4' : 5+2*r = lowDigit a4 c3 + lowDigit (5+2*r+9*c3) c4 := by
        omega
      obtain ⟨heq4',_hlow4⟩ := growing_zero_balance (5+2*r) c3 a4 c4 u4
        hc3 ha4 hc4 hu4 hy4 hv4' hrev4
      omega
    · have hv4' : (5+2*r)+(3*r+3*z) =
          lowDigit a4 c3 + lowDigit (5+2*r+9*c3) c4 := by
        omega
      exact (growing_source_balance (5+2*r) (3*r+3*z) c3 a4 c4 u4
        (by omega) (by omega) hc3 ha4 hc4 hu4 hy4 hv4' hrev4).1
  cases tail4
  refine ⟨c1,c2,c3,c4,hc1,hc2,hc3,hc4,?_⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

theorem two_ten_fourteen_growing_five_source
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [2,10,14,11+2*r,5+5*r+3*z]) :
    ∃ u v w k, u < 2 ∧ v < 2 ∧ w < 2 ∧ k < 2 ∧
      wordPrefix q 5 = [11,8+9*u,6+9*v,5+2*r+9*w,3*r+3*z+9*k] := by
  obtain ⟨hzero,htail⟩ := growing_five_frame
    2 10 14 (11+2*r) (5+5*r+3*z) (by decide) (by decide)
    q K ha hK ho hp
  obtain ⟨u,v,w,k,hu,hv,hw,hk,hs⟩ :=
    two_ten_fourteen_growing_source r z hr hz _ htail
  change [q 1,q 2,q 3,q 4] =
    [8+9*u,6+9*v,5+2*r+9*w,3*r+3*z+9*k] at hs
  refine ⟨u,v,w,k,hu,hv,hw,hk,?_⟩
  rw [prefix_five,hzero]
  exact congrArg (List.cons 11) hs

theorem eleven_image_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q)
    (hhead : nextColumns q K 0 = 11) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 11 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hmod := Nat.mod_lt (q 0) (by decide : 0 < 10)
    simp only [SevenColumn.lowDigit,Nat.add_zero] at houter
    omega

theorem actual_two_ten_fourteen_growing_shape
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 3 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (_hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,10,14,11+2*r,5+5*r+3*z])
    (e : Nat → Nat) (K : Nat)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hwidth : nextWidth (columnSum e K) K = L)
    (hcols : ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)
    (ho : DecimalDigits.carry (columnSum e K) K = 1) :
    K+1 = L ∧
      ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
        wordPrefix (columnSum e K) 5 =
          [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 := by
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  obtain ⟨u,v,w,k,hu,hv,hw,hk,hsource⟩ :=
    two_ten_fourteen_growing_five_source r z hr hz q K ha hK ho hip
  obtain ⟨f,H,hf,hfwidth,hfcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-1) K e (by omega) he
  have ht2 : (t-1)-1 = t-2 := by omega
  rw [ht2] at hf
  let qf := columnSum f H
  have hfa : Admissible H qf := canonical_admissible _ _ _ hf
  change nextWidth qf H = K at hfwidth
  have he0 := congrArg (fun p : List Nat => p.headD 0) hsource
  have he1 := congrArg (fun p : List Nat => p.getD 1 0) hsource
  change columnSum e K 0 = 11 at he0
  change columnSum e K 1 = 8+9*u at he1
  have hf0 : nextColumns qf H 0 = 11 :=
    (hfcols 0 (by omega)).trans he0
  have hfo := eleven_image_nongrowing qf H hfa hf0
  have hHeq : H = K := by simpa [nextWidth,hfo] using hfwidth
  have hu0 : u = 0 := by
    by_cases hu0 : u = 0
    · exact hu0
    · have hu1 : u = 1 := by omega
      have hf1 : nextColumns qf H 1 = 17 := by
        rw [hfcols 1 (by omega),he1,hu1]
      exact False.elim
        (Actual196BSecondNongrowingRootOneLowFifthFirstPort.actual_nongrowing_image_eleven_seventeen_impossible
          (t-2) H f (by omega) (by omega) hf hfo hf0 hf1)
  refine ⟨hKeq,v,w,k,hv,hw,hk,?_,f,H,hf,hHeq,hfwidth,hfcols,hfo⟩
  simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hsource

def ZeroPortRefinedTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem actual_zero_ports_refined_predecessors
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 5 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortRefinedTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ :=
    actual_zero_ports_three_predecessors t L d r z (by omega) hL hr hz hd hp
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · have ht3 : (t-2)-1 = t-3 := by omega
    have hg' : Canonical (orbit 196 ((t-2)-1)) g J := by
      simpa only [ht3] using hg
    obtain ⟨hJeq,v,w,k,hv,hw,hk,hshape,h,N,hh,hNeq,hhwidth,hhcols,hho⟩ :=
      actual_two_ten_fourteen_growing_shape
        (t-2) H f r z (by omega) (by omega) hr hz hf hF
        g J hg' hgwidth hgcols hG
    have ht4 : (t-2)-2 = t-4 := by omega
    rw [ht4] at hh
    exact Or.inl ⟨hG,hJeq,v,w,k,hv,hw,hk,hshape,h,N,hh,hNeq,hhwidth,hhcols,hho⟩
  · exact Or.inr hN

theorem actual_nine_thirteen_bzero_refined_tail_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 9 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                ZeroPortRefinedTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_zero_ports_history t L d (by omega) (by omega) hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hNext⟩ := hN
    obtain ⟨r,z,hr,hz,hV⟩ := hNext
    have htail := actual_zero_ports_refined_predecessors
      (t-4) N h r z (by omega) (by omega) hr hz hh hV
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩

#print axioms two_ten_fourteen_growing_source
#print axioms two_ten_fourteen_growing_five_source
#print axioms eleven_image_nongrowing
#print axioms actual_two_ten_fourteen_growing_shape
#print axioms actual_zero_ports_refined_predecessors
#print axioms actual_nine_thirteen_bzero_refined_tail_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing
