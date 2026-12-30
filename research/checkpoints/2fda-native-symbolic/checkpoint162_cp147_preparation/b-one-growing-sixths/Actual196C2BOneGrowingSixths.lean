import P196.Actual196C2BOneGrowingEarlier
import P196.Actual196C2BOneSixthCoupling
import P196.Actual196C2BOneGrowingSixthScalar

/-!
The same growing original C2 b-one predecessor and its three retained
nongrowing ancestors gain exact sixth-column equations. The original
j and u are unchanged, and the new v is the retained source reverse-five
carry. Reflection derives the stronger width; no extra age or width
premise is introduced. All old nongrowing alternatives are preserved.
The three private map utilities are exact renamed copies from 1476aee.
-/
namespace Actual196C2BOneGrowingSixths

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneGrowingEarlier Actual196C2BOneSixthCoupling
open Actual196C2BOneFifthCoupling
open Actual196C2BOneGrowingSixthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem sixth_reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem sixth_growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem sixth_nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

def BOneGrowingSixthHistory
    (t L j u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ u<2 ∧
  wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u] ∧ 3≤t ∧
  ∃ e f a,
    SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
    SameNongrowingFourStep (t-1) L e f L [4,17,8,18] [2,8,14,8] ∧
    SameNongrowingFourStep (t-2) L f a L [2,8,14,8] [1,4,7,4] ∧
    wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
    wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
    wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
    DecimalDigits.carry (columnSum e L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) 5=1 ∧
    DecimalDigits.carry (columnSum a L) 5=0 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
    DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
    DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u ∧
    11≤L ∧ ∃ v, v<2 ∧
      DecimalDigits.carry (columnSum d L) (L-5)=v ∧
      DecimalDigits.carry (columnSum d L) 6=v ∧
      columnSum a L 5+j*u=7+3*j+3*u+v ∧
      DecimalDigits.carry (columnSum a L) (L-6)+j+u=1+2*j*u ∧
      DecimalDigits.carry (columnSum a L) 6+j*u=j+u

def BOneGrowingSixthFrame (t K j n : Nat) (e : Nat → Nat) : Prop :=
  n=1 ∧ ∃ u v, u<2 ∧ v<2 ∧
    columnSum e K 4=4+j+9*u ∧ DecimalDigits.carry (columnSum e K) 5=u ∧
    DecimalDigits.carry (columnSum e K) (K-4)=u ∧
    DecimalDigits.carry (columnSum e K) (K-5)=v ∧
    SevenColumn.carry (columnSum e K 4) v=u ∧
    BOneGrowingSixthHistory t K j u e

def BOneFifthGrowingSixthHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingSixthFrame (t-1) K j n e))

theorem refine_bone_growing_sixth_frame
    (t K j n s5 : Nat) (d : Nat → Nat)
    (old : BOneGrowingEarlierFrame t K j n d)
    (hg : DecimalDigits.carry (columnSum d K) K=1)
    (hmap5 : nextColumns (columnSum d K) K 5=s5)
    (hs5 : (j=0 ∧ (s5=7 ∨ s5=8)) ∨ (j=1 ∧ s5=8)) :
    BOneGrowingSixthFrame t K j n d := by
  obtain ⟨hn1,u,v,hu,hv,hd4,hdl5,hdr4,hdr5,htail,history⟩ := old
  obtain ⟨hd,hK7,hj,_hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,
    hel,hfl,hal,her,hfr,har⟩ := history
  let qd := columnSum d K
  let qe := columnSum e K
  let qf := columnSum f K
  let qa := columnSum a K
  have hqd : Admissible K qd := canonical_admissible _ _ _ hd
  have hqe : Admissible K qe := canonical_admissible _ _ _ he.1
  have hqf : Admissible K qf := canonical_admissible _ _ _ hf.1
  have hqa : Admissible K qa := canonical_admissible _ _ _ ha.1
  change nextColumns qd K 5=s5 at hmap5
  change DecimalDigits.carry qe 5=0 at hel
  change DecimalDigits.carry qf 5=1 at hfl
  change DecimalDigits.carry qa 5=0 at hal
  have hemap : nextColumns qe K 5=qd 5 := he.2.2.2.1 5 (by omega)
  have hfmap : nextColumns qf K 5=qe 5 := hf.2.2.2.1 5 (by omega)
  have hamap : nextColumns qa K 5=qf 5 := ha.2.2.2.1 5 (by omega)
  have hs5bounds : 7≤s5 ∧ s5≤8 ∧ 7+j≤s5 := by
    rcases hs5 with ⟨hj0,hs⟩ | ⟨hj1,hs⟩ <;> omega
  let sigma := s5-7
  have hsigma : sigma<2 := by dsimp [sigma]; omega
  have hjsigma : j≤sigma := by dsimp [sigma]; omega
  have hsigmaeq : s5=7+sigma := by dsimp [sigma]; omega
  have hrd6 := DecimalDigits.carry_bounded qd K hqd.2.2.1 (K-6) (by omega)
  have hrd5 := sixth_reverse_frame qd K 5 hqd (by omega)
  change SevenColumn.carry (qd 5) (DecimalDigits.carry qd (K-6))=
    DecimalDigits.carry qd (K-5) at hrd5
  change DecimalDigits.carry qd (K-5)=v at hdr5
  rw [hdr5] at hrd5
  have hemit := sixth_growing_emission qd K 5 hqd (by omega) (by decide) hg
  change nextColumns qd K 5=
    lowDigit (qd 5) (DecimalDigits.carry qd 5)+
      lowDigit (qd 4) (DecimalDigits.carry qd (K-5)) at hemit
  change qd 4=4+j+9*u at hd4
  change DecimalDigits.carry qd 5=u at hdl5
  change SevenColumn.carry (qd 4) v=u at htail
  rw [hmap5,hdl5,hd4,hdr5] at hemit
  have htail' : SevenColumn.carry (4+j+9*u) v=u := by
    rw [←hd4]
    exact htail
  have hsum : 4+j+(s5-(4+j))=s5 := by omega
  have hemit' : 4+j+(s5-(4+j))=
      lowDigit (qd 5) u+lowDigit (4+j+9*u) v := by
    rw [hsum]
    exact hemit
  have hbalance :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      (4+j) (s5-(4+j)) u (qd 5) v
      (DecimalDigits.carry qd (K-6))
      (by omega) (by omega) hu (by have hb := hqd.2.2.1 5 (by omega); omega)
      hv (by omega) htail' hemit' hrd5
  have hR : qd 5+j=3+sigma+9*v := by omega
  have hdl6 : DecimalDigits.carry qd 6=v := by
    change SevenColumn.carry (qd 5) (DecimalDigits.carry qd 5)=v
    rw [hdl5]
    exact hbalance.2
  have he6bit := DecimalDigits.carry_bounded qe K hqe.2.2.1 (K-6) (by omega)
  have hf6bit := DecimalDigits.carry_bounded qf K hqf.2.2.1 (K-6) (by omega)
  have ha6bit := DecimalDigits.carry_bounded qa K hqa.2.2.1 (K-6) (by omega)
  have he6 := sixth_reverse_frame qe K 5 hqe (by omega)
  have hf6 := sixth_reverse_frame qf K 5 hqf (by omega)
  have ha6 := sixth_reverse_frame qa K 5 hqa (by omega)
  change SevenColumn.carry (qe 5) (DecimalDigits.carry qe (K-6))=
    DecimalDigits.carry qe (K-5) at he6
  change SevenColumn.carry (qf 5) (DecimalDigits.carry qf (K-6))=
    DecimalDigits.carry qf (K-5) at hf6
  change SevenColumn.carry (qa 5) (DecimalDigits.carry qa (K-6))=
    DecimalDigits.carry qa (K-5) at ha6
  have hEc : SevenColumn.carry (qe 5) (DecimalDigits.carry qe (K-6))+j+u=
      1+2*j*u := by
    rw [he6]
    exact her
  have hBc : SevenColumn.carry (qf 5) (DecimalDigits.carry qf (K-6))+j+u=
      1+j*u := by
    rw [hf6]
    exact hfr
  have hCc : SevenColumn.carry (qa 5) (DecimalDigits.carry qa (K-6))+j*u=
      j+u := by
    rw [ha6]
    exact har
  have hER := sixth_nongrowing_emission qe K 5 hqe (by omega) he.2.2.2.2.1
  have hBE := sixth_nongrowing_emission qf K 5 hqf (by omega) hf.2.2.2.2.1
  have hCB := sixth_nongrowing_emission qa K 5 hqa (by omega) ha.2.2.2.2.1
  change nextColumns qe K 5=lowDigit (qe 5) (DecimalDigits.carry qe 5)+
    lowDigit (qe 5) (DecimalDigits.carry qe (K-6)) at hER
  change nextColumns qf K 5=lowDigit (qf 5) (DecimalDigits.carry qf 5)+
    lowDigit (qf 5) (DecimalDigits.carry qf (K-6)) at hBE
  change nextColumns qa K 5=lowDigit (qa 5) (DecimalDigits.carry qa 5)+
    lowDigit (qa 5) (DecimalDigits.carry qa (K-6)) at hCB
  rw [hemap,hel] at hER
  rw [hfmap,hfl] at hBE
  rw [hamap,hal] at hCB
  have hcases := bone_growing_sixth_scalar j u sigma v
    (qd 5) (qe 5) (qf 5) (qa 5)
    (DecimalDigits.carry qe (K-6)) (DecimalDigits.carry qf (K-6))
    (DecimalDigits.carry qa (K-6))
    hj hu hsigma hv hjsigma (by omega) (by omega) (by omega)
    hR hEc hBc hCc hER hBE hCB
  have hal6 : DecimalDigits.carry qa 6+j*u=j+u := by
    change SevenColumn.carry (qa 5) (DecimalDigits.carry qa 5)+j*u=j+u
    rw [hal]
    exact hcases.2.2
  have hju : j*u≤j := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show u≤1 by omega)
  have ha5large : 7≤qa 5 := by omega
  have ha1 := congrArg (fun p : List Nat => p.getD 1 0) hap
  have ha3 := congrArg (fun p : List Nat => p.getD 3 0) hap
  have ha4 := congrArg (fun p : List Nat => p.getD 4 0) hap
  change qa 1=4 at ha1
  change qa 3=4 at ha3
  change qa 4=5+u at ha4
  have hK11 : 11≤K := by
    by_cases hlarge : 11≤K
    · exact hlarge
    · have hKcases : K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
      rcases hKcases with hK | hK | hK | hK
      · have hs := hqa.2.2.2.1 1 (by omega)
        rw [hK] at hs
        change qa 1=qa 5 at hs
        omega
      · have hs := hqa.2.2.2.1 3 (by omega)
        rw [hK] at hs
        change qa 3=qa 4 at hs
        omega
      · have hs := hqa.2.2.2.1 3 (by omega)
        rw [hK] at hs
        change qa 3=qa 5 at hs
        omega
      · have hs := hqa.2.2.2.1 4 (by omega)
        rw [hK] at hs
        change qa 4=qa 5 at hs
        omega
  exact ⟨hn1,u,v,hu,hv,hd4,hdl5,hdr4,hdr5,htail,
    hd,hK7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,hel,hfl,hal,her,hfr,har,
    hK11,v,hv,hdr5,hdl6,hcases.1,hcases.2.1,hal6⟩

theorem bone_growing_sixth_frame_preserves_earlier
    (t K j n : Nat) (d : Nat → Nat)
    (history : BOneGrowingSixthFrame t K j n d) :
    BOneGrowingEarlierFrame t K j n d := by
  obtain ⟨hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail,
    hd,hK7,hj,_hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,hel,hfl,hal,her,hfr,har,
    _hK11,_v,_hv,_hr5,_hl6,_hsixth,_hport,_hlower⟩ := history
  exact ⟨hn1,u,v,hu,hv,hq4,hl5,hr4,hr5,htail,
    hd,hK7,hj,hu,hp,ht,e,f,a,he,hf,ha,hep,hfp,hap,hel,hfl,hal,her,hfr,har⟩

theorem refine_bone_fifth_growing_sixth_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFifthEarlierHistory t L j c n d)
    (hsixth : BOneSixthCases j c n (columnSum d L 5)) :
    BOneFifthGrowingSixthHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := old
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hKL,hp,hframe⟩
  · exact Or.inl hng
  · have hn1 : n=1 := hframe.1
    have hupper := hsixth.2 hc1
    have hcases : (j=0 ∧ (columnSum d L 5=7 ∨ columnSum d L 5=8)) ∨
        (j=1 ∧ columnSum d L 5=8) := by
      rcases hupper with ⟨hn0,_hzero⟩ | ⟨_hn1,hcases⟩
      · omega
      · exact hcases
    exact Or.inr ⟨hc1,hg,hKL,hp,
      refine_bone_growing_sixth_frame (t-1) K j n (columnSum d L 5) e
        hframe hg (hcols 5 (by omega)) hcases⟩

theorem bone_fifth_growing_sixth_preserves_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFifthGrowingSixthHistory t L j c n d) :
    BOneFifthEarlierHistory t L j c n d := by
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hKL,hp,hframe⟩
  · exact Or.inl hng
  · exact Or.inr ⟨hc1,hg,hKL,hp,
      bone_growing_sixth_frame_preserves_earlier (t-1) K j n e hframe⟩

#print axioms refine_bone_growing_sixth_frame
#print axioms bone_growing_sixth_frame_preserves_earlier
#print axioms refine_bone_fifth_growing_sixth_history
#print axioms bone_fifth_growing_sixth_preserves_earlier

end Actual196C2BOneGrowingSixths
