import P196.Actual196C2BOneHFourteenPredecessorCertificate
import P196.Actual196SourceNineE8HighFourthObstruction

/-!
The actual H=[10,4,7,7,9,14] entrance has one remaining six-column
predecessor: [9,14,11,5,4,9]. The full SAME canonical predecessor and
whole output map are retained, with its genuine growing mode, width
at least12, lower-sixth0 and reverse-fifth/sixth1.

Only accepted predecessor/reflection soundness is imported. The selected
finite certificate is new and native-pending. No generic dual-tail theorem,
original first-hit entrance, extra age assumption or pending whole-history
module is imported here. The original-history attachment is separate.
The generic actual soundness and previous_columns APIs are reused without
separate helper novelty; all rejected rows are already-saved exact data.
-/
namespace Actual196C2BOneHFourteenPredecessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneHFourteenPredecessorCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_rejected_impossible
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (hroot : p ∈ rejectedRoots) : False := by
  exact six_ancestor_dead_actual_impossible
    (fixed_lower_fourteen_certificate.1 p hroot) t L d hL hd hp

theorem actual_nine_fourteen_lower_fourteen_bits
    (t L p r : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hpbit : p<2) (hrbit : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,14,2+9*p,5+9*r,4,9]) :
    p=1 ∧ r=0 := by
  have hpcases : p=0 ∨ p=1 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  rcases hpcases with rfl | rfl <;> rcases hrcases with rfl | rfl
  · have hprefix : wordPrefix (columnSum d L) 6=[9,14,2,5,4,9] := by
      simpa only [Nat.mul_zero,Nat.add_zero] using hp
    exact False.elim (actual_rejected_impossible t L d _ hL hd hprefix
      (by simp [rejectedRoots]))
  · have hprefix : wordPrefix (columnSum d L) 6=[9,14,2,14,4,9] := by
      simpa only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hp
    exact False.elim (actual_rejected_impossible t L d _ hL hd hprefix
      (by simp [rejectedRoots]))
  · exact ⟨rfl,rfl⟩
  · have hprefix : wordPrefix (columnSum d L) 6=[9,14,11,14,4,9] := by
      simpa only [Nat.mul_one,Nat.reduceAdd] using hp
    exact False.elim (actual_rejected_impossible t L d _ hL hd hprefix
      (by simp [rejectedRoots]))

private theorem surviving_prefix_width
    (q : Nat → Nat) (K : Nat) (hK : 6≤K) (ha : Admissible K q)
    (hp : wordPrefix q 6=[9,14,11,5,4,9]) : 12≤K := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
  change q 1=14 at h1
  change q 2=11 at h2
  change q 3=5 at h3
  change q 4=4 at h4
  change q 5=9 at h5
  by_cases hlarge : 12≤K
  · exact hlarge
  · have hcases : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 ∨ K=11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1=q 4 at hs
      rw [h1,h4] at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1=q 5 at hs
      rw [h1,h5] at hs
      omega
    · have hs := ha.2.2.2.1 2 (by decide)
      change q 2=q 5 at hs
      rw [h2,h5] at hs
      omega
    · have hs := ha.2.2.2.1 3 (by decide)
      change q 3=q 5 at hs
      rw [h3,h5] at hs
      omega
    · have hs := ha.2.2.2.1 4 (by decide)
      change q 4=q 5 at hs
      rw [h4,h5] at hs
      omega
    · have hmid := ha.2.2.2.2 5 (by decide) (by decide)
      rw [h5] at hmid
      change (1 : Nat)=0 at hmid
      omega

def SameFixedLowerFourteenPredecessor
    (t L : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  Canonical (orbit 196 (t-1)) e K ∧
  12≤K ∧ 13≤L ∧ t-1<t ∧ K+1=L ∧
  nextWidth (columnSum e K) K=L ∧
  (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
  DecimalDigits.carry (columnSum e K) K=1 ∧
  wordPrefix (columnSum e K) 6=[9,14,11,5,4,9] ∧
  DecimalDigits.carry (columnSum e K) 6=0 ∧
  DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
  DecimalDigits.carry (columnSum e K) (K-6)=1

theorem actual_fixed_lower_fourteen_same_predecessor
    (t L K : Nat) (d e : Nat → Nat)
    (hL : 6≤L) (hK : 6≤K)
    (hd : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i)
    (hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]) :
    SameFixedLowerFourteenPredecessor t L d e K := by
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hcols : wordPrefix (nextColumns q K) 6=[10,4,7,7,9,14] := by
    have hc : wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3,nextColumns q K 4,nextColumns q K 5] =
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,
          columnSum d L 3,columnSum d L 4,columnSum d L 5]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
        hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
    exact hc.trans hp
  have hmem := actual_mem_prefixPredecessors q K 6 ha (by decide) hK
  rw [hcols,fixed_lower_fourteen_certificate.2] at hmem
  have hsurv : wordPrefix q 6=[9,14,11,5,4,9] := by
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hmem
    rcases hmem with hng | h00 | h01 | h10 | h11
    · exact False.elim (actual_rejected_impossible (t-1) K e _ hK he hng
        (by simp [rejectedRoots]))
    · exact False.elim (actual_rejected_impossible (t-1) K e _ hK he h00
        (by simp [rejectedRoots]))
    · exact False.elim (actual_rejected_impossible (t-1) K e _ hK he h01
        (by simp [rejectedRoots]))
    · exact h10
    · exact False.elim (actual_rejected_impossible (t-1) K e _ hK he h11
        (by simp [rejectedRoots]))
  have hK12 := surviving_prefix_width q K hK ha hsurv
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsurv
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsurv
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsurv
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsurv
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hsurv
  have h5 := congrArg (fun s : List Nat => s.getD 5 0) hsurv
  change q 0=9 at h0
  change q 1=14 at h1
  change q 2=11 at h2
  change q 3=5 at h3
  change q 4=4 at h4
  change q 5=9 at h5
  have hH0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have hH5 := congrArg (fun s : List Nat => s.getD 5 0) hp
  change columnSum d L 0=10 at hH0
  change columnSum d L 5=14 at hH5
  have ho : DecimalDigits.carry q K=1 := by
    have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (by omega)
    by_cases hzero : DecimalDigits.carry q K=0
    · have hem := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 hzero
      have hrbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-0) (by omega)
      rw [hmap 0 (by omega),hH0,h0] at hem
      change (10 : Nat)=9+(9+DecimalDigits.carry q (K-1-0))%10 at hem
      have hrcases : DecimalDigits.carry q (K-1-0)=0 ∨
          DecimalDigits.carry q (K-1-0)=1 := by omega
      rcases hrcases with hr | hr
      · rw [hr] at hem
        change (10 : Nat)=18 at hem
        omega
      · rw [hr] at hem
        change (10 : Nat)=9 at hem
        omega
    · omega
  have hKL : K+1=L := by
    change nextWidth q K=L at hw
    simpa [nextWidth,ho] using hw
  have hlo5 : DecimalDigits.carry q 5=0 := by
    simp only [DecimalDigits.carry,h0,h1,h2,h3,h4,Nat.reduceAdd,Nat.reduceDiv]
  have hlo6 : DecimalDigits.carry q 6=0 := by
    change (q 5+DecimalDigits.carry q 5)/10=0
    rw [h5,hlo5]
  have hdelay := folded_delay_update q K 4 (by omega) ha.2.2.2.1
  have hindex : K-1-4=K-5 := by omega
  change extended q K (K-5)=(q 4+DecimalDigits.carry q (K-1-4))%10 at hdelay
  rw [hindex,h4] at hdelay
  have hem := folded_emission_overflow q K 5 (by omega) ho
  rw [hmap 5 (by omega),hH5,h5,hlo5,hdelay] at hem
  change (14 : Nat)=9+(4+DecimalDigits.carry q (K-5))%10 at hem
  have hr5 : DecimalDigits.carry q (K-5)=1 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
    by_cases hz : DecimalDigits.carry q (K-5)=0
    · rw [hz] at hem
      change (14 : Nat)=13 at hem
      omega
    · omega
  have ht := (folded_carry_transition q K 5 (by omega) ha.2.2.2.1).2
  have hi6 : K-1-5=K-6 := by omega
  rw [hr5,h5,hi6] at ht
  have hr6 : DecimalDigits.carry q (K-6)=1 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (by omega)
    omega
  have htime := actual_width_four_positive t L d (by omega) hd
  exact ⟨hd,he,hK12,by omega,by omega,hKL,hw,hmap,ho,hsurv,hlo6,hr5,hr6⟩

theorem actual_fixed_lower_fourteen_incoming
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]) :
    ∃ e K, SameFixedLowerFourteenPredecessor t L d e K := by
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have hLeq : L=6 := by omega
      have ha := canonical_admissible _ _ _ hd
      have hs := ha.2.2.2.1 0 (by omega)
      have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
      have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
      change columnSum d L 0=10 at h0
      change columnSum d L 5=14 at h5
      have hi : L-1-0=5 := by omega
      rw [hi,h0,h5] at hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  exact ⟨e,K,actual_fixed_lower_fourteen_same_predecessor
    t L K d e hL hK hd he hw hmap hp⟩

#print axioms actual_nine_fourteen_lower_fourteen_bits
#print axioms actual_fixed_lower_fourteen_same_predecessor
#print axioms actual_fixed_lower_fourteen_incoming

end Actual196C2BOneHFourteenPredecessor
