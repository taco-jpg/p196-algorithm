import P196.Actual196BSecondNongrowingRootOneLowSixthTenFifth

/-!
Five-column c3=0 transport preserves four genuine canonical predecessors.
The fifth coefficient and both terminal reverse witnesses remain coupled.
The new lower restriction fixes the three intermediate binary ports.
No inverse evaluator or finite graph search is used.
-/
namespace Actual196BSecondNongrowingRootOneLowNonzeroFifthTransport

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch
open Actual196BSecondNongrowingRootOneLowSixthTenFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Exact local copies from LowSixthTenFifth retain the private helper boundary. -/
private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem segment_congr
    (f g : Nat → Nat) (start n : Nat)
    (h : ∀ i, start ≤ i → i < start+n → f i = g i) :
    segment f start n = segment g start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
      change f start :: segment f (start+1) n =
        g start :: segment g (start+1) n
      have hhead := h start (Nat.le_refl start) (by omega)
      have htail := ih (start+1) (by
        intro i hlo hhi
        exact h i (by omega) (by omega))
      rw [hhead,htail]

private theorem image_prefix
    (n : Nat) (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : n ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) n = wordPrefix (columnSum d L) n := by
  apply segment_congr
  intro i _hlo hhi
  exact hcols i (by omega)

private theorem nongrowing_prefix
    (n : Nat) (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

private theorem nongrowing_take
    (p s : List Nat) (x y n : Nat) (h : NoOverflow p s x y) :
    NoOverflow (p.take n) (s.take n) x y := by
  induction h generalizing n with
  | nil x y =>
      cases n <;> exact NoOverflow.nil x y
  | cons ha hz hy hv _tail ih =>
      cases n with
      | zero => exact NoOverflow.nil _ _
      | succ n => exact NoOverflow.cons ha hz hy hv (ih n)

private theorem overflow_take
    (p s : List Nat) (prev x y n : Nat)
    (h : OverflowTail p s prev x y) :
    OverflowTail (p.take n) (s.take n) prev x y := by
  induction h generalizing n with
  | nil terminal =>
      cases n <;> exact OverflowTail.nil terminal
  | cons ha hz hy hv _tail ih =>
      cases n with
      | zero => exact OverflowTail.nil ⟨_,hz,hy⟩
      | succ n => exact OverflowTail.cons ha hz hy hv (ih n)

/-- The fifth coefficient is kept while the established four-column source is reused. -/
theorem eleven_eight_eighteen_two_fifth_nongrowing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : NoOverflow [11,8,18,2,7+9*c] s 0 0) :
    s = [5,14,8,11,3+4*c] := by
  have hfirst := nongrowing_take _ _ _ _ 4 h
  change NoOverflow [11,8,18,2] (s.take 4) 0 0 at hfirst
  have hshape : s.take 4 = [5,14,8,11] :=
    eleven_eight_eighteen_nongrowing_source 0 (by decide) _ hfirst
  obtain ⟨a0,_z0,_s1,hs0,_ha0,_hz0,_hy0,_hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨a1,_z1,_s2,hs1,_ha1,_hz1,_hy1,_hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨a2,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,_hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rw [hs0,hs1,hs2,hs3] at hshape
  change [a0,a1,a2,a3] = [5,14,8,11] at hshape
  have heq0 := congrArg (fun w : List Nat => w.getD 0 0) hshape
  have heq1 := congrArg (fun w : List Nat => w.getD 1 0) hshape
  have heq2 := congrArg (fun w : List Nat => w.getD 2 0) hshape
  have heq3 := congrArg (fun w : List Nat => w.getD 3 0) hshape
  change a0 = 5 at heq0
  change a1 = 14 at heq1
  change a2 = 8 at heq2
  change a3 = 11 at heq3
  have hport3 : z3 = 0 := by
    rw [heq0,heq1,heq2,heq3] at hv3
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv3
    omega
  rw [heq0,heq1,heq2,heq3,hport3] at tail3
  change NoOverflow [7+9*c] _ 1 0 at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ :=
    nongrowing_inverse_unique (7+9*c) a4 1 0 z4
      (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 3+4*c := by
    have hc' : c = 0 ∨ c = 1 := by omega
    rcases hc' with rfl | rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at heq4 ⊢ <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0,heq1,heq2,heq3,heq4']

/-- The SAME growing tail retains its fifth source coefficient and terminal port. -/
theorem five_fourteen_eight_eleven_fifth_growing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : OverflowTail [14,8,11,3+4*c] s 14 1 1) :
    ∃ b z, b ≤ 1 ∧ z < 2 ∧
      s = [18,9,1,2+4*c+9*b] ∧
      SevenColumn.carry (2+4*c+9*b) z = b := by
  have hfirst := overflow_take _ _ _ _ _ 3 h
  change OverflowTail [14,8,11] (s.take 3) 14 1 1 at hfirst
  have hshape : s.take 3 = [18,9,1] :=
    five_fourteen_eight_growing_source 0 (by decide) _ hfirst
  obtain ⟨a1,_z1,_s1,hs1,_ha1,_hz1,_hy1,_hv1,tail1⟩ := overflow_uncons h
  obtain ⟨a2,_z2,_s2,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨a3,z3,_s3,hs3,_ha3,hz3,_hy3,hv3,tail3⟩ := overflow_uncons tail2
  rw [hs1,hs2,hs3] at hshape
  change [a1,a2,a3] = [18,9,1] at hshape
  have heq1 := congrArg (fun w : List Nat => w.getD 0 0) hshape
  have heq2 := congrArg (fun w : List Nat => w.getD 1 0) hshape
  have heq3 := congrArg (fun w : List Nat => w.getD 2 0) hshape
  change a1 = 18 at heq1
  change a2 = 9 at heq2
  change a3 = 1 at heq3
  have hport3 : z3 = 0 := by
    rw [heq1,heq2,heq3] at hv3
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv3
    omega
  rw [heq1,heq2,heq3,hport3] at tail3
  change OverflowTail [3+4*c] _ 1 0 0 at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have hv4' : 1+(2+4*c) =
      lowDigit a4 0 + lowDigit (1+9*0) z4 := by
    have hsum : 1+(2+4*c) = 3+4*c := by omega
    simpa only [hsum,Nat.mul_zero,Nat.add_zero] using hv4
  obtain ⟨heq4,_hlow4⟩ :=
    growing_source_balance 1 (2+4*c) 0 a4 z4 r4
      (by omega) (by omega) (by decide) ha4 hz4 hr4 hy4 hv4' hrev4
  have hterminal : SevenColumn.carry (2+4*c+9*z4) r4 = z4 := by
    rw [← heq4]
    exact hrev4
  cases tail4
  refine ⟨z4,r4,by omega,hr4,?_,hterminal⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

theorem five_fourteen_eight_eleven_fifth_forward_shape
    (c : Nat) (hc : c ≤ 1) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [5,14,8,11,3+4*c]) :
    ∃ b z, b ≤ 1 ∧ z < 2 ∧
      wordPrefix q 5 = [14,18,9,1,2+4*c+9*b] ∧
      SevenColumn.carry (2+4*c+9*b) z = b := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 5 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [14,8,11,3+4*c] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨b,w,hb,hw,hsource,hterminal⟩ :=
    five_fourteen_eight_eleven_fifth_growing_source c hc _ htail
  refine ⟨b,w,hb,hw,?_,hterminal⟩
  change q 0 :: segment q 1 4 = [14,18,9,1,2+4*c+9*b]
  rw [hzero,hsource]

/-- The second binary parameter remains in the fifth nongrowing coefficient. -/
theorem fourteen_eighteen_nine_one_fifth_nongrowing_source
    (c b : Nat) (hc : c ≤ 1) (hb : b ≤ 1) (s : List Nat)
    (h : NoOverflow [14,18,9,1,2+4*c+9*b] s 0 0) :
    s = [7,9,4,10,10+2*c+5*b] := by
  have hfirst := nongrowing_take _ _ _ _ 4 h
  change NoOverflow [14,18,9,1] (s.take 4) 0 0 at hfirst
  have hshape : s.take 4 = [7,9,4,10] :=
    fourteen_eighteen_nine_low_nongrowing_source 0 (by decide) _ hfirst
  obtain ⟨a0,_z0,_s1,hs0,_ha0,_hz0,_hy0,_hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨a1,_z1,_s2,hs1,_ha1,_hz1,_hy1,_hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨a2,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,_hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rw [hs0,hs1,hs2,hs3] at hshape
  change [a0,a1,a2,a3] = [7,9,4,10] at hshape
  have heq0 := congrArg (fun w : List Nat => w.getD 0 0) hshape
  have heq1 := congrArg (fun w : List Nat => w.getD 1 0) hshape
  have heq2 := congrArg (fun w : List Nat => w.getD 2 0) hshape
  have heq3 := congrArg (fun w : List Nat => w.getD 3 0) hshape
  change a0 = 7 at heq0
  change a1 = 9 at heq1
  change a2 = 4 at heq2
  change a3 = 10 at heq3
  have hport3 : z3 = 1 := by
    rw [heq0,heq1,heq2,heq3] at hv3
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv3
    omega
  rw [heq0,heq1,heq2,heq3,hport3] at tail3
  change NoOverflow [2+4*c+9*b] _ 1 1 at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hc' : c = 0 ∨ c = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  have hne : 2+4*c+9*b ≠ 9 := by omega
  obtain ⟨heq4,_hport4,_hlow4⟩ :=
    nongrowing_inverse_unique (2+4*c+9*b) a4 1 1 z4
      (by omega) (by omega) hne ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 10+2*c+5*b := by
    rcases hc' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one] at heq4 ⊢ <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0,heq1,heq2,heq3,heq4']

/-- Four SAME canonical predecessors retain the fifth coefficient and terminal witnesses. -/
theorem actual_eleven_eight_eighteen_two_fifth_transport
    (c t L : Nat) (d : Nat → Nat)
    (hc : c ≤ 1) (ht : 9 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [11,8,18,2,7+9*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [5,14,8,11,3+4*c] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        H+1 = K ∧ nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 1 ∧
        ∃ b z, b ≤ 1 ∧ z < 2 ∧
          wordPrefix (columnSum g H) 5 = [14,18,9,1,2+4*c+9*b] ∧
          SevenColumn.carry (2+4*c+9*b) z = b ∧
          ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
            N = H ∧ nextWidth (columnSum h N) N = H ∧
            (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            wordPrefix (columnSum h N) 5 = [7,9,4,10,10+2*c+5*b] ∧
            ∃ j J, Canonical (orbit 196 (t-4)) j J ∧
              J+1 = N ∧ nextWidth (columnSum j J) J = N ∧
              (∀ i, i < N → nextColumns (columnSum j J) J i = columnSum h N i) ∧
              DecimalDigits.carry (columnSum j J) J = 1 ∧
              ∃ r w, r ≤ 1 ∧ w < 2 ∧
                wordPrefix (columnSum j J) 5 = [16,11,11,8,2+2*c+5*b+9*r] ∧
                SevenColumn.carry (2+2*c+5*b+9*r) w = r ∧
                (c = 1 → b = 1 → r = 0 → w = 0) := by
  obtain ⟨e,K,he,hwE,hcolsE⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwE
    omega
  have hipE := (image_prefix 5 q K L d (by omega) hcolsE).trans hp
  have hhead := congrArg (fun p : List Nat => p.headD 0) hipE
  change nextColumns q K 0 = 11 at hhead
  have hoE : DecimalDigits.carry q K = 0 :=
    forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,hoE] using hwE
  have hpE : wordPrefix q 5 = [5,14,8,11,3+4*c] :=
    eleven_eight_eighteen_two_fifth_nongrowing_source c hc _
      (nongrowing_prefix 5 q K [11,8,18,2,7+9*c] ha hK hoE hipE)
  have hpE4 := congrArg (fun p : List Nat => p.take 4) hpE
  change wordPrefix q 4 = [5,14,8,11] at hpE4
  obtain ⟨g,H,hgRaw,hwG,hcolsG,hoG⟩ :=
    actual_five_fourteen_eight_growing_predecessor 0 (t-1) K e
      (by decide) (by omega) (by omega) he hpE4
  have htimeG : (t-1)-1 = t-2 := by omega
  have hg : Canonical (orbit 196 (t-2)) g H := by
    simpa only [htimeG] using hgRaw
  have hHeq : H+1 = K := by simpa [nextWidth,hoG] using hwG
  have hipG := (image_prefix 5 (columnSum g H) H K e (by omega) hcolsG).trans hpE
  obtain ⟨b,z,hb,hz,hpG,hterminalG⟩ :=
    five_fourteen_eight_eleven_fifth_forward_shape c hc (columnSum g H) H
      (canonical_admissible _ _ _ hg) (by omega) hoG hipG
  have hpG4 := congrArg (fun p : List Nat => p.take 4) hpG
  change wordPrefix (columnSum g H) 4 = [14,18,9,1] at hpG4
  obtain ⟨h,N,hhRaw,hNeq,hwH,hcolsH,hoH,_hpH4⟩ :=
    actual_fourteen_eighteen_nine_low_previous 0 (t-2) H g
      (by decide) (by omega) (by omega) hg hpG4
  have htimeH : (t-2)-1 = t-3 := by omega
  have hh : Canonical (orbit 196 (t-3)) h N := by
    simpa only [htimeH] using hhRaw
  have hipH := (image_prefix 5 (columnSum h N) N H g (by omega) hcolsH).trans hpG
  have hpH : wordPrefix (columnSum h N) 5 = [7,9,4,10,10+2*c+5*b] :=
    fourteen_eighteen_nine_one_fifth_nongrowing_source c b hc hb _
      (nongrowing_prefix 5 (columnSum h N) N [14,18,9,1,2+4*c+9*b]
        (canonical_admissible _ _ _ hh) (by omega) hoH hipH)
  obtain ⟨j,J,hjRaw,hJeq,hwJ,hcolsJ,hoJ,r,w,hr,hw,hpJ,hterminalJ,hboundary⟩ :=
    actual_seven_nine_four_ten_fifth_transport (t-3) N (10+2*c+5*b) h
      (by omega) (by omega) (by omega) (by omega) hh hpH
  have htimeJ : (t-3)-1 = t-4 := by omega
  have hj : Canonical (orbit 196 (t-4)) j J := by
    simpa only [htimeJ] using hjRaw
  have hfifth : 10+2*c+5*b-8 = 2+2*c+5*b := by omega
  rw [hfifth] at hpJ hterminalJ
  refine ⟨e,K,he,hKeq,hwE,hcolsE,hoE,hpE,
    g,H,hg,hHeq,hwG,hcolsG,hoG,b,z,hb,hz,hpG,hterminalG,
    h,N,hh,hNeq,hwH,hcolsH,hoH,hpH,
    j,J,hj,hJeq,hwJ,hcolsJ,hoJ,r,w,hr,hw,hpJ,hterminalJ,?_⟩
  intro hc1 hb1 hr0
  exact hboundary (by omega) hr0

#print axioms eleven_eight_eighteen_two_fifth_nongrowing_source
#print axioms five_fourteen_eight_eleven_fifth_growing_source
#print axioms five_fourteen_eight_eleven_fifth_forward_shape
#print axioms fourteen_eighteen_nine_one_fifth_nongrowing_source
#print axioms actual_eleven_eight_eighteen_two_fifth_transport

end Actual196BSecondNongrowingRootOneLowNonzeroFifthTransport
