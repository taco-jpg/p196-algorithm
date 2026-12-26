import P196.Direct196Nongrowth.FourEntry
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ForwardPrefix
import P196.Actual196NongrowthFourDoubleGrowthFinite
import P196.Actual196AZeroTagTwoFourteenPhysical

/-!
A further genuine predecessor restriction inside the existing four-addition
nongrowth branch. If its same incoming growth row has second coefficient
zero, that row's own actual predecessor must also grow, with prefix [9,10].
The latest-growth reduction, terminal guards and FourEntry head-ten result
are reused. This is conditional, not an exclusion of all nongrowth first hits.
Five physical helpers are exact attributed copies from source89b7a058;
that larger module is not imported. Strict verification remains pending.
-/
namespace Actual196NongrowthFourDoubleGrowth

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Direct196Nongrowth.GlobalFrontier Direct196Nongrowth.FourEntry
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196NongrowthFourDoubleGrowthFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem fit_one (N g a : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) :
    Compatible ⟨g,[a]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i => simp [PrefixOK]

private theorem fit_two (N g a b : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) (h1 : q 1=b) :
    Compatible ⟨g,[a,b]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i =>
      cases i with
      | zero => exact h1
      | succ i => simp [PrefixOK]

private theorem fit_three (N g a b c : Nat) (q : Nat → Nat)
    (ha : Admissible N q) (hg : g=0 ∨ g=1)
    (hc : carry q N=g) (h0 : q 0=a) (h1 : q 1=b) (h2 : q 2=c) :
    Compatible ⟨g,[a,b,c]⟩ ⟨N,q⟩ := by
  refine ⟨ha,hg,hc,?_⟩
  intro i _hi
  cases i with
  | zero => exact h0
  | succ i =>
      cases i with
      | zero => exact h1
      | succ i =>
          cases i with
          | zero => exact h2
          | succ i => simp [PrefixOK]

private def headCells : List Spec → List Row → (Nat → Nat) → List Cell
  | [], [], _ => []
  | r::rs, q::qs, out =>
      initialCell r.grow (q.coefficients 0) (chainInput qs out 0) ::
        headCells rs qs out
  | _, _, _ => []

private theorem physical_initials (rs : List Spec) (qs : List Row)
    (out : Nat → Nat) (h : PhysicalChain rs qs out) :
    physicalCells rs qs 1 = headCells rs qs out := by
  induction rs generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs => cases h
  | cons r rs ih =>
      cases qs with
      | nil => cases h
      | cons q qs =>
          rcases h with ⟨hfit,hlink,hrest⟩
          have h0 : 0 < q.width+r.grow := by
            have hw := hfit.1.1
            omega
          have hi := physical_initial_cell q.coefficients q.width r.grow
            (q.coefficients 0) (chainInput qs out 0)
            hfit.1 hfit.2.1 hfit.2.2.1 rfl (hlink 0 h0)
          change physicalCell q.coefficients q.width r.grow 1 ::
              physicalCells rs qs 1 =
            initialCell r.grow (q.coefficients 0) (chainInput qs out 0) ::
              headCells rs qs out
          rw [hi,ih qs hrest]

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem checked_ten_zero :
    (pred2 [10,0]).all
      (fun w => decide (w=[5,0] ∨ w=[9,10])) = true := by
  decide +kernel

private theorem missing_five_zero :
    ∀ c : Fin 9, Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,0,c.val]) = none := by
  decide +kernel

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0≤8) : carry q K=0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0+carry q (K-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem nine_to_ten_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0=9)
    (hn : nextColumns q K 0=10) : carry q K=1 := by
  have hb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  by_cases hz : carry q K=0
  · have hl : carry q 1=0 := by
      change (q 0+0)/10=0
      rw [hq]
    have he := next_column_no_overflow q K 0 ha.1 ha.2.2.2.1 hz
    have hzero : carry q 0=0 := rfl
    simp only [Nat.sub_zero,Nat.zero_add,hz,hl,hzero,Nat.add_zero,hn,hq] at he
    omega
  · omega

private theorem third_le_nine (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K) (hc : carry q K=0)
    (h0 : q 0=5) (h1 : q 1=0)
    (hn : nextColumns q K 1=0) : q 2≤9 := by
  have hl : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [h0]
  have he := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  rw [hn,h1,hl,show K-1-1=K-2 by omega] at he
  have hb := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hh : carry q (K-2)=0 := by omega
  have hd := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hh] at hd
  omega

private theorem guarded_third_nine (q : Nat → Nat)
    (h0 : q 0=5) (h1 : q 1=0) (h2 : q 2≤9)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=9 := by
  by_contra hne
  have hlt : q 2<9 := by omega
  have hmissing := missing_five_zero ⟨q 2,hlt⟩
  unfold Agent124.Forward.Mem at hmem
  rw [prefix_three,h0,h1,hmissing] at hmem
  exact Bool.false_ne_true hmem

private theorem nongrowth_admissible (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L=0) :
    Admissible L (nextColumns q L) := by
  simpa only [nextWidth,hc,if_true] using admissible_next q L ha

private theorem four_final_columns (t L : Nat) (d e : Nat → Nat)
    (hrun : NongrowthRun t L 4 d e) :
    ∀ i, i<L →
      nextColumns (nextColumns (nextColumns (columnSum e L) L) L) L i =
        columnSum d L i := by
  have hc := hrun.literal_carries t L 4 d e
  simpa only [iterPairs,nextWidth,hc.1,hc.2.1 (by decide),if_true] using
    hrun.final_columns

private theorem four_heads (t L : Nat) (d e : Nat → Nat)
    (hrun : NongrowthRun t L 4 d e)
    (hlow : ∀ i, i<L → columnSum d L i≤9) :
    nextColumns (columnSum e L) L 0=2 ∧
    nextColumns (nextColumns (columnSum e L) L) L 0=4 ∧
    (columnSum d L 0=8 ∨ columnSum d L 0=9) := by
  let q0 := columnSum e L
  let q1 := nextColumns q0 L
  let q2 := nextColumns q1 L
  have hc := hrun.literal_carries t L 4 d e
  have hc0 : carry q0 L=0 := hc.1
  have hc1 : carry q1 L=0 := hc.2.1 (by decide)
  have hc2 : carry q2 L=0 := hc.2.2.1 (by decide)
  have ha0 : Admissible L q0 := canonical_admissible _ _ _ hrun.start
  have ha1 : Admissible L q1 := nongrowth_admissible q0 L ha0 hc0
  have ha2 : Admissible L q2 := nongrowth_admissible q1 L ha1 hc1
  have h0 : q0 0=1 := four_run_outer_one t L d e hrun
  have low0 : carry q0 1=0 := by
    change (q0 0+0)/10=0
    rw [h0]
  have high0 := carry_bounded q0 L ha0.2.2.1 (L-1) (by omega)
  have e0 := next_column_no_overflow q0 L 0 ha0.1 ha0.2.2.2.1 hc0
  have z0 : carry q0 0=0 := rfl
  have p1 : q1 0=2+carry q0 (L-1) := by
    simpa only [Nat.sub_zero,Nat.zero_add,low0,hc0,z0,h0,
      Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using e0
  have b1 : q1 0≤3 := by omega
  have low1 : carry q1 1=0 := by
    change (q1 0+0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have high1 := carry_bounded q1 L ha1.2.2.1 (L-1) (by omega)
  have e1 := next_column_no_overflow q1 L 0 ha1.1 ha1.2.2.2.1 hc1
  have z1 : carry q1 0=0 := rfl
  have p2 : q2 0=2*q1 0+carry q1 (L-1) := by
    simpa only [Nat.sub_zero,Nat.zero_add,low1,hc1,z1,
      Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using e1
  have b2 : q2 0≤7 := by omega
  have low2 : carry q2 1=0 := by
    change (q2 0+0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have high2 := carry_bounded q2 L ha2.2.2.1 (L-1) (by omega)
  have e2 := next_column_no_overflow q2 L 0 ha2.1 ha2.2.2.2.1 hc2
  have z2 : carry q2 0=0 := rfl
  have hfinal : nextColumns q2 L 0=columnSum d L 0 :=
    four_final_columns t L d e hrun 0 ha0.1
  have p3 : columnSum d L 0=2*q2 0+carry q2 (L-1) := by
    simpa only [Nat.sub_zero,Nat.zero_add,low2,hc2,z2,hfinal,
      Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using e2
  have hsmall := hlow 0 ha0.1
  change q1 0=2 ∧ q2 0=4 ∧ (columnSum d L 0=8 ∨ columnSum d L 0=9)
  omega

/-- In the existing four-addition actual nongrowth branch, a zero second
coefficient in its same incoming growth row forces a genuine growth before
it. All canonical clocks and output columns retain the original witnesses. -/
theorem four_run_zero_second_predecessor_growth
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 105≤t) (hrun : NongrowthRun t L 4 d e)
    (hlow : ∀ i, i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-4)) g W)
    (hov : carry (columnSum g W) W=1)
    (hsecond : columnSum g W 1=0) :
    ∃ h : Nat → Nat,
      Canonical (orbit 196 (t-5)) h (W-1) ∧
      carry (columnSum h (W-1)) (W-1)=1 ∧
      wordPrefix (columnSum h (W-1)) 2=[9,10] ∧
      ∀ i, i<W →
        nextColumns (columnSum h (W-1)) (W-1) i=columnSum g W i := by
  obtain ⟨hWL,hg0,hge⟩ :=
    four_run_incoming_overflow_outer_ten t L W d e g hrun hg hov
  obtain ⟨hW3,_⟩ := ForwardPrefix.late_prefix_mem (t-4) W g hg (by omega)
  obtain ⟨h,K,hh,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-4) W g (by omega) hg
  rw [show (t-4)-1=t-5 by omega] at hh
  have hah := canonical_admissible _ _ _ hh
  obtain ⟨hK3,hmem⟩ := ForwardPrefix.late_prefix_mem (t-5) K h hh (by omega)
  have hactual := actual_longCompatible (columnSum h K) K 2 hah (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum h K) K) 2=[10,0] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),hg0,hsecond]
  rw [himage] at hactual
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_ten_zero) _ (longCompatible_mem_pred2 hactual))
  rcases hchoices with hbad | hgood
  · obtain ⟨hh0,hh1⟩ := two_values (columnSum h K) 5 0 hbad
    have hhc := small_head_carry (columnSum h K) K hah (by omega)
    have hKW : K=W := by
      simpa only [nextWidth,hhc,if_true] using hwidth
    subst K
    have hnext1 : nextColumns (columnSum h W) W 1=0 :=
      (hcols 1 (by omega)).trans hsecond
    have hh2le := third_le_nine (columnSum h W) W hah hK3 hhc hh0 hh1 hnext1
    have hh2 := guarded_third_nine (columnSum h W) hh0 hh1 hh2le hmem
    let q0 := columnSum e L
    let q1 := nextColumns q0 L
    let q2 := nextColumns q1 L
    have hc := hrun.literal_carries t L 4 d e
    have hc0 : carry q0 L=0 := hc.1
    have hc1 : carry q1 L=0 := hc.2.1 (by decide)
    have hc2 : carry q2 L=0 := hc.2.2.1 (by decide)
    have ha0 : Admissible L q0 := canonical_admissible _ _ _ hrun.start
    have ha1 : Admissible L q1 := nongrowth_admissible q0 L ha0 hc0
    have ha2 : Admissible L q2 := nongrowth_admissible q1 L ha1 hc1
    have he0 : q0 0=1 := four_run_outer_one t L d e hrun
    obtain ⟨hq1,hq2,hdhead⟩ := four_heads t L d e hrun hlow
    have head1 : q1 0=2 := hq1
    have head2 : q2 0=4 := hq2
    let qs : List Row :=
      [⟨W,columnSum h W⟩,⟨W,columnSum g W⟩,⟨L,q0⟩,⟨L,q1⟩,⟨L,q2⟩]
    have hchain : PhysicalChain spec qs (columnSum d L) := by
      refine ⟨fit_three W 0 5 0 9 _ hah (Or.inl rfl) hhc hh0 hh1 hh2,?_,
        fit_two W 1 10 0 _ (canonical_admissible _ _ _ hg)
          (Or.inr rfl) hov hg0 hsecond,?_,
        fit_one L 0 1 q0 ha0 (Or.inl rfl) hc0 he0,?_,
        fit_one L 0 2 q1 ha1 (Or.inl rfl) hc1 head1,?_,
        fit_one L 0 4 q2 ha2 (Or.inl rfl) hc2 head2,?_,True.intro⟩
      · intro i hi
        exact hcols i (by omega)
      · intro i hi
        exact hge i (by omega)
      · intro i _hi
        rfl
      · intro i _hi
        rfl
      · intro i hi
        exact four_final_columns t L d e hrun i (by omega)
    have hinit : physicalCells spec qs 1 ∈ starts := by
      rw [physical_initials spec qs (columnSum d L) hchain]
      rcases hdhead with h8 | h9
      · simp [starts,initial,spec,qs,headCells,chainInput,initialCell,
          hh0,hg0,he0,head1,head2,h8]
      · simp [starts,initial,spec,qs,headCells,chainInput,initialCell,
          hh0,hg0,he0,head1,head2,h9]
    have hstep (i : Nat) (hi0 : 0<i) (hi : i<W) :
        Next spec i (columnSum d L i)
          (physicalCells spec qs i) (physicalCells spec qs (i+1)) := by
      apply physical_next _ _ _ _ _ i hchain hi0
      intro a ha
      simp only [qs,List.mem_cons,List.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    exact False.elim (no_two_small_columns
      (physicalCells spec qs 1) (physicalCells spec qs 2) (physicalCells spec qs 3)
      (columnSum d L 1) (columnSum d L 2) hinit
      (hlow 1 (by omega)) (hlow 2 (by omega))
      (hstep 1 (by omega) (by omega)) (hstep 2 (by omega) (by omega)))
  · obtain ⟨hh0,_hh1⟩ := two_values (columnSum h K) 9 10 hgood
    have hn0 : nextColumns (columnSum h K) K 0=10 :=
      (hcols 0 (by omega)).trans hg0
    have hhc := nine_to_ten_carry (columnSum h K) K hah hh0 hn0
    have hKW : K+1=W := by
      simpa only [nextWidth,hhc,show (1:Nat) ≠ 0 by decide,if_false] using hwidth
    have hK : K=W-1 := by omega
    subst K
    exact ⟨h,hh,hhc,hgood,hcols⟩

#print axioms four_run_zero_second_predecessor_growth

end Actual196NongrowthFourDoubleGrowth
