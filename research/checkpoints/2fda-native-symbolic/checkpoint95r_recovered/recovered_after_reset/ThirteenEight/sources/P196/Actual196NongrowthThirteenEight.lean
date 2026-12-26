import P196.Actual196NongrowthNineTenHistory
import P196.Actual196NongrowthNineFiveHistory
import P196.Actual196NongrowthThirteenEightHistory
import P196.Actual196NongrowthThirteenEightFinite
import P196.Actual196AZeroTagTwoFourteenPhysical

/-!
Recovery of the same actual [13,8] nongrowth predecessor obstruction.
The original computed-only text was lost; this source has a new identity.
All twelve physical rows are the same canonical history and its ordinary
iterates. The finite obstruction is Root's separately reconstructed module.
This excludes only the [13,8] alternative, preserving [1,3] and [13,17].
Strict compilation and dependency verification remain pending.
-/
namespace Actual196NongrowthThirteenEight

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Direct196Nongrowth.GlobalFrontier Direct196Nongrowth.FourEntry
open Actual196AZeroTagTwoFourteenClock Actual196AZeroTagTwoFourteenPhysical
open Actual196NongrowthThirteenEightFinite
open Actual196NongrowthThirteenEightHistory
open Actual196NongrowthNineFiveHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem three_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) : q 0=a ∧ q 1=b ∧ q 2=c := by
  have h := (prefix_three q).symm.trans hp
  simpa using h

/-- No independent row is substituted into the twelve-row physical path. -/
theorem four_run_thirteen_eight_impossible
    (t L W K R : Nat) (d e g h j k u q : Nat → Nat)
    (ht : 112≤t) (hrun : NongrowthRun t L 4 d e)
    (hlow : ∀ i, i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-4)) g W)
    (hov : carry (columnSum g W) W=1)
    (hsecond : columnSum g W 1=0)
    (hh : Canonical (orbit 196 (t-5)) h (W-1))
    (hhc : carry (columnSum h (W-1)) (W-1)=1)
    (hhp : wordPrefix (columnSum h (W-1)) 2=[9,10])
    (hj : Canonical (orbit 196 (t-6)) j K)
    (hjc : carry (columnSum j K) K=1)
    (hjp : wordPrefix (columnSum j K) 2=[18,10])
    (hjwidth : K+1=W-1)
    (hk : Canonical (orbit 196 (t-7)) k K)
    (hkc : carry (columnSum k K) K=0)
    (hkp : wordPrefix (columnSum k K) 2=[9,5])
    (hu : Canonical (orbit 196 (t-8)) u K)
    (huc : carry (columnSum u K) K=0)
    (hup : wordPrefix (columnSum u K) 2=[4,12])
    (hq : Canonical (orbit 196 (t-9)) q R)
    (hqc : carry (columnSum q R) R=1)
    (hqp : wordPrefix (columnSum q R) 2=[13,8])
    (hqwidth : R+1=K)
    (hhg : ∀ i, i<W → nextColumns (columnSum h (W-1)) (W-1) i=columnSum g W i)
    (hjh : ∀ i, i<W-1 → nextColumns (columnSum j K) K i=columnSum h (W-1) i)
    (hkj : ∀ i, i<K → nextColumns (columnSum k K) K i=columnSum j K i)
    (huk : ∀ i, i<K → nextColumns (columnSum u K) K i=columnSum k K i)
    (hqu : ∀ i, i<K → nextColumns (columnSum q R) R i=columnSum u K i) : False := by
  obtain ⟨hWL,hg0,hge⟩ :=
    four_run_incoming_overflow_outer_ten t L W d e g hrun hg hov
  have hK := Actual196SmallPairPredecessors.canonical_late_width
    (t-7) K k (by omega) hk
  obtain ⟨hh0,hh1⟩ := two_values (columnSum h (W-1)) 9 10 hhp
  obtain ⟨hj0,hj1⟩ := two_values (columnSum j K) 18 10 hjp
  obtain ⟨hk0,hk1⟩ := two_values (columnSum k K) 9 5 hkp
  obtain ⟨hu0,hu1⟩ := two_values (columnSum u K) 4 12 hup
  obtain ⟨hq0,hq1⟩ := two_values (columnSum q R) 13 8 hqp
  have hkn : nextColumns (columnSum k K) K 1=10 :=
    (hkj 1 (by omega)).trans hj1
  obtain ⟨e6,e3,e12,h6,h3,h12,hRmin,hc6,hc3,hc12,hp6,hp3,hp12,h6q,h36,h123⟩ :=
    actual_thirteen_eight_older_history (t-9) R K q
      (columnSum u K) (columnSum k K) (by omega) hq
      (canonical_admissible _ _ _ hu) (canonical_admissible _ _ _ hk)
      hqwidth hqc huc hkc hqp hu0 hu1 hk0 hk1 hqu huk hkn
  rw [show (t-9)-1=t-10 by omega] at h6
  rw [show (t-9)-2=t-11 by omega] at h3
  rw [show (t-9)-3=t-12 by omega] at h12
  obtain ⟨h120,h121,h122⟩ := three_values (columnSum e12 (R-1)) 12 13 9 hp12
  obtain ⟨h30,h31,h32⟩ := three_values (columnSum e3 R) 3 7 3 hp3
  have h60 : columnSum e6 R 0=6 := by
    rcases hp6 with hs | hs
    · exact (three_values _ 6 14 6 hs).1
    · exact (three_values _ 6 14 7 hs).1
  have h61 : columnSum e6 R 1=14 := by
    rcases hp6 with hs | hs
    · exact (three_values _ 6 14 6 hs).2.1
    · exact (three_values _ 6 14 7 hs).2.1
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
  obtain ⟨hhead1,hhead2,hdhead⟩ := four_heads t L d e hrun hlow
  have head1 : q1 0=2 := hhead1
  have head2 : q2 0=4 := hhead2
  let qs : List Row :=
    [⟨R-1,columnSum e12 (R-1)⟩,⟨R,columnSum e3 R⟩,
     ⟨R,columnSum e6 R⟩,⟨R,columnSum q R⟩,
     ⟨K,columnSum u K⟩,⟨K,columnSum k K⟩,⟨K,columnSum j K⟩,
     ⟨W-1,columnSum h (W-1)⟩,⟨W,columnSum g W⟩,
     ⟨L,q0⟩,⟨L,q1⟩,⟨L,q2⟩]
  have hchain : PhysicalChain spec qs (columnSum d L) := by
    refine ⟨fit_three (R-1) 1 12 13 9 _ (canonical_admissible _ _ _ h12)
        (Or.inr rfl) hc12 h120 h121 h122,?_,
      fit_three R 0 3 7 3 _ (canonical_admissible _ _ _ h3)
        (Or.inl rfl) hc3 h30 h31 h32,?_,
      fit_two R 0 6 14 _ (canonical_admissible _ _ _ h6)
        (Or.inl rfl) hc6 h60 h61,?_,
      fit_two R 1 13 8 _ (canonical_admissible _ _ _ hq)
        (Or.inr rfl) hqc hq0 hq1,?_,
      fit_two K 0 4 12 _ (canonical_admissible _ _ _ hu)
        (Or.inl rfl) huc hu0 hu1,?_,
      fit_two K 0 9 5 _ (canonical_admissible _ _ _ hk)
        (Or.inl rfl) hkc hk0 hk1,?_,
      fit_two K 1 18 10 _ (canonical_admissible _ _ _ hj)
        (Or.inr rfl) hjc hj0 hj1,?_,
      fit_two (W-1) 1 9 10 _ (canonical_admissible _ _ _ hh)
        (Or.inr rfl) hhc hh0 hh1,?_,
      fit_two W 1 10 0 _ (canonical_admissible _ _ _ hg)
        (Or.inr rfl) hov hg0 hsecond,?_,
      fit_one L 0 1 q0 ha0 (Or.inl rfl) hc0 he0,?_,
      fit_one L 0 2 q1 ha1 (Or.inl rfl) hc1 head1,?_,
      fit_one L 0 4 q2 ha2 (Or.inl rfl) hc2 head2,?_,True.intro⟩
    · intro i hi
      exact h123 i (by omega)
    · intro i hi
      exact h36 i (by omega)
    · intro i hi
      exact h6q i (by omega)
    · intro i hi
      exact hqu i (by omega)
    · intro i hi
      exact huk i (by omega)
    · intro i hi
      exact hkj i (by omega)
    · intro i hi
      exact hjh i (by omega)
    · intro i hi
      exact hhg i (by omega)
    · intro i hi
      exact hge i (by omega)
    · intro i _hi
      rfl
    · intro i _hi
      rfl
    · intro i hi
      exact four_final_columns t L d e hrun i (by omega)
  have hinit : physicalCells spec qs 1∈initials := by
    rw [physical_initials spec qs (columnSum d L) hchain]
    rcases hdhead with h8 | h9
    · simp [initials,initial0,initial1,spec,qs,headCells,chainInput,initialCell,
        h120,h30,h60,hq0,hu0,hk0,hj0,hh0,hg0,he0,head1,head2,h8]
    · simp [initials,initial0,initial1,spec,qs,headCells,chainInput,initialCell,
        h120,h30,h60,hq0,hu0,hk0,hj0,hh0,hg0,he0,head1,head2,h9]
  have hstep (i : Nat) (hi0 : 1≤i) (hi : i≤3) :
      Next spec i (columnSum d L i)
        (physicalCells spec qs i) (physicalCells spec qs (i+1)) := by
    apply physical_next _ _ _ _ _ i hchain (by omega)
    intro a ha
    simp only [qs,List.mem_cons,List.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  exact three_small_columns_impossible (physicalCells spec qs) (columnSum d L)
    hinit hstep (by intro i _hi0 hi; exact hlow i (by omega))

/-- Refine only the existing [9,5] branch, preserving its named predecessors. -/
theorem four_run_nine_five_correlated_history
    (t L W K : Nat) (d e g h j k : Nat → Nat)
    (ht : 112≤t) (hrun : NongrowthRun t L 4 d e)
    (hlow : ∀ i, i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-4)) g W)
    (hov : carry (columnSum g W) W=1)
    (hsecond : columnSum g W 1=0)
    (hh : Canonical (orbit 196 (t-5)) h (W-1))
    (hhc : carry (columnSum h (W-1)) (W-1)=1)
    (hhp : wordPrefix (columnSum h (W-1)) 2=[9,10])
    (hj : Canonical (orbit 196 (t-6)) j K)
    (hjc : carry (columnSum j K) K=1)
    (hjp : wordPrefix (columnSum j K) 2=[18,10])
    (hjwidth : K+1=W-1)
    (hk : Canonical (orbit 196 (t-7)) k K)
    (hkc : carry (columnSum k K) K=0)
    (hkp : wordPrefix (columnSum k K) 2=[9,5])
    (hhg : ∀ i, i<W → nextColumns (columnSum h (W-1)) (W-1) i=columnSum g W i)
    (hjh : ∀ i, i<W-1 → nextColumns (columnSum j K) K i=columnSum h (W-1) i)
    (hkj : ∀ i, i<K → nextColumns (columnSum k K) K i=columnSum j K i) :
    ∃ (u q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-8)) u K ∧
      Canonical (orbit 196 (t-9)) q R ∧ 28≤R ∧
      carry (columnSum u K) K=0 ∧ wordPrefix (columnSum u K) 2=[4,12] ∧
      (∀ i, i<K → nextColumns (columnSum u K) K i=columnSum k K i) ∧
      (∀ i, i<K → nextColumns (columnSum q R) R i=columnSum u K i) ∧
      ((R=K ∧ carry (columnSum q R) R=0 ∧
        wordPrefix (columnSum q R) 2=[2,6] ∧
        ∃ r : Nat → Nat,
          Canonical (orbit 196 (t-10)) r K ∧
          carry (columnSum r K) K=0 ∧ wordPrefix (columnSum r K) 2=[1,3] ∧
          ∀ i, i<K → nextColumns (columnSum r K) K i=columnSum q R i) ∨
       (R+1=K ∧ carry (columnSum q R) R=1 ∧
        wordPrefix (columnSum q R) 2=[13,17])) := by
  have hK := Actual196SmallPairPredecessors.canonical_late_width
    (t-7) K k (by omega) hk
  have hj1 := (two_values (columnSum j K) 18 10 hjp).2
  have hn : nextColumns (columnSum k K) K 1=10 :=
    (hkj 1 (by omega)).trans hj1
  obtain ⟨u,q,R,hu,hq,hR,huc,hup,huk,hqu,hcases⟩ :=
    actual_nine_five_correlated_history (t-7) K k (by omega) hk hkp hkc hn
  rw [show (t-7)-1=t-8 by omega] at hu
  rw [show (t-7)-2=t-9 by omega] at hq
  rw [show (t-7)-3=t-10 by omega] at hcases
  rcases hcases with hsmall | ⟨hqwidth,hqc,hqp⟩
  · exact ⟨u,q,R,hu,hq,hR,huc,hup,huk,hqu,Or.inl hsmall⟩
  · rcases hqp with hbad | hgood
    · exact False.elim (four_run_thirteen_eight_impossible
        t L W K R d e g h j k u q ht hrun hlow hg hov hsecond
        hh hhc hhp hj hjc hjp hjwidth hk hkc hkp hu huc hup
        hq hqc hbad hqwidth hhg hjh hkj huk hqu)
    · exact ⟨u,q,R,hu,hq,hR,huc,hup,huk,hqu,
        Or.inr ⟨hqwidth,hqc,hgood⟩⟩

#print axioms four_run_thirteen_eight_impossible
#print axioms four_run_nine_five_correlated_history
end Actual196NongrowthThirteenEight
