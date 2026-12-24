import P196.V3ProtectedFront.RootClockOrdinary
import P196.V3ProtectedFront.Window
import P196.PaperRegularNoReturn.Bridge

/-! Actual source prefixes that reset the inward carry at leading coefficient
eight.  The centre is arbitrary.  Existing list/canonical compatibility and
the accepted scalar-to-ordinary clock theorem supply the semantic bridge.
No assertion that an original V3 source reaches these prefixes is made here. -/
namespace V3ProtectedFront.RootClockPrefix

open DecimalDigits FoldedDecimal OverflowCarryNormalization

/-- A coefficient at most eight resets the actual carry, and the intervening
nines preserve that zero. Symmetry puts this reset immediately inside the
leading coefficient, irrespective of all remaining coefficients. -/
theorem actual_control_reset (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hfit : k+2≤L)
    (hnines : ∀ i, i<k → q (i+1)=9) (hsmall : q (k+1)≤8) :
    ActualScalar.actualControl q L=false := by
  apply (ActualScalar.actualControl_false_iff q L ha).2
  let r := L-(k+2)
  have hr : r+k+2=L := by dsimp [r]; omega
  have hc := carry_bounded q L ha.2.2.1 r (by omega)
  have hs := ha.2.2.2.1 r (by omega)
  have he : L-1-r=k+1 := by omega
  rw [he] at hs
  have hreset : carry q (r+1)=0 := by
    rw [carry,hs]
    omega
  have hrun : ∀ i, i≤k → carry q (r+1+i)=0 := by
    intro i
    induction i with
    | zero => intro _; simpa only [Nat.add_zero] using hreset
    | succ i ih =>
      intro hi
      have hc0 := ih (by omega)
      have hs0 := ha.2.2.2.1 (r+1+i) (by omega)
      have he0 : L-1-(r+1+i)=(k-1-i)+1 := by omega
      rw [he0,hnines (k-1-i) (by omega)] at hs0
      have hi0 : r+1+(i+1)=(r+1+i)+1 := by omega
      rw [hi0,carry,hs0,hc0]
  have hend : r+1+k=L-1 := by omega
  simpa only [hend] using hrun k (Nat.le_refl k)

/-- Any positive ordinary number whose actual pairword starts with
`8, 9, ..., 9, x` for `x≤8` loses the alternating length clock at some
transition indexed from zero through eight. The suffix is unrestricted. -/
theorem ordinary_reset_clock_mismatch (N k x : Nat) (R : List Nat)
    (hN : 0<N) (hx : x≤8)
    (hp : Window.sourceWord N=8::(List.replicate k 9++x::R)) :
    ∃ t, t≤8 ∧
      DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N (t+1)) ≠
        DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N t)+t%2 := by
  let D := Agent120.Neutral.digits 10 N
  let d := PaperRegularNoReturn.digitAt D
  let q := PaperRegularNoReturn.digitAt (Window.sourceWord N)
  let L := D.length
  have hv : Agent120.Neutral.val 10 D=N :=
    Agent120.Neutral.val_digits 10 (by decide) N
  have hne : D≠[] := by
    intro he
    rw [he] at hv
    change 0=N at hv
    omega
  have hcan := PaperRegularNoReturn.list_canonical 10 D hne
    (MultiCounterJunction.NoGo.digits_canonical 10 N (by decide) hN)
  have hc : Canonical N d L := by
    have h := (Agent422DecimalCompatibility.canonical_iff
      (Agent120.Neutral.val 10 D) d L).1 hcan
    rwa [hv] at h
  have hrep : ∀ i, i<L → columnSum d L i=q i := by
    intro i hi
    simpa only [Agent422DecimalCompatibility.columnSum_eq,d,q,L,
      Window.sourceWord,D] using PaperRegularNoReturn.columnSum_list D i hi
  have ha : Admissible L q := NormalizationBridge.admissible_congr _ _ _
    (NormalizationBridge.canonical_admissible N d L hc) hrep
  have hlen : L=(Window.sourceWord N).length := by
    exact (MultiCounterJunction.NoGo.pairs_length D).symm
  have hfit : k+2≤L := by
    rw [hlen,hp]
    simp only [List.length_cons,List.length_append,List.length_replicate]
    omega
  have hh : q 0=8 := by
    change ((Window.sourceWord N)[0]?).getD 0=8
    rw [hp]
    rfl
  have hnines : ∀ i, i<k → q (i+1)=9 := by
    intro i hi
    change ((Window.sourceWord N)[i+1]?).getD 0=9
    rw [hp,List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa only [List.length_replicate] using hi),
      List.getElem?_replicate_of_lt hi]
    rfl
  have hsmall : q (k+1)≤8 := by
    change ((Window.sourceWord N)[k+1]?).getD 0≤8
    rw [hp,List.getElem?_cons_succ,
      List.getElem?_append_right (by simpa only [List.length_replicate] using (Nat.le_refl k))]
    simpa only [List.length_replicate,Nat.sub_self,List.getElem?_cons_zero,
      Option.getD_some] using hx
  have hz := actual_control_reset q L k ha hfit hnines hsmall
  have hhead : ScalarOrbit.outerAt q L 0=8 := hh
  have hzero : ScalarOrbit.controlAt q L 0=false := hz
  simpa only [Nat.zero_add] using
    RootClockOrdinary.ordinary_zero_carry_clock_mismatch N d q L 0 hc hrep hhead hzero

/-- The first observed prefix class; no width or centre hypothesis is needed. -/
theorem ordinary_eight_eight_clock_mismatch (N : Nat) (hN : 0<N)
    (hp : (Window.sourceWord N).take 2=[8,8]) :
    ∃ t, t≤8 ∧
      DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N (t+1)) ≠
        DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N t)+t%2 := by
  apply ordinary_reset_clock_mismatch N 0 8 ((Window.sourceWord N).drop 2) hN (by decide)
  have h := List.take_append_drop 2 (Window.sourceWord N)
  rw [hp] at h
  exact h.symm

/-- The second observed prefix class; the middle nine transmits the reset. -/
theorem ordinary_eight_nine_zero_clock_mismatch (N : Nat) (hN : 0<N)
    (hp : (Window.sourceWord N).take 3=[8,9,0]) :
    ∃ t, t≤8 ∧
      DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N (t+1)) ≠
        DecimalQuantitativeMass.decimalLength (Agent120.Neutral.orbit 10 N t)+t%2 := by
  apply ordinary_reset_clock_mismatch N 1 0 ((Window.sourceWord N).drop 3) hN (by decide)
  have h := List.take_append_drop 3 (Window.sourceWord N)
  rw [hp] at h
  exact h.symm

#print axioms actual_control_reset
#print axioms ordinary_reset_clock_mismatch
#print axioms ordinary_eight_eight_clock_mismatch
#print axioms ordinary_eight_nine_zero_clock_mismatch
end V3ProtectedFront.RootClockPrefix
