import P196.CarrySwitchOriginalSuppliedPeriodicTail
import P196.Direct196Overflow.MaskPopulation

/-! A necessary modular clock for supplied original decimal196 affine tails.
The new attachment transports the ordered stock midpoint identity to the
weighted mass of the original half-row, retaining its exact true center.
The public literal196 digit-sum phase theorem is reused without reproof.

The private realizes_fits declaration is copied literally, with attribution,
from qualified CarrySwitchStockLineage b3544bca6184978da2c6a02272ce8b56fe9feb73.
SOURCE_ONLY_UNCOMPILED. MaskPopulation source af781b458edd0809998f40cd1c162d2fd95a2a75
was fully read; its original qualified object is not in the current94 bank.
No provider replay or compilation is authorized by this source packet.
This proves parity only; divisibility by six is not inferred. -/
namespace N152CarrySeparation.CarrySwitchOriginal196PeriodParity

open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (actualStock cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
open DecimalMass (wordSum digitSum)
open P196.Direct196Overflow.Population (phase orbit_mass_phase)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem realizes_fits (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) (h : Realizes q L threshold c K n) :
    Fits K (markedPattern c.1.1 c.2) (actualRuns q L n) := by
  rcases h with ⟨hControl,hFit⟩
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=c.1.1 ∧
    centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hControl
  have hLength : (actualRuns q L n).length=c.1.1.length := by
    have hl := congrArg List.length hControl.2.1
    simpa only [List.length_map] using hl
  apply fits_of_getD
  · simpa only [markedPattern,List.length_ofFn] using hLength.symm
  · intro i hi
    have hiP : i<c.1.1.length := by
      simpa only [markedPattern,List.length_ofFn] using hi
    have hiR : i<(actualRuns q L n).length := by omega
    have hiMap : i<((actualRuns q L n).map Prod.fst).length := by
      simpa only [List.length_map] using hiR
    have hGet : (markedPattern c.1.1 c.2).getD i (0,none) =
        (c.1.1[i],c.2 ⟨i,hiP⟩) := by
      rw [getD_at _ i _ hi]
      simp only [markedPattern,List.getElem_ofFn]
      change (c.1.1[i],c.2 ⟨i,hiP⟩)=(c.1.1[i],c.2 ⟨i,hiP⟩)
      rfl
    rw [hGet]
    refine ⟨?_,hFit ⟨i,hiP⟩⟩
    have hh := congrArg (fun xs : List Nat => xs.getD i 0) hControl.2.1
    change ((actualRuns q L n).map Prod.fst).getD i 0=c.1.1.getD i 0 at hh
    rw [getD_at _ i 0 hiMap,getD_at _ i 0 hiP,List.getElem_map] at hh
    rw [getD_at _ i (0,0) hiR]
    exact hh.symm

private theorem nat_sum_append (xs ys : List Nat) :
    (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil =>
      simp only [List.nil_append,List.sum_nil,Nat.zero_add]
  | cons a xs ih =>
      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem nat_sum_reverse (xs : List Nat) :
    xs.reverse.sum=xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.reverse_cons,nat_sum_append,ih]
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      exact Nat.add_comm _ _

private theorem coefficientWord_sum (q : Nat → Nat) (L : Nat) :
    (coefficientWord q L).sum=wordSum q L := by
  induction L generalizing q with
  | zero => rfl
  | succ L ih =>
      rw [DecimalMass.wordSum_shift]
      change (List.ofFn (fun i : Fin (L+1) => q i.val)).sum =
        q 0+wordSum (fun i => q (i+1)) L
      rw [List.ofFn_succ]
      change q 0+(coefficientWord (fun i => q (i+1)) L).sum =
        q 0+wordSum (fun i => q (i+1)) L
      rw [ih]

/-- Equal stock second differences imply equal weighted expanded-word
second differences. Finite coordinates remain literal equal lengths. -/
private theorem expanded_mass_midpoint (K : Nat)
    (ps : List MarkedRun) (rs0 rs1 rs2 : List Run)
    (h0 : Fits K ps rs0) (h1 : Fits K ps rs1) (h2 : Fits K ps rs2)
    (hStock : ∀ i : Nat,
      ((stockLengths ps rs0).getD i 0 : Int)+
        ((stockLengths ps rs2).getD i 0 : Int)=
          2*((stockLengths ps rs1).getD i 0 : Int)) :
    (expand rs0).sum+(expand rs2).sum=2*(expand rs1).sum := by
  induction ps generalizing rs0 rs1 rs2 with
  | nil =>
      cases rs0 <;> cases rs1 <;> cases rs2 <;>
        simp_all only [Fits,expand,List.sum_nil,Nat.zero_add,Nat.mul_zero]
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs0 with
      | nil => exact False.elim h0
      | cons r0 rs0 =>
          cases rs1 with
          | nil => exact False.elim h1
          | cons r1 rs1 =>
              cases rs2 with
              | nil => exact False.elim h2
              | cons r2 rs2 =>
                  rcases r0 with ⟨a0,n0⟩
                  rcases r1 with ⟨a1,n1⟩
                  rcases r2 with ⟨a2,n2⟩
                  change a=a0 ∧ coordinateMatch o K n0 ∧ Fits K ps rs0 at h0
                  change a=a1 ∧ coordinateMatch o K n1 ∧ Fits K ps rs1 at h1
                  change a=a2 ∧ coordinateMatch o K n2 ∧ Fits K ps rs2 at h2
                  rcases h0 with ⟨ha0,hn0,ht0⟩
                  rcases h1 with ⟨ha1,hn1,ht1⟩
                  rcases h2 with ⟨ha2,hn2,ht2⟩
                  subst a0
                  subst a1
                  subst a2
                  have hHead : n0+n2=2*n1 := by
                    cases o with
                    | none =>
                        have hh := hStock 0
                        change (n0 : Int)+(n2 : Int)=2*(n1 : Int) at hh
                        omega
                    | some b =>
                        change n0=b at hn0
                        change n1=b at hn1
                        change n2=b at hn2
                        omega
                  have hTail : ∀ i : Nat,
                      ((stockLengths ps rs0).getD i 0 : Int)+
                        ((stockLengths ps rs2).getD i 0 : Int)=
                          2*((stockLengths ps rs1).getD i 0 : Int) := by
                    intro i
                    cases o with
                    | none =>
                        have hh := hStock (i+1)
                        simpa only [stockLengths,List.getD_cons_succ] using hh
                    | some b =>
                        have hh := hStock i
                        simpa only [stockLengths] using hh
                  have hRest := ih rs0 rs1 rs2 ht0 ht1 ht2 hTail
                  have hWeighted := congrArg (fun x : Nat => x*a) hHead
                  change (n0+n2)*a=(2*n1)*a at hWeighted
                  rw [Nat.add_mul,Nat.mul_assoc] at hWeighted
                  simp only [expand,nat_sum_append,List.sum_replicate_nat]
                  omega

private theorem actual_mass_decomposition (q : Nat → Nat) (L t : Nat)
    (ha : FoldedDecimal.Admissible L q) :
    wordSum (rows q L t) (fullWidth q L t)=
      2*(expand (actualRuns q L t)).sum+
        (centerWord (rows q L t) (fullWidth q L t)).sum := by
  have hA := CarryHistory.iterPairs_admissible q L t ha
  have hWhole := (physical_carry_tracks (rows q L t) (fullWidth q L t)
    hA.2.2.2.1).whole_word
  have hSum := congrArg (fun w : List Nat => w.sum) hWhole
  change (coefficientWord (rows q L t) (fullWidth q L t)).sum =
    ((halfWord (rows q L t) (fullWidth q L t)++
      centerWord (rows q L t) (fullWidth q L t))++
      (halfWord (rows q L t) (fullWidth q L t)).reverse).sum at hSum
  rw [coefficientWord_sum,nat_sum_append,nat_sum_append,nat_sum_reverse] at hSum
  have hExpand := (reducedRuns_spec
    (halfWord (rows q L t) (fullWidth q L t))).2
  change expand (actualRuns q L t)=
    halfWord (rows q L t) (fullWidth q L t) at hExpand
  simp only [← hExpand] at hSum
  omega

/-- The three actual same-phase complete row masses have zero second
difference. Every stock and the true center retain the supplied n. -/
theorem supplied_periodic_mass_midpoint
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    wordSum (rows q L n) (fullWidth q L n)+
      wordSum (rows q L (n+p*2)) (fullWidth q L (n+p*2))=
        2*wordSum (rows q L (n+p)) (fullWidth q L (n+p)) := by
  have hTail := supplied_nondepleting_tail q L threshold ha
    c p hp hReturn hNonnegative n hStart
  have hR1 : Realizes q L threshold c (2*p+3) (n+p) := by
    simpa only [Nat.mul_one] using hTail.1 1
  have hR2 := hTail.1 2
  have hPhase2 : iterate profileSuccessor (p*2) c=c := by
    simpa only [Nat.zero_add,iterate] using
      profile_cycle_phase c p hReturn 0 2
  have hStock : ∀ i : Nat,
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0 : Int)+
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L (n+p*2))).getD i 0 : Int)=
      2*((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L (n+p))).getD i 0 : Int) := by
    intro i
    have h1 : actualStock q L c n p i =
        actualStock q L c n 0 i+(1 : Int)*cycleStockShift c p i := by
      simpa only [Nat.mul_one,Nat.zero_add] using hTail.2.2 0 1 i
    have h2 : actualStock q L c n (p*2) i =
        actualStock q L c n 0 i+(2 : Int)*cycleStockShift c p i := by
      simpa only [Nat.zero_add] using hTail.2.2 0 2 i
    unfold actualStock at h1 h2
    rw [hReturn] at h1
    rw [hPhase2] at h2
    simp only [iterate,Nat.add_zero] at h1 h2
    change
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L (n+p))).getD i 0 : Int)=
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0 : Int)+(1 : Int)*cycleStockShift c p i at h1
    change
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L (n+p*2))).getD i 0 : Int)=
      ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0 : Int)+(2 : Int)*cycleStockShift c p i at h2
    simp only [Int.one_mul] at h1
    omega
  have hHalf := expanded_mass_midpoint (2*p+3) (markedPattern c.1.1 c.2)
    (actualRuns q L n) (actualRuns q L (n+p)) (actualRuns q L (n+p*2))
    (realizes_fits q L threshold c (2*p+3) n hStart)
    (realizes_fits q L threshold c (2*p+3) (n+p) hR1)
    (realizes_fits q L threshold c (2*p+3) (n+p*2) hR2) hStock
  have hM0 := actual_mass_decomposition q L n ha
  have hM1 := actual_mass_decomposition q L (n+p) ha
  have hM2 := actual_mass_decomposition q L (n+p*2) ha
  have hC0 : centerWord (rows q L n) (fullWidth q L n)=c.1.2 :=
    hStart.1.2.2
  have hC1 : centerWord (rows q L (n+p)) (fullWidth q L (n+p))=c.1.2 :=
    hR1.1.2.2
  have hC2 : centerWord (rows q L (n+p*2)) (fullWidth q L (n+p*2))=c.1.2 :=
    hR2.1.2.2
  rw [hC0] at hM0
  rw [hC1] at hM1
  rw [hC2] at hM2
  omega

private theorem phase_midpoint_even (n p : Nat)
    (h : (phase n+phase (n+2*p))%9=(2*phase (n+p))%9) :
    p%2=0 := by
  have hGrid : ∀ a b : Fin 6,
      (phase a.val+phase (a.val+2*b.val))%9=
        (2*phase (a.val+b.val))%9 → b.val%2=0 := by
    decide
  have h0 : phase (n%6)=phase n := by
    simp only [phase,Nat.mod_mod]
  have h1 : phase (n%6+p%6)=phase (n+p) := by
    have he : (n%6+p%6)%6=(n+p)%6 := (Nat.add_mod n p 6).symm
    unfold phase
    simp only [he]
  have h2 : phase (n%6+2*(p%6))=phase (n+2*p) := by
    have he : (n%6+2*(p%6))%6=(n+2*p)%6 := by omega
    unfold phase
    simp only [he]
  have hs := hGrid ⟨n%6,Nat.mod_lt n (by decide)⟩
    ⟨p%6,Nat.mod_lt p (by decide)⟩
  have hpSmall : (p%6)%2=0 := hs (by
    change (phase (n%6)+phase (n%6+2*(p%6)))%9=
      (2*phase (n%6+p%6))%9
    rw [h0,h1,h2]
    exact h)
  have he := Nat.mod_mod_of_dvd p (by decide : 2∣6)
  rw [he] at hpSmall
  exact hpSmall

/-- A supplied full-Candidate nondepleting tail of literal196 has even
period. No ActualProfile, low-switch bound, or assumed residue return is used.
The conclusion is parity, not divisibility by six. -/
theorem decimal196_supplied_period_even
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    p%2=0 := by
  have hMass := supplied_periodic_mass_midpoint q L threshold ha
    c p hp hReturn hNonnegative n hStart
  have hM0 := DecimalUnboundedMass.iterPairs_wordSum
    196 d q L n hCanonical hColumns
  have hM1 := DecimalUnboundedMass.iterPairs_wordSum
    196 d q L (n+p) hCanonical hColumns
  have hM2 := DecimalUnboundedMass.iterPairs_wordSum
    196 d q L (n+p*2) hCanonical hColumns
  change wordSum (rows q L n) (fullWidth q L n)=
    2*digitSum (Lychrel196.orbit 196 n) at hM0
  change wordSum (rows q L (n+p)) (fullWidth q L (n+p))=
    2*digitSum (Lychrel196.orbit 196 (n+p)) at hM1
  change wordSum (rows q L (n+p*2)) (fullWidth q L (n+p*2))=
    2*digitSum (Lychrel196.orbit 196 (n+p*2)) at hM2
  have hDigits :
      digitSum (Lychrel196.orbit 196 n)+
        digitSum (Lychrel196.orbit 196 (n+p*2))=
          2*digitSum (Lychrel196.orbit 196 (n+p)) := by omega
  rw [Nat.mul_comm p 2] at hDigits
  have hResidue := congrArg (fun x : Nat => x%9) hDigits
  change
    (digitSum (Lychrel196.orbit 196 n)+
      digitSum (Lychrel196.orbit 196 (n+2*p)))%9=
        (2*digitSum (Lychrel196.orbit 196 (n+p)))%9 at hResidue
  rw [Nat.add_mod,Nat.mul_mod,orbit_mass_phase n,
    orbit_mass_phase (n+2*p),orbit_mass_phase (n+p)] at hResidue
  exact phase_midpoint_even n p hResidue

#print axioms supplied_periodic_mass_midpoint
#print axioms decimal196_supplied_period_even

end N152CarrySeparation.CarrySwitchOriginal196PeriodParity
