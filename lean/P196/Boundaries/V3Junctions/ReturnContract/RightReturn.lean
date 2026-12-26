import P196.Boundaries.V3Junctions.SourceConnection.Attainment
import P196.Boundaries.V3Junctions.SourceConnection.Regroup
import P196.Boundaries.V3Junctions.RefillSources.FixedBarrier

/-! The exact phase-two return connection for the symbolic phase-four
producer. Both cuts retain the complete computed cap plus original port.
The result excludes this immediate connection only, not the entire fibre,
other producers, later returns, or a junction leaving the opposed channel. -/
namespace V3ReturnContract.RightReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The existing actual opposed even map fixes these first two coefficients
for every bounded continuation of the returned a=5 source head. -/
theorem even_ten_fourteen_prefix (t : Nat) (D : List Nat)
    (ht : t%2=0) (hD : ∀ v ∈ D, v≤18) :
    ∃ T, capNext t (10::14::D)=0::6::T := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv
    exact hD v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide) D.reverse (rightCarry t)
    hDr (rightCarry_le t)
  have hq : (14+(norm 10 D.reverse (rightCarry t)).2)/10=1 := by omega
  have hh : highCarry t (10::14::D)=1 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]
  have hi : capIn t (10::14::D)=0 := by simp [capIn,hh]
  have hp : (capNext t (10::14::D)).take 2=[0,6] := by
    rw [V3RefillSources.even_cap_whole t _ ht]
    simp [hi,hh,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]
  refine ⟨(capNext t (10::14::D)).drop 2,?_⟩
  simpa only [hp,List.cons_append,List.nil_append] using
    (List.take_append_drop 2 (capNext t (10::14::D))).symm

/-- The next actual opposed odd map has head one independently of every
bounded remaining coefficient; its complete original RIGHT port is retained. -/
theorem odd_zero_six_raw_head (t : Nat) (D : List Nat)
    (ht : t%2=1) (hD : ∀ v ∈ D, v≤18) :
    (capNext t (0::6::D)++capPort t (0::6::D)).headD 0=1 := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv
    exact hD v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide) D.reverse (rightCarry t)
    hDr (rightCarry_le t)
  have hq : (6+(norm 10 D.reverse (rightCarry t)).2)/10=0 := by omega
  have hh : highCarry t (0::6::D)=0 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]
  have hi : capIn t (0::6::D)=1 := by simp [capIn,hh]
  simp [capNext,ht,capOdd,hi,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]

private theorem cut_preserves_zero_six (t j p : Nat) (T H R : List Nat)
    (hv : V t=[2,5,5])
    (hcut : (0::6::T)++H=List.replicate j 9++(R++rp (V t) p)) :
    j=0 ∧ ∃ D, R=0::6::D := by
  cases j with
  | succ j => simp [List.replicate_succ] at hcut
  | zero =>
    refine ⟨rfl,?_⟩
    simp only [List.replicate_zero,List.nil_append,List.cons_append] at hcut
    cases R with
    | nil =>
      cases p with
      | zero => simp [rp] at hcut
      | succ p => simp [rp_succ',hv] at hcut
    | cons x R =>
      cases R with
      | nil =>
        cases p with
        | zero => simp [rp] at hcut
        | succ p => simp [rp_succ',hv] at hcut
      | cons y D =>
        simp only [List.cons_append,List.cons.injEq] at hcut
        rcases hcut with ⟨hx,hy,_⟩
        subst x
        subst y
        exact ⟨D,rfl⟩

/-- No leading-neutral emission or nonnegative inner-tile trim in either
of these two complete cap/port cuts connects the returned source head to
the phase-four producer. Actual bounded cap normalizations are used. -/
theorem no_two_moving_cuts_to_producer
    (t j p k r : Nat) (D R : List Nat) (m : RefillGauge)
    (ht : t%6=2) (hD : ∀ v ∈ D, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hfirst : capNext t (10::14::D)++capPort t (10::14::D)=
      List.replicate j 9++(R++rp (V (t+1)) p)) :
    capNext (t+1) R++capPort (t+1) R ≠
      List.replicate k 9++(V3SourceConnection.producer m++rp (V (t+2)) r) := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hm : (t+1)%6=3 := by omega
  have hv : V (t+1)=[2,5,5] := by simp [V,hm,N76AssemblyMod11.innerBands]
  obtain ⟨T,hT⟩ := even_ten_fourteen_prefix t D he hD
  obtain ⟨_,D1,hR1⟩ := cut_preserves_zero_six (t+1) j p T
    (capPort t (10::14::D)) R hv (by simpa only [hT] using hfirst)
  have hD1 : ∀ v ∈ D1, v≤18 := by
    intro v hv
    exact hR v (by rw [hR1]; simp [hv])
  have hh := odd_zero_six_raw_head (t+1) D1 ho hD1
  rw [←hR1] at hh
  intro hsecond
  rw [hsecond] at hh
  cases k with
  | zero => simp [V3SourceConnection.producer] at hh
  | succ k => simp [List.replicate_succ] at hh

/-- The actual F(5) successor supplied after the attained refund cannot
close immediately through this producer, even with both moving cuts.
The existing whole-word regrouping charges 2*j neutral cells per emitted
RIGHT prefix; the cut equations themselves do not posit free stock. -/
theorem returned_five_no_immediate_producer
    (t j p k r : Nat) (R : List Nat) (m : RefillGauge)
    (ht : t%6=0) (hR : ∀ v ∈ R, v≤18)
    (hfirst :
      capNext (t+2) (capNext (t+1) (nineEntryTarget 5))++
        capPort (t+2) (capNext (t+1) (nineEntryTarget 5))=
      List.replicate j 9++(R++rp (V (t+3)) p)) :
    capNext (t+3) R++capPort (t+3) R ≠
      List.replicate k 9++(V3SourceConnection.producer m++rp (V (t+4)) r) := by
  have hg := (nine_entry_phase1 t 5 ht (by decide)).2.2.1
  rw [hg] at hfirst
  have hd : ∀ v ∈ [9,2,9,10], v≤18 := by decide
  have h := no_two_moving_cuts_to_producer (t+2) j p k r [9,2,9,10] R m
    (by omega) hd hR (by simpa only [Nat.add_assoc] using hfirst)
  simpa only [Nat.add_assoc] using h

#print axioms even_ten_fourteen_prefix
#print axioms odd_zero_six_raw_head
#print axioms no_two_moving_cuts_to_producer
#print axioms returned_five_no_immediate_producer
end V3ReturnContract.RightReturn
