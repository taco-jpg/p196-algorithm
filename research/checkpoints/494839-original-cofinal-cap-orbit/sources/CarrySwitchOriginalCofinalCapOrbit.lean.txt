import P196.CarrySwitchOriginalPersistentCapOrbit

/-! Cofinal returns, rather than eventual residence, in one finite-cap family.
A deterministic positive return selector is lifted to exact strictly
increasing original iterate times. A repeat for that selector is therefore
a positive repeat for the physical profileSuccessor. Cofinal cap return,
actuality, stable rank, and cap-family maximality remain explicit.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard37. -/
namespace N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit

open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (halfWidth low)
open N152CarrySeparation.CarrySwitchCofinalProfile (coordinateMatch)
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns actualLengths)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster
  (CandidateAt OrbitCluster actual_stable_orbit_cluster_alternative)
open N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit (FiniteRunCap)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate iterate_add)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- A fixed classical selector is a function of the full Candidate. The
fallback is one actual physical step, not a zero-time identity. A least
return is unnecessary for the repeat-lifting argument. -/
private noncomputable def positiveCapReturnTime (k v : Nat)
    (c : Candidate) : Nat := by
  classical
  exact if h : ∃ s : Nat, 0<s ∧
      FiniteRunCap (iterate profileSuccessor s c) k v
    then Classical.choose h else 1

private noncomputable def positiveCapReturn (k v : Nat)
    (c : Candidate) : Candidate :=
  iterate profileSuccessor (positiveCapReturnTime k v c) c

private noncomputable def positiveCapClock (k v : Nat)
    (c : Candidate) : Nat → Nat
  | 0 => 0
  | s+1 => positiveCapClock k v c s +
      positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c)

private theorem positive_cap_return_time_pos (k v : Nat) (c : Candidate) :
    0<positiveCapReturnTime k v c := by
  classical
  by_cases h : ∃ s : Nat, 0<s ∧
      FiniteRunCap (iterate profileSuccessor s c) k v
  · simpa only [positiveCapReturnTime,dif_pos h] using
      (Classical.choose_spec h).1
  · simpa only [positiveCapReturnTime,dif_neg h] using
      (Nat.zero_lt_succ 0)

private theorem positive_cap_return_has_cap (k v : Nat) (c : Candidate)
    (h : ∃ s : Nat, 0<s ∧
      FiniteRunCap (iterate profileSuccessor s c) k v) :
    FiniteRunCap (positiveCapReturn k v c) k v := by
  classical
  simpa only [positiveCapReturn,positiveCapReturnTime,dif_pos h] using
    (Classical.choose_spec h).2

private theorem positive_cap_clock_lift (k v : Nat) (c : Candidate) :
    ∀ s : Nat, iterate (positiveCapReturn k v) s c =
      iterate profileSuccessor (positiveCapClock k v c s) c := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
      calc
        iterate (positiveCapReturn k v) (s+1) c =
            iterate profileSuccessor
              (positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c))
              (iterate (positiveCapReturn k v) s c) := rfl
        _ = iterate profileSuccessor
              (positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c))
              (iterate profileSuccessor (positiveCapClock k v c s) c) :=
            congrArg (iterate profileSuccessor
              (positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c))) ih
        _ = iterate profileSuccessor
              (positiveCapClock k v c s +
                positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c)) c :=
            (iterate_add profileSuccessor (positiveCapClock k v c s)
              (positiveCapReturnTime k v (iterate (positiveCapReturn k v) s c)) c).symm
        _ = iterate profileSuccessor (positiveCapClock k v c (s+1)) c := rfl

private theorem positive_cap_clock_strict (k v : Nat) (c : Candidate) :
    ∀ a b : Nat, a<b → positiveCapClock k v c a<positiveCapClock k v c b := by
  intro a b
  induction b generalizing a with
  | zero =>
      intro hab
      omega
  | succ b ih =>
      intro hab
      have hStep : positiveCapClock k v c b<positiveCapClock k v c (b+1) := by
        change positiveCapClock k v c b <
          positiveCapClock k v c b +
            positiveCapReturnTime k v (iterate (positiveCapReturn k v) b c)
        have hPositive := positive_cap_return_time_pos k v
          (iterate (positiveCapReturn k v) b c)
        omega
      by_cases hlt : a<b
      · exact Nat.lt_trans (ih a hlt) hStep
      · have he : a=b := by omega
        subst a
        exact hStep

/- Literal credited private cap-transfer declaration from
CarrySwitchOriginalPersistentCapOrbit source1a3d468d. It uses one SAME
actual row and no private compactness or injective-cluster argument. -/
private theorem cluster_finite_run_cap
    (q : Nat → Nat) (L threshold : Nat)
    (xs : Nat → Candidate) (u : Candidate) (k v J : Nat)
    (hCap : ∀ j : Nat, J≤j → FiniteRunCap (xs j) k v)
    (hCluster : OrbitCluster q L threshold xs u) :
    FiniteRunCap u k v := by
  obtain ⟨j,n,hJ,hN,hAt,hU⟩ := hCluster (max J (v+1))
  have hLate : J≤j :=
    Nat.le_trans (Nat.le_max_left J (v+1)) hJ
  obtain ⟨hk,hTag⟩ := hCap j hLate
  have hPattern : (xs j).1.1=u.1.1 :=
    hAt.1.2.1.symm.trans hU.1.2.1
  have hkU : k<u.1.1.length := by
    have hLength := congrArg List.length hPattern
    omega
  have hValue : ((actualRuns q L n).getD k (0,0)).2=v := by
    have hFit := hAt.2 ⟨k,hk⟩
    rw [hTag] at hFit
    change ((actualRuns q L n).getD k (0,0)).2=v at hFit
    exact hFit
  have hFit := hU.2 ⟨k,hkU⟩
  cases hTagU : u.2 ⟨k,hkU⟩ with
  | none =>
      rw [hTagU] at hFit
      change max J (v+1)≤((actualRuns q L n).getD k (0,0)).2 at hFit
      have hAbove : v+1≤max J (v+1) := Nat.le_max_right J (v+1)
      omega
  | some a =>
      rw [hTagU] at hFit
      change ((actualRuns q L n).getD k (0,0)).2=a at hFit
      have ha : a=v := hFit.symm.trans hValue
      exact ⟨hkU,hTagU.trans (congrArg some ha)⟩

/-- A deterministic positive-return orbit remains in the same finite-cap
family and is exactly an increasing-time subsequence of the supplied
physical profile orbit. Every return-map step has positive original time,
including its unused off-orbit fallback. -/
theorem cofinal_cap_return_orbit
    (d : Candidate) (k v : Nat)
    (hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧
      FiniteRunCap (iterate profileSuccessor j d) k v) :
    ∃ a : Nat, ∃ G : Candidate → Candidate, ∃ times : Nat → Nat,
      times 0=a ∧
      (∀ c : Candidate, ∃ s : Nat, 0<s ∧
        G c=iterate profileSuccessor s c) ∧
      (∀ r s : Nat, r<s → times r<times s) ∧
      (∀ s : Nat,
        iterate G s (iterate profileSuccessor a d)=
          iterate profileSuccessor (times s) d) ∧
      ∀ s : Nat,
        FiniteRunCap (iterate G s (iterate profileSuccessor a d)) k v := by
  obtain ⟨a,ha,hCap0⟩ := hReturns 0
  let c0 : Candidate := iterate profileSuccessor a d
  let G : Candidate → Candidate := positiveCapReturn k v
  let times : Nat → Nat := fun s => a+positiveCapClock k v c0 s
  have hLift : ∀ s : Nat,
      iterate G s c0=iterate profileSuccessor (times s) d := by
    intro s
    calc
      iterate G s c0 =
          iterate profileSuccessor (positiveCapClock k v c0 s) c0 :=
        positive_cap_clock_lift k v c0 s
      _ = iterate profileSuccessor (times s) d :=
        (iterate_add profileSuccessor a (positiveCapClock k v c0 s) d).symm
  have hCaps : ∀ s : Nat, FiniteRunCap (iterate G s c0) k v := by
    intro s
    cases s with
    | zero => exact hCap0
    | succ s =>
        change FiniteRunCap (positiveCapReturn k v (iterate G s c0)) k v
        apply positive_cap_return_has_cap k v (iterate G s c0)
        obtain ⟨j,hj,hCap⟩ := hReturns (times s+1)
        refine ⟨j-times s,by omega,?_⟩
        rw [hLift s]
        have hAdd : times s+(j-times s)=j := by omega
        have hAt : iterate profileSuccessor (j-times s)
            (iterate profileSuccessor (times s) d)=
            iterate profileSuccessor j d :=
          (iterate_add profileSuccessor (times s) (j-times s) d).symm.trans
            (congrArg (fun e : Nat => iterate profileSuccessor e d) hAdd)
        rw [hAt]
        exact hCap
  refine ⟨a,G,times,rfl,?_,?_,hLift,hCaps⟩
  · intro c
    exact ⟨positiveCapReturnTime k v c,
      positive_cap_return_time_pos k v c,rfl⟩
  · intro r s hrs
    have hStrict := positive_cap_clock_strict k v c0 r s hrs
    dsimp only [times]
    omega

/-- Cofinal returns to the SAME finite-cap family suffice for a positive
full physical-profile repeat under actual stable rank and maximality within
that cap family. No eventual cap residence or current-row cap recurrence
is inferred from ContactWindow. -/
theorem actual_cofinal_cap_orbit_repeats
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (d : Candidate) (k v : Nat)
    (hActual : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j d))
    (hStable : ∀ j : Nat,
      rank (iterate profileSuccessor j d)=rank d)
    (hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧
      FiniteRunCap (iterate profileSuccessor j d) k v)
    (hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →
      FiniteRunCap u k v → rank u≤rank d) :
    ∃ a p : Nat, 0<p ∧
      ∀ j : Nat, iterate profileSuccessor (a+p+j) d =
        iterate profileSuccessor (a+j) d := by
  obtain ⟨a,G,times,hZero,hPositive,hStrict,hLift,hCaps⟩ :=
    cofinal_cap_return_orbit d k v hReturns
  let c0 : Candidate := iterate profileSuccessor a d
  have hActualG : ∀ s : Nat,
      ActualProfile q L threshold (iterate G s c0) := by
    intro s
    change ActualProfile q L threshold (iterate G s (iterate profileSuccessor a d))
    rw [hLift s]
    exact hActual (times s)
  have hStableG : ∀ s : Nat, rank (iterate G s c0)=rank c0 := by
    intro s
    change rank (iterate G s (iterate profileSuccessor a d))=
      rank (iterate profileSuccessor a d)
    rw [hLift s,hStable (times s),hStable a]
  have hRepeat : ∃ b p : Nat, 0<p ∧
      ∀ j : Nat, iterate G (b+p+j) c0=iterate G (b+j) c0 := by
    rcases actual_stable_orbit_cluster_alternative
        q L B threshold ha hLow G c0 hActualG hStableG with hRepeat | hHigher
    · exact hRepeat
    · obtain ⟨u,hu,hRank,hCluster⟩ := hHigher
      have hCapU := cluster_finite_run_cap q L threshold
        (fun j => iterate G j c0) u k v 0
        (fun j _ => hCaps j) hCluster
      have hBound : rank u≤rank c0 := by
        change rank u≤rank (iterate profileSuccessor a d)
        rw [hStable a]
        exact hMaximal u hu hCapU
      exact False.elim ((Nat.not_lt_of_ge hBound) hRank)
  obtain ⟨b,p,hp,hPeriodic⟩ := hRepeat
  let A : Nat := times b
  let B' : Nat := times (b+p)
  have hAB : A<B' := hStrict b (b+p) (by omega)
  have hGReturn : iterate G (b+p) c0=iterate G b c0 := by
    simpa only [Nat.add_zero] using hPeriodic 0
  have hReturn : iterate profileSuccessor B' d=iterate profileSuccessor A d :=
    (hLift (b+p)).symm.trans (hGReturn.trans (hLift b))
  refine ⟨A,B'-A,by omega,?_⟩
  intro j
  have hSum : A+(B'-A)=B' := by omega
  calc
    iterate profileSuccessor (A+(B'-A)+j) d =
        iterate profileSuccessor (B'+j) d :=
      congrArg (fun s : Nat => iterate profileSuccessor (s+j) d) hSum
    _ = iterate profileSuccessor j (iterate profileSuccessor B' d) :=
      iterate_add profileSuccessor B' j d
    _ = iterate profileSuccessor j (iterate profileSuccessor A d) :=
      congrArg (iterate profileSuccessor j) hReturn
    _ = iterate profileSuccessor (A+j) d :=
      (iterate_add profileSuccessor A j d).symm

#print axioms cofinal_cap_return_orbit
#print axioms actual_cofinal_cap_orbit_repeats

end N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit
