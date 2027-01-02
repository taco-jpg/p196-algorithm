import P196.SaturatedProfile.WholeWordBridge

/-! SOURCE_ONLY_UNCOMPILED. Lower-width equality, using the existing
DecimalWidthGrowth.lowerPotential. A new rank on its tight outer edges
removes the transient branches; it is not another lower-width bound.
Exact original three-column projection connects the result to actual
whole-word dynamics. No cap cycle or original196 ancestry is asserted. -/
namespace P196.OriginalMotifLowerTightCalendar
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord
open DecimalWidthGrowth (lowerPotential)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def outerGrow (a r : Nat) : Nat := (a+r)/10
def outerNext (a r : Nat) : Nat :=
  if outerGrow a r=0 then a%10+(a+r)%10 else a%10+1

def tightRank : Nat → Nat
  | 3 | 11 => 0
  | 4 | 12 | 13 | 14 | 15 => 2
  | 8 | 9 => 3
  | 16 | 17 | 18 => 4
  | _ => 1

def tightPhase : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 5 => 2
  | 10 => 3
  | _ => 4

/-- The 36 original outer arithmetic cases, with the existing lower
potential. Among tight edges every equal-rank edge is on the same
1,2,5,10 circuit. No new global growth estimate is needed. -/
private theorem tightTable :
    ∀ a ∈ List.range 19, ∀ r ∈ [0,1], 0<a →
      lowerPotential (outerNext a r)+1 ≤ lowerPotential a+4*outerGrow a r ∧
      (lowerPotential (outerNext a r)+1=lowerPotential a+4*outerGrow a r →
        tightRank a≤tightRank (outerNext a r) ∧
        (tightRank a=tightRank (outerNext a r) →
          tightPhase a<4 ∧
          tightPhase (outerNext a r)=(tightPhase a+1)%4 ∧
          outerGrow a r=(if tightPhase a=3 then 1 else 0))) := by
  decide

private theorem localTable (a r : Nat) (ha : 0<a ∧ a≤18) (hr : r≤1) :
      lowerPotential (outerNext a r)+1 ≤ lowerPotential a+4*outerGrow a r ∧
      (lowerPotential (outerNext a r)+1=lowerPotential a+4*outerGrow a r →
        tightRank a≤tightRank (outerNext a r) ∧
        (tightRank a=tightRank (outerNext a r) →
          tightPhase a<4 ∧
          tightPhase (outerNext a r)=(tightPhase a+1)%4 ∧
          outerGrow a r=(if tightPhase a=3 then 1 else 0))) := by
  exact tightTable a (by simp; omega) r (by simp; omega) ha.1

private theorem prefixBudget (a r : Nat → Nat) (p : Nat)
    (ha : ∀ i, i<p → 0<a i ∧ a i≤18)
    (hr : ∀ i, i<p → r i≤1)
    (hn : ∀ i, i<p → outerNext (a i) (r i)=a (i+1)) :
    lowerPotential (a p)+p≤lowerPotential (a 0)+
      4*total (fun i => outerGrow (a i) (r i)) p := by
  induction p with
  | zero => simp [total]
  | succ p ih =>
    have hpre := ih (fun i hi => ha i (by omega))
      (fun i hi => hr i (by omega)) (fun i hi => hn i (by omega))
    have hstep := (localTable (a p) (r p) (ha p (by omega)) (hr p (by omega))).1
    rw [hn p (by omega)] at hstep
    simp only [total]
    omega

private theorem tightEach (a r : Nat → Nat) (p : Nat)
    (ha : ∀ i, i<p → 0<a i ∧ a i≤18)
    (hr : ∀ i, i<p → r i≤1)
    (hn : ∀ i, i<p → outerNext (a i) (r i)=a (i+1))
    (he : lowerPotential (a p)+p=lowerPotential (a 0)+
      4*total (fun i => outerGrow (a i) (r i)) p) :
    ∀ i, i<p → lowerPotential (a (i+1))+1=
      lowerPotential (a i)+4*outerGrow (a i) (r i) := by
  induction p with
  | zero => intro i hi; omega
  | succ p ih =>
    have hpre := prefixBudget a r p (fun i hi => ha i (by omega))
      (fun i hi => hr i (by omega)) (fun i hi => hn i (by omega))
    have hstep := (localTable (a p) (r p) (ha p (by omega)) (hr p (by omega))).1
    rw [hn p (by omega)] at hstep
    simp only [total] at he
    have hpeq : lowerPotential (a p)+p=lowerPotential (a 0)+
      4*total (fun i => outerGrow (a i) (r i)) p := by omega
    have hlast : lowerPotential (a (p+1))+1=
      lowerPotential (a p)+4*outerGrow (a p) (r p) := by omega
    intro i hi
    by_cases h : i<p
    · exact ih (fun j hj => ha j (by omega)) (fun j hj => hr j (by omega))
        (fun j hj => hn j (by omega)) hpeq i h
    · have h' : i=p := by omega
      subst i
      exact hlast

/-- Every positive lower-saturated closed original outer itinerary is
a rotation of FFFG repeated. This conclusion is about the full
supplied temporal path, not just a selected short subcycle. -/
theorem lower_tight_closed_outer_calendar (a r : Nat → Nat) (p : Nat)
    (hp : 0<p) (ha : ∀ i, i<p → 0<a i ∧ a i≤18)
    (hr : ∀ i, i<p → r i≤1)
    (hn : ∀ i, i<p → outerNext (a i) (r i)=a (i+1))
    (hc : a p=a 0)
    (ht : p=4*total (fun i => outerGrow (a i) (r i)) p) :
    ∃ o, o<4 ∧ p%4=0 ∧
      ∀ i, i<p → tightPhase (a i)=(o+i)%4 ∧
        outerGrow (a i) (r i)=(if (o+i)%4=3 then 1 else 0) := by
  have hbudget : lowerPotential (a p)+p=lowerPotential (a 0)+
      4*total (fun i => outerGrow (a i) (r i)) p := by rw [hc,←ht]
  have htight := tightEach a r p ha hr hn hbudget
  have hshape : ∀ i, i<p →
      tightRank (a i)≤tightRank (a (i+1)) ∧
      (tightRank (a i)=tightRank (a (i+1)) →
        tightPhase (a i)<4 ∧
        tightPhase (a (i+1))=(tightPhase (a i)+1)%4 ∧
        outerGrow (a i) (r i)=(if tightPhase (a i)=3 then 1 else 0)) := by
    intro i hi
    have ht := (localTable (a i) (r i) (ha i hi) (hr i hi)).2
    rw [hn i hi] at ht
    exact ht (htight i hi)
  have hmon : ∀ k, k≤p → ∀ j, j≤k →
      tightRank (a j)≤tightRank (a k) := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      have he : j=0 := by omega
      rw [he] <;> exact Nat.le_refl _
    | succ k ih =>
      intro hk j hj
      by_cases he : j=k+1
      · rw [he] <;> exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) j (by omega)) (hshape k (by omega)).1
  have hrank : ∀ i, i≤p → tightRank (a i)=tightRank (a 0) := by
    intro i hi
    have h1 := hmon i hi 0 (by omega)
    have h2 := hmon p (by omega) i hi
    rw [hc] at h2
    omega
  have hphase : ∀ i, i<p → tightPhase (a i)<4 ∧
      tightPhase (a (i+1))=(tightPhase (a i)+1)%4 ∧
      outerGrow (a i) (r i)=(if tightPhase (a i)=3 then 1 else 0) := by
    intro i hi
    apply (hshape i hi).2
    rw [hrank i (by omega),hrank (i+1) (by omega)]
  let o := tightPhase (a 0)
  have ho : o<4 := (hphase 0 hp).1
  have hclock : ∀ i, i≤p → tightPhase (a i)=(o+i)%4 := by
    intro i
    induction i with
    | zero => intro _; simpa [o,Nat.mod_eq_of_lt ho]
    | succ i ih =>
      intro hi
      rw [(hphase i (by omega)).2.1,ih (by omega)]
      omega
  have hclose := hclock p (by omega)
  rw [hc] at hclose
  change o=(o+p)%4 at hclose
  refine ⟨o,ho,by omega,?_⟩
  intro i hi
  have hh := hclock i (by omega)
  exact ⟨hh,by simpa only [hh] using (hphase i hi).2.2⟩

/-- Exact outer projection of the already-qualified three-column edge. -/
private theorem outerProjection (s : Prefix) (e : Nat) :
    let r := (s.b+(s.c+e)/10)/10
    (advance s e).1.a=outerNext s.a r ∧
    (advance s e).2=outerGrow s.a r := by
  dsimp only
  unfold advance outerNext outerGrow
  dsimp only
  split <;> simp_all

/-- Whole-word consumer; all input states and carry bits are the
original iterPairs values. -/
theorem lower_tight_actual_calendar (q : Nat → Nat) (L p : Nat)
    (hp : 0<p) (ha : Admissible L q) (hL : 3≤L)
    (hc : prefix3 (iterPairs q L p).2=prefix3 q)
    (ht : 4*(iterPairs q L p).1=4*L+p) :
    ∃ o, o<4 ∧ p%4=0 ∧ ∀ i, i<p →
      tightPhase ((iterPairs q L i).2 0)=(o+i)%4 ∧
      overflowAt q L i=(if (o+i)%4=3 then 1 else 0) := by
  let s := fun i => prefix3 (iterPairs q L i).2
  let e := fun i => carry (iterPairs q L i).2 ((iterPairs q L i).1-3)
  let a := fun i => (s i).a
  let r := fun i => ((s i).b+((s i).c+e i)/10)/10
  have hv : ∀ i, Valid (s i) := by
    intro i
    have had := CarryHistory.iterPairs_admissible q L i ha
    have hw := iterPairs_width_ge q L i
    exact ⟨had.2.1,had.2.2.1 0 (by omega),had.2.2.1 1 (by omega),
      had.2.2.1 2 (by omega)⟩
  have he : ∀ i, e i≤1 := by
    intro i
    have had := CarryHistory.iterPairs_admissible q L i ha
    exact carry_bounded (iterPairs q L i).2 (iterPairs q L i).1
      had.2.2.1 ((iterPairs q L i).1-3) (by omega)
  have hr : ∀ i, r i≤1 := by
    intro i
    have h1 := (hv i).2.2.1
    have h2 := (hv i).2.2.2
    have h3 := he i
    dsimp only [r]
    omega
  have hnext : ∀ i, outerNext (a i) (r i)=a (i+1) := by
    intro i
    have h := congrArg (fun z : Prefix × Nat => z.1.a)
      (iterPairs_prefix_evolution q L i ha hL)
    change (advance (s i) (e i)).1.a=a (i+1) at h
    exact (outerProjection (s i) (e i)).1.symm.trans h
  have hg : (fun i => outerGrow (a i) (r i))=overflowAt q L := by
    funext i
    have h := congrArg Prod.snd (iterPairs_prefix_evolution q L i ha hL)
    change (advance (s i) (e i)).2=overflowAt q L i at h
    exact (outerProjection (s i) (e i)).2.symm.trans h
  have hclose : a p=a 0 := by
    have h := congrArg Prefix.a hc
    simpa only [a,s,prefix3,iterPairs] using h
  have hid := actual_width_overflow_identity q L p ha
  have hs : p=4*total (fun i => outerGrow (a i) (r i)) p := by
    rw [hg]
    omega
  obtain ⟨o,ho,hp4,hcal⟩ := lower_tight_closed_outer_calendar a r p hp
    (fun i _ => ⟨(hv i).1,(hv i).2.1⟩) (fun i _ => hr i)
    (fun i _ => hnext i) hclose hs
  refine ⟨o,ho,hp4,?_⟩
  intro i hi
  have h := hcal i hi
  rw [congrFun hg i] at h
  exact h

#print axioms lower_tight_closed_outer_calendar
#print axioms lower_tight_actual_calendar
end P196.OriginalMotifLowerTightCalendar
