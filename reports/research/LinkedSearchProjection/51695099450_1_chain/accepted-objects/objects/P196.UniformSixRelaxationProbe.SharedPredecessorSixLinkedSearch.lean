import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinked
import Init.Data.List.Nat.Range

/-!
A pruned finite search for the exact two-layer Linked predicate.
Source only: this file has not been compiled or used for a finite query.
The search checks each full final witness. Its completeness proof uses the
defining equalities to recover the pruned choices from ANY valid witness.
It never evaluates the twenty-one-variable Supported decision instance.
-/
namespace UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure Ports where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat

structure Witness where
  v0 : Nat
  k0 : Nat
  v1 : Nat
  k1 : Nat
  v2 : Nat
  k2 : Nat
  v3 : Nat
  k3 : Nat
  v4 : Nat
  k4 : Nat
  v5 : Nat
  n0 : Nat
  j0 : Nat
  n1 : Nat
  j1 : Nat
  n2 : Nat
  j2 : Nat
  n3 : Nat
  j3 : Nat
  n4 : Nat
  j4 : Nat

abbrev SupportedFor (p : Ports) : Prop :=
  SharedPredecessorSixLinked.Supported
    p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4

def Bounds (w : Witness) : Prop :=
  SharedPredecessorSixLinked.WitnessBounds
    w.v0 w.k0 w.v1 w.k1 w.v2 w.k2 w.v3 w.k3 w.v4 w.k4 w.v5
    w.n0 w.j0 w.n1 w.j1 w.n2 w.j2 w.n3 w.j3 w.n4 w.j4

def Body (p : Ports) (w : Witness) : Prop :=
  SharedPredecessorSixLinked.WitnessBody
    p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4
    w.v0 w.k0 w.v1 w.k1 w.v2 w.k2 w.v3 w.k3 w.v4 w.k4 w.v5
    w.n0 w.j0 w.n1 w.j1 w.n2 w.j2 w.n3 w.j3 w.n4 w.j4

def Valid (p : Ports) (w : Witness) : Prop := Bounds w ∧ Body p w

instance validDecidable (p : Ports) (w : Witness) : Decidable (Valid p w) := by
  unfold Valid Bounds Body SharedPredecessorSixLinked.WitnessBounds
    SharedPredecessorSixWithGap.WitnessBounds
  infer_instance

/-- Packaging only: no finite existential decider is evaluated. -/
theorem supported_iff_valid (p : Ports) :
    SupportedFor p ↔ ∃ w : Witness, Valid p w := by
  constructor
  · intro hs
    rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,v5,hv5,
      n0,hn0,j0,hj0,n1,hn1,j1,hj1,n2,hn2,j2,hj2,
      n3,hn3,j3,hj3,n4,hn4,j4,hj4,hbody⟩
    refine ⟨⟨v0,k0,v1,k1,v2,k2,v3,k3,v4,k4,v5,
      n0,j0,n1,j1,n2,j2,n3,j3,n4,j4⟩, ?_, ?_⟩
    · exact ⟨⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩,
        hv5,⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩⟩
    · exact hbody
  · intro hs
    rcases hs with ⟨w,hbound,hbody⟩
    rcases hbound with ⟨houter,hv5,hinner⟩
    rcases houter with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
    rcases hinner with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩
    exact ⟨w.v0,hv0,w.k0,hk0,w.v1,hv1,w.k1,hk1,w.v2,hv2,w.k2,hk2,
      w.v3,hv3,w.k3,hk3,w.v4,hv4,w.k4,hk4,w.v5,hv5,
      w.n0,hn0,w.j0,hj0,w.n1,hn1,w.j1,hj1,w.n2,hn2,w.j2,hj2,
      w.n3,hn3,w.j3,hj3,w.n4,hn4,w.j4,hj4,hbody⟩

abbrev Pair := Nat × Nat

/-- All 38 coefficient/inlet pairs, with no selected old witness. -/
def allPairs : List Pair :=
  (List.range 19).flatMap fun v =>
    (List.range 2).map fun k => (v,k)

theorem mem_allPairs (q : Pair) :
    q ∈ allPairs ↔ q.1<19 ∧ q.2<2 := by
  rcases q with ⟨v,k⟩
  simp [allPairs, List.mem_flatMap, List.mem_map, List.mem_range]

def interval (before q : Pair) : Prop :=
  (before.1+before.2)%10≤q.1 ∧ q.1≤(before.1+before.2)%10+9

private instance (before q : Pair) : Decidable (interval before q) := by
  unfold interval
  infer_instance

def evenPairs (a next low high : Nat) : List Pair :=
  allPairs.filter fun q =>
    decide (low=(q.1+q.2)/10 ∧
      next=(a+low)%10+(q.1+high)%10)

def oddPairs (low high next : Nat) (before : Pair) : List Pair :=
  allPairs.filter fun q =>
    decide (low=(q.1+q.2)/10 ∧
      next=(q.1+q.2)%10+(q.1+high)%10 ∧ interval before q)

def lowPairs (low : Nat) (before : Pair) : List Pair :=
  allPairs.filter fun q =>
    decide (low=(q.1+q.2)/10 ∧ interval before q)

theorem mem_evenPairs (a next low high : Nat) (q : Pair) :
    q ∈ evenPairs a next low high ↔
      q.1<19 ∧ q.2<2 ∧ low=(q.1+q.2)/10 ∧
      next=(a+low)%10+(q.1+high)%10 := by
  simp [evenPairs, mem_allPairs, and_assoc]

theorem mem_oddPairs (low high next : Nat) (before q : Pair) :
    q ∈ oddPairs low high next before ↔
      q.1<19 ∧ q.2<2 ∧ low=(q.1+q.2)/10 ∧
      next=(q.1+q.2)%10+(q.1+high)%10 ∧
      (before.1+before.2)%10≤q.1 ∧
      q.1≤(before.1+before.2)%10+9 := by
  simp [oddPairs, mem_allPairs, interval, and_assoc]

theorem mem_lowPairs (low : Nat) (before q : Pair) :
    q ∈ lowPairs low before ↔
      q.1<19 ∧ q.2<2 ∧ low=(q.1+q.2)/10 ∧
      (before.1+before.2)%10≤q.1 ∧
      q.1≤(before.1+before.2)%10+9 := by
  simp [lowPairs, mem_allPairs, interval, and_assoc]

def outerCheck (p : Ports) (p0 p1 p2 p3 p4 : Pair) : Bool :=
  decide (SharedPredecessorSixWithGap.WitnessBody
    p.a0 p.a1 p.a2 p.a3 p.a4 p.a5
    p.l0 p.l1 p.l2 p.l3 p.l4 p.h0 p.h1 p.h2 p.h3 p.h4
    p0.1 p0.2 p1.1 p1.2 p2.1 p2.2 p3.1 p3.2 p4.1 p4.2) &&
  decide (EvenLargeGapTurn.EvenGapGuard p0.1 p1.1 p2.1 p3.1 p1.2)

/-- n4 and v5 are uniquely fixed by the two final defining equations. -/
def complete (p : Ports) (p0 p1 p2 p3 p4 q0 q1 q2 q3 : Pair)
    (j4 : Nat) : Witness :=
  let n4 := (q3.1+q3.2)%10+(q3.1+(p3.1+p.h3)/10)%10
  let v5 := (p4.1+p4.2)%10+(n4+(p4.1+p.h4)/10)%10
  ⟨p0.1,p0.2,p1.1,p1.2,p2.1,p2.2,p3.1,p3.2,p4.1,p4.2,v5,
    q0.1,q0.2,q1.1,q1.2,q2.1,q2.2,q3.1,q3.2,n4,j4⟩

/-- Complete pruned Boolean search. No hidden period or extra equation. -/
def search (p : Ports) : Bool :=
  (evenPairs p.a0 p.a1 p.l0 p.h0).any fun p0 =>
  (evenPairs p.a2 p.a3 p.l2 p.h2).any fun p2 =>
  (oddPairs p.l1 p.h1 p2.1 p0).any fun p1 =>
  (evenPairs p.a4 p.a5 p.l4 p.h4).any fun p4 =>
  (oddPairs p.l3 p.h3 p4.1 p2).any fun p3 =>
  outerCheck p p0 p1 p2 p3 p4 &&
    ((evenPairs p0.1 p1.1 p0.2 ((p0.1+p.h0)/10)).any fun q0 =>
    (evenPairs p2.1 p3.1 p2.2 ((p2.1+p.h2)/10)).any fun q2 =>
    (oddPairs p1.2 ((p1.1+p.h1)/10) q2.1 q0).any fun q1 =>
    (lowPairs p3.2 q2).any fun q3 =>
    (List.range 2).any fun j4 =>
      decide (Valid p (complete p p0 p1 p2 p3 p4 q0 q1 q2 q3 j4)))

/-- Every successful result is a full witness; every full witness survives
all candidate filters and is reconstructed by complete. -/
theorem search_eq_true_iff_supported (p : Ports) :
    search p=true ↔ SupportedFor p := by
  constructor
  · intro hs
    simp only [search, List.any_eq_true, Bool.and_eq_true] at hs
    rcases hs with ⟨p0,_hp0,p2,_hp2,p1,_hp1,p4,_hp4,p3,_hp3,_houter,
      q0,_hq0,q2,_hq2,q1,_hq1,q3,_hq3,j4,_hj4,hfinal⟩
    exact (supported_iff_valid p).2
      ⟨complete p p0 p1 p2 p3 p4 q0 q1 q2 q3 j4,
        of_decide_eq_true hfinal⟩
  · intro hs
    obtain ⟨w,hw⟩ := (supported_iff_valid p).1 hs
    have hbound := hw.1
    have hbody := hw.2
    rcases hbound with ⟨houterBounds,_hv5,hinnerBounds⟩
    rcases houterBounds with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
    rcases hinnerBounds with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,_hn4,hj4⟩
    rcases hbody with ⟨houterBody,houterGap,hinnerBody,_hinnerGap⟩
    have houter :
        outerCheck p (w.v0,w.k0) (w.v1,w.k1) (w.v2,w.k2)
          (w.v3,w.k3) (w.v4,w.k4)=true := by
      simp only [outerCheck, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨houterBody,houterGap⟩
    rcases houterBody with ⟨hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      h01lo,h01hi,hodd1,h23lo,h23hi,hodd3,_hrise,_hfall⟩
    rcases hinnerBody with ⟨hin0,hin1,hin2,hin3,_hin4,hine0,hine2,hine4,
      hin01lo,hin01hi,hinodd1,hin23lo,hin23hi,hinodd3,_hinrise,_hinfall⟩
    have hp0 : (w.v0,w.k0) ∈ evenPairs p.a0 p.a1 p.l0 p.h0 :=
      (mem_evenPairs _ _ _ _ _).2 ⟨hv0,hk0,hl0,he0⟩
    have hp2 : (w.v2,w.k2) ∈ evenPairs p.a2 p.a3 p.l2 p.h2 :=
      (mem_evenPairs _ _ _ _ _).2 ⟨hv2,hk2,hl2,he2⟩
    have hp1 : (w.v1,w.k1) ∈ oddPairs p.l1 p.h1 w.v2 (w.v0,w.k0) :=
      (mem_oddPairs _ _ _ _ _).2 ⟨hv1,hk1,hl1,hodd1,h01lo,h01hi⟩
    have hp4 : (w.v4,w.k4) ∈ evenPairs p.a4 p.a5 p.l4 p.h4 :=
      (mem_evenPairs _ _ _ _ _).2 ⟨hv4,hk4,hl4,he4⟩
    have hp3 : (w.v3,w.k3) ∈ oddPairs p.l3 p.h3 w.v4 (w.v2,w.k2) :=
      (mem_oddPairs _ _ _ _ _).2 ⟨hv3,hk3,hl3,hodd3,h23lo,h23hi⟩
    have hq0 : (w.n0,w.j0) ∈
        evenPairs w.v0 w.v1 w.k0 ((w.v0+p.h0)/10) :=
      (mem_evenPairs _ _ _ _ _).2 ⟨hn0,hj0,hin0,hine0⟩
    have hq2 : (w.n2,w.j2) ∈
        evenPairs w.v2 w.v3 w.k2 ((w.v2+p.h2)/10) :=
      (mem_evenPairs _ _ _ _ _).2 ⟨hn2,hj2,hin2,hine2⟩
    have hq1 : (w.n1,w.j1) ∈
        oddPairs w.k1 ((w.v1+p.h1)/10) w.n2 (w.n0,w.j0) :=
      (mem_oddPairs _ _ _ _ _).2 ⟨hn1,hj1,hin1,hinodd1,hin01lo,hin01hi⟩
    have hq3 : (w.n3,w.j3) ∈ lowPairs w.k3 (w.n2,w.j2) :=
      (mem_lowPairs _ _ _).2 ⟨hn3,hj3,hin3,hin23lo,hin23hi⟩
    have hj4mem : w.j4 ∈ List.range 2 := List.mem_range.2 hj4
    have hcomplete :
        complete p (w.v0,w.k0) (w.v1,w.k1) (w.v2,w.k2) (w.v3,w.k3)
          (w.v4,w.k4) (w.n0,w.j0) (w.n1,w.j1) (w.n2,w.j2)
          (w.n3,w.j3) w.j4 = w := by
      cases w
      dsimp [complete] at hinodd3 hine4 ⊢
      rw [←hinodd3, ←hine4]
    simp only [search, List.any_eq_true, Bool.and_eq_true]
    refine ⟨(w.v0,w.k0),hp0,(w.v2,w.k2),hp2,(w.v1,w.k1),hp1,
      (w.v4,w.k4),hp4,(w.v3,w.k3),hp3,houter,
      (w.n0,w.j0),hq0,(w.n2,w.j2),hq2,(w.n1,w.j1),hq1,
      (w.n3,w.j3),hq3,w.j4,hj4mem,?_⟩
    simpa only [hcomplete, decide_eq_true_eq] using hw

/-- Intended kernel-certificate interface for later concrete rejections.
This theorem alone performs no concrete search. -/
theorem search_eq_false_iff_not_supported (p : Ports) :
    search p=false ↔ ¬ SupportedFor p := by
  constructor
  · intro hf hs
    have ht := (search_eq_true_iff_supported p).2 hs
    rw [hf] at ht
    contradiction
  · intro hn
    cases hs : search p with
    | false => rfl
    | true => exact False.elim (hn ((search_eq_true_iff_supported p).1 hs))

end UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

#print axioms UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch.supported_iff_valid
#print axioms UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch.search_eq_true_iff_supported
#print axioms UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch.search_eq_false_iff_not_supported
