import P196.NeutralNineCap.AlternatingOverflowJointRank

/-! Consequences of the finite joint-coordinate rank certificates for
unbounded paths. This source does not posit a returning physical row. -/
namespace NeutralNineCap.AlternatingOverflowJointPath
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowJointRank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def BoundedPath (s : Nat→Nat×Nat) : Prop :=
  ∀ n, (s n).1≤18 ∧ (s n).2≤18

def CorePath (s : Nat→Nat×Nat) : Prop :=
  ∀ n, core (s n).1=true

def StepPath (s : Nat→Nat×Nat) : Prop :=
  ∀ n, ∃ u v : Fin 2,
    s (n+1)=jointStep (s n).1 (s n).2 u.val v.val

/-- An infinite bounded core path cannot enter a finite descending
dead-rank chain. No eventual-periodicity assumption is required. -/
theorem joint_path_live
    (s : Nat→Nat×Nat) (hb : BoundedPath s)
    (hc : CorePath s) (hs : StepPath s) :
    ∀ n, live (s n)=true := by
  have deadStep (j : Nat) (hd : live (s j)=false) :
      live (s (j+1))=false ∧ deadRank (s (j+1))<deadRank (s j) := by
    obtain ⟨u,v,he⟩ := hs j
    have ha : (s j).1<19 := by have hh := (hb j).1; omega
    have hx : (s j).2<19 := by have hh := (hb j).2; omega
    have hcert := finite_dead_rank ⟨(s j).1,ha⟩ ⟨(s j).2,hx⟩ u v
    dsimp only at hcert
    rw [←he] at hcert
    exact hcert (hc j) (hc (j+1)) (hb (j+1)).2 hd
  intro n
  cases hstart : live (s n) with
  | true => rfl
  | false =>
    have descend (k : Nat) :
        live (s (n+k))=false ∧
          deadRank (s (n+k))+k≤deadRank (s n) := by
      induction k with
      | zero =>
        simpa only [Nat.add_zero] using
          And.intro hstart (Nat.le_refl (deadRank (s n)))
      | succ k ih =>
        have hd := deadStep (n+k) ih.1
        have ht : n+(k+1)=n+k+1 := by omega
        rw [ht]
        exact ⟨hd.1,by omega⟩
    have hh := (descend (deadRank (s n)+1)).2
    omega

/-- After seven transitions every infinite bounded core path is on
the unique four-cycle, with exact successors and period four. -/
theorem joint_path_eventual_four_cycle
    (s : Nat→Nat×Nat) (hb : BoundedPath s)
    (hc : CorePath s) (hs : StepPath s) :
    ∀ n, 7≤n →
      cycle (s n)=true ∧ s (n+1)=cycleNext (s n) ∧ s (n+4)=s n := by
  have hl := joint_path_live s hb hc hs
  have ranks (n : Nat) :
      distance (s n)≤6 ∧ (distance (s n)=0 ↔ cycle (s n)=true) := by
    have ha : (s n).1<19 := by have hh := (hb n).1; omega
    have hx : (s n).2<19 := by have hh := (hb n).2; omega
    exact finite_live_rank ⟨(s n).1,ha⟩ ⟨(s n).2,hx⟩ (hl n)
  have stepFacts (n : Nat) :
      (cycle (s n)=true →
        s (n+1)=cycleNext (s n) ∧ cycle (s (n+1))=true) ∧
      (cycle (s n)=false → distance (s (n+1))<distance (s n)) := by
    obtain ⟨u,v,he⟩ := hs n
    have ha : (s n).1<19 := by have hh := (hb n).1; omega
    have hx : (s n).2<19 := by have hh := (hb n).2; omega
    have hcert := finite_live_step ⟨(s n).1,ha⟩ ⟨(s n).2,hx⟩ u v
    dsimp only at hcert
    rw [←he] at hcert
    exact hcert (hc n) (hc (n+1)) (hb (n+1)).2 (hl n) (hl (n+1))
  have rankBound (n : Nat) :
      cycle (s n)=true ∨ distance (s n)+n≤distance (s 0) := by
    induction n with
    | zero => exact Or.inr (by omega)
    | succ n ih =>
      cases hz : cycle (s n) with
      | true => exact Or.inl ((stepFacts n).1 hz).2
      | false =>
        rcases ih with hbad|hbound
        · simp only [hz,Bool.false_eq_true] at hbad
        · have hd := (stepFacts n).2 hz
          exact Or.inr (by omega)
  have c7 : cycle (s 7)=true := by
    rcases rankBound 7 with h|h
    · exact h
    · have hr := (ranks 0).1
      omega
  have cAll (n : Nat) : 7≤n→cycle (s n)=true := by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      by_cases hprev : 7≤n
      · exact ((stepFacts n).1 (ih hprev)).2
      · have he : n+1=7 := by omega
        simpa only [he] using c7
  intro n hn
  have cn := cAll n hn
  have e0 := ((stepFacts n).1 cn).1
  have e1 := ((stepFacts (n+1)).1 (cAll (n+1) (by omega))).1
  have e2 := ((stepFacts (n+2)).1 (cAll (n+2) (by omega))).1
  have e3 := ((stepFacts (n+3)).1 (cAll (n+3) (by omega))).1
  have ha : (s n).1<19 := by have hh := (hb n).1; omega
  have hx : (s n).2<19 := by have hh := (hb n).2; omega
  have hfour := finite_cycle_four ⟨(s n).1,ha⟩ ⟨(s n).2,hx⟩ cn
  have hperiod : s (n+4)=s n := by
    calc
      s (n+4)=cycleNext (s (n+3)) := e3
      _=cycleNext (cycleNext (cycleNext (cycleNext (s n)))) := by rw [e2,e1,e0]
      _=s n := hfour
  exact ⟨cn,e0,hperiod⟩

#print axioms joint_path_live
#print axioms joint_path_eventual_four_cycle
end NeutralNineCap.AlternatingOverflowJointPath
