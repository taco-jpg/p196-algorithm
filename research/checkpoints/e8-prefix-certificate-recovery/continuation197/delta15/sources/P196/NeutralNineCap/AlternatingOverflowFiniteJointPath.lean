import P196.NeutralNineCap.AlternatingOverflowJointPath

/-! Finite-horizon consequences of the accepted joint-coordinate
certificates. This proof uses only the supplied finite path and does not
assume an infinite extension or re-evaluate any original graph table. -/
namespace NeutralNineCap.AlternatingOverflowFiniteJointPath
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowJointRank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem deadRank_le_six (s : Nat×Nat) : deadRank s≤6 := by
  unfold deadRank
  split
  · omega
  · split <;> omega

/-- Seven further valid edges suffice to exclude a dead joint state.
All hypotheses are restricted to the one finite path through index N. -/
theorem seven_future_edges_force_live
    (s : Nat→Nat×Nat) (N : Nat)
    (hb : ∀ i,i≤N→(s i).1≤18 ∧ (s i).2≤18)
    (hc : ∀ i,i≤N→core (s i).1=true)
    (hs : ∀ i,i<N→∃ u v : Fin 2,
      s (i+1)=jointStep (s i).1 (s i).2 u.val v.val)
    (i : Nat) (hi : i+7≤N) : live (s i)=true := by
  have deadStep (j : Nat) (hj : j<N) (hd : live (s j)=false) :
      live (s (j+1))=false ∧ deadRank (s (j+1))<deadRank (s j) := by
    obtain ⟨u,v,he⟩:=hs j hj
    have ha : (s j).1<19 := by have h:=(hb j (by omega)).1;omega
    have hx : (s j).2<19 := by have h:=(hb j (by omega)).2;omega
    have hcert:=finite_dead_rank ⟨(s j).1,ha⟩ ⟨(s j).2,hx⟩ u v
    dsimp only at hcert
    rw [←he] at hcert
    exact hcert (hc j (by omega)) (hc (j+1) (by omega))
      (hb (j+1) (by omega)).2 hd
  cases hstart : live (s i) with
  | true => rfl
  | false =>
    have descend (k : Nat) : k≤7 →
        live (s (i+k))=false ∧
          deadRank (s (i+k))+k≤deadRank (s i) := by
      induction k with
      | zero =>
        intro _
        simpa only [Nat.add_zero] using
          And.intro hstart (Nat.le_refl (deadRank (s i)))
      | succ k ih =>
        intro hk
        have hprev:=ih (by omega)
        have hd:=deadStep (i+k) (by omega) hprev.1
        have ht : i+(k+1)=i+k+1 := by omega
        rw [ht]
        exact ⟨hd.1,by omega⟩
    have hd:=(descend 7 (by decide)).2
    have hbnd:=deadRank_le_six (s i)
    omega

/-- A finite core path has the exact cycle successor after seven
past edges whenever eight further edges remain. The extra edge retains
liveness of the successor; no infinite path is supplied. -/
theorem finite_joint_path_cycle_successor
    (s : Nat→Nat×Nat) (N : Nat)
    (hb : ∀ i,i≤N→(s i).1≤18 ∧ (s i).2≤18)
    (hc : ∀ i,i≤N→core (s i).1=true)
    (hs : ∀ i,i<N→∃ u v : Fin 2,
      s (i+1)=jointStep (s i).1 (s i).2 u.val v.val)
    (n : Nat) (hn : 7≤n) (hN : n+8≤N) :
    cycle (s n)=true ∧ s (n+1)=cycleNext (s n) := by
  have hl (i : Nat) (hi : i≤n+1) : live (s i)=true :=
    seven_future_edges_force_live s N hb hc hs i (by omega)
  have ranks (i : Nat) (hi : i≤n+1) :
      distance (s i)≤6 ∧ (distance (s i)=0 ↔ cycle (s i)=true) := by
    have ha : (s i).1<19 := by have h:=(hb i (by omega)).1;omega
    have hx : (s i).2<19 := by have h:=(hb i (by omega)).2;omega
    exact finite_live_rank ⟨(s i).1,ha⟩ ⟨(s i).2,hx⟩ (hl i hi)
  have stepFacts (i : Nat) (hi : i≤n) :
      (cycle (s i)=true →
        s (i+1)=cycleNext (s i) ∧ cycle (s (i+1))=true) ∧
      (cycle (s i)=false → distance (s (i+1))<distance (s i)) := by
    obtain ⟨u,v,he⟩:=hs i (by omega)
    have ha : (s i).1<19 := by have h:=(hb i (by omega)).1;omega
    have hx : (s i).2<19 := by have h:=(hb i (by omega)).2;omega
    have hcert:=finite_live_step ⟨(s i).1,ha⟩ ⟨(s i).2,hx⟩ u v
    dsimp only at hcert
    rw [←he] at hcert
    exact hcert (hc i (by omega)) (hc (i+1) (by omega))
      (hb (i+1) (by omega)).2 (hl i (by omega)) (hl (i+1) (by omega))
  have rankBound (k : Nat) : k≤n →
      cycle (s k)=true ∨ distance (s k)+k≤distance (s 0) := by
    induction k with
    | zero => intro _;exact Or.inr (by omega)
    | succ k ih =>
      intro hk
      have hprev:=ih (by omega)
      cases hz : cycle (s k) with
      | true => exact Or.inl ((stepFacts k (by omega)).1 hz).2
      | false =>
        rcases hprev with hbad|hbound
        · simp only [hz,Bool.false_eq_true] at hbad
        · have hd:=(stepFacts k (by omega)).2 hz
          exact Or.inr (by omega)
  have cn : cycle (s n)=true := by
    rcases rankBound n (by omega) with h|h
    · exact h
    · have hr:=(ranks 0 (by omega)).1
      omega
  exact ⟨cn,((stepFacts n (by omega)).1 cn).1⟩

#print axioms seven_future_edges_force_live
#print axioms finite_joint_path_cycle_successor
end NeutralNineCap.AlternatingOverflowFiniteJointPath
