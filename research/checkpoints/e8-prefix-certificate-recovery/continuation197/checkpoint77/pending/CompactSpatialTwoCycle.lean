import CompactRootPredecessor
import Lean.PrivateName

/-!
Original W20Spatial.Step equations on a distinct 160-step temporal cycle.
This does not relabel the original Fin240 Link, Word, or terminal predicate.
No donor, center, compact flag, or complete compact return is assumed.
-/
namespace Rec0Rotation.CompactSpatialTwoCycle
open W20Spatial W20ScalarT240

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "spatialTwoCycleStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

abbrev Time160 := Fin 160

def next160 (i : Time160) : Time160 :=
  ⟨(i.val+1)%160, by omega⟩

def halfIndex (i : Time160) : Time160 :=
  ⟨(i.val+80)%160, by omega⟩

def halfTurn {α : Type} (f : Time160 → α) (i : Time160) : α :=
  f (halfIndex i)

def Link160 (p : Time160 → Port) (x : Time160 → Nat)
    (q : Time160 → Port) : Prop :=
  ∀ i, Step i.val (p i) (x i) (x (next160 i)) (q i)

private def ElevenRelated (x y : Nat) : Prop :=
  x = y ∨ x+11 = y ∨ y+11 = x

private theorem equal_label_step
    (t : Nat) (p q : Port) (x y u v : Nat) (hxy : x = y)
    (hx : Step t p x u q) (hy : Step t q y v p) :
    p = q ∧ u = v := by
  subst y
  rcases p with ⟨a,c,A⟩
  rcases q with ⟨b,d,B⟩
  have hxl := hx.2.2.2.1
  have hxh := hx.2.2.2.2.1
  have hyl := hy.2.2.2.1
  have hyh := hy.2.2.2.2.1
  change (x+a)/10 = b at hxl
  change (x+d)/10 = c at hxh
  change (x+b)/10 = a at hyl
  change (x+c)/10 = d at hyh
  have hcarry : a = b ∧ c = d := by omega
  rcases hcarry with ⟨hab,hcd⟩
  cases hab
  cases hcd
  have hx' := (spatialTwoCycleStepPhase t _ _ _ _).mp hx
  have hy' := (spatialTwoCycleStepPhase t _ _ _ _).mp hy
  have hm : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hm with hm | hm | hm | hm
  all_goals
    rw [hm] at hx' hy'
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hx' hy'
    have hd : A = B ∧ u = v := by omega
    rcases hd with ⟨hAB,huv⟩
    subst B
    exact ⟨rfl,huv⟩

private theorem even_next_related
    (t : Nat) (p q : Port) (x y u v : Nat) (ht : t%2=0)
    (hx : Step t p x u q) (hy : Step t q y v p) :
    ElevenRelated u v := by
  rcases p with ⟨a,c,A⟩
  rcases q with ⟨b,d,B⟩
  have hx' := (spatialTwoCycleStepPhase t _ _ _ _).mp hx
  have hy' := (spatialTwoCycleStepPhase t _ _ _ _).mp hy
  have hm : t%4=0 ∨ t%4=2 := by omega
  rcases hm with hm | hm
  all_goals
    rw [hm] at hx' hy'
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hx' hy'
    unfold ElevenRelated
    omega

private theorem gap_odd_equal
    (t : Nat) (p q : Port) (x y u v : Nat) (ht : t%2=1)
    (hgap : x+11=y)
    (hx : Step t p x u q) (hy : Step t q y v p) :
    u = v := by
  rcases p with ⟨a,c,A⟩
  rcases q with ⟨b,d,B⟩
  have hx' := (spatialTwoCycleStepPhase t _ _ _ _).mp hx
  have hy' := (spatialTwoCycleStepPhase t _ _ _ _).mp hy
  have hm : t%4=1 ∨ t%4=3 := by omega
  rcases hm with hm | hm
  all_goals
    rw [hm] at hx' hy'
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hx' hy'
    omega

private theorem related_odd_equal
    (t : Nat) (p q : Port) (x y u v : Nat) (ht : t%2=1)
    (hrel : ElevenRelated x y)
    (hx : Step t p x u q) (hy : Step t q y v p) :
    u = v := by
  rcases hrel with hxy | hxy | hyx
  · exact (equal_label_step t p q x y u v hxy hx hy).2
  · exact gap_odd_equal t p q x y u v ht hxy hx hy
  · exact (gap_odd_equal t q p y x v u ht hyx hy hx).symm

/-- A closed pair of actual spatial edges cannot support distinct columns.
Both port fields carrying normalization state and the delay are retained. -/
theorem two_column_cycle_collapses
    (p q : Time160 → Port) (x y : Time160 → Nat)
    (hpq : Link160 p x q) (hqp : Link160 q y p) :
    p = q ∧ x = y := by
  have heven : ∀ i : Time160, i.val%2=0 → x i = y i := by
    intro i hi
    let j : Time160 := ⟨(i.val+158)%160, by omega⟩
    let k : Time160 := next160 j
    have hj : j.val%2=0 := by
      dsimp [j]
      omega
    have hk : k.val%2=1 := by
      dsimp [k,next160,j]
      omega
    have hki : next160 k = i := by
      apply Fin.ext
      have hi' := i.isLt
      dsimp [k,next160,j]
      omega
    have hrel := even_next_related j.val (p j) (q j)
      (x j) (y j) (x (next160 j)) (y (next160 j)) hj (hpq j) (hqp j)
    change ElevenRelated (x k) (y k) at hrel
    have heq := related_odd_equal k.val (p k) (q k)
      (x k) (y k) (x (next160 k)) (y (next160 k)) hk hrel (hpq k) (hqp k)
    simpa only [hki] using heq
  have hxy : x = y := by
    funext i
    by_cases hi : i.val%2=0
    · exact heven i hi
    · let j : Time160 := ⟨(i.val+159)%160, by omega⟩
      have hj : j.val%2=0 := by
        dsimp [j]
        omega
      have hji : next160 j = i := by
        apply Fin.ext
        have hi' := i.isLt
        dsimp [next160,j]
        omega
      have heq := (equal_label_step j.val (p j) (q j)
        (x j) (y j) (x (next160 j)) (y (next160 j))
        (heven j hj) (hpq j) (hqp j)).2
      simpa only [hji] using heq
  constructor
  · funext i
    exact (equal_label_step i.val (p i) (q i)
      (x i) (y i) (x (next160 i)) (y (next160 i))
      (congrFun hxy i) (hpq i) (hqp i)).1
  · exact hxy

private theorem halfIndex_next (i : Time160) :
    halfIndex (next160 i) = next160 (halfIndex i) := by
  apply Fin.ext
  dsimp [halfIndex,next160]
  omega

private theorem halfIndex_phase (i : Time160) :
    (halfIndex i).val%4 = i.val%4 := by
  dsimp [halfIndex]
  omega

private theorem halfIndex_twice (i : Time160) :
    halfIndex (halfIndex i) = i := by
  apply Fin.ext
  have hi := i.isLt
  dsimp [halfIndex]
  omega

private theorem halfTurn_twice {α : Type} (f : Time160 → α) :
    halfTurn (halfTurn f) = f := by
  funext i
  change f (halfIndex (halfIndex i)) = f i
  rw [halfIndex_twice]

/-- The same two profiles and the same column move by eighty time steps. -/
theorem half_turn_link
    (p q : Time160 → Port) (x : Time160 → Nat)
    (h : Link160 p x q) :
    Link160 (halfTurn p) (halfTurn x) (halfTurn q) := by
  intro i
  have hs := h (halfIndex i)
  have hs' := (spatialTwoCycleStepPhase (halfIndex i).val
    (p (halfIndex i)) (q (halfIndex i))
    (x (halfIndex i)) (x (next160 (halfIndex i)))).mp hs
  apply (spatialTwoCycleStepPhase i.val _ _ _ _).mpr
  simpa only [halfTurn,halfIndex_next,halfIndex_phase] using hs'

/-- A one-column half-lap twist is necessarily eighty-periodic. -/
theorem half_lap_one_column_collapses
    (p : Time160 → Port) (x : Time160 → Nat)
    (h : Link160 p x (halfTurn p)) :
    p = halfTurn p ∧ x = halfTurn x := by
  have hback := half_turn_link p (halfTurn p) x h
  rw [halfTurn_twice] at hback
  exact two_column_cycle_collapses p (halfTurn p) x (halfTurn x) h hback

/-- Two actual edges to the half-lap translate give a four-edge spatial
cycle. This supplies no missing donor edge, terminal edge, or coefficient. -/
theorem two_column_half_lap_cycle
    (p q : Time160 → Port) (x y : Time160 → Nat)
    (hfirst : Link160 p x q) (hsecond : Link160 q y (halfTurn p)) :
    Link160 p x q ∧
    Link160 q y (halfTurn p) ∧
    Link160 (halfTurn p) (halfTurn x) (halfTurn q) ∧
    Link160 (halfTurn q) (halfTurn y) p := by
  have hthird := half_turn_link p q x hfirst
  have hfourth := half_turn_link q (halfTurn p) y hsecond
  rw [halfTurn_twice] at hfourth
  exact ⟨hfirst,hsecond,hthird,hfourth⟩

#print axioms two_column_cycle_collapses
#print axioms half_turn_link
#print axioms half_lap_one_column_collapses
#print axioms two_column_half_lap_cycle
end Rec0Rotation.CompactSpatialTwoCycle
