import P196.SpatialFourRigidity.Coordinates

/-! The existing moving-cone argument depends only on its explicit local
predecessor rule. No global acceptance or right-cap premise is introduced.
The actual LEFT adapter and the local rank certificate must supply this rule. -/
namespace SpatialFourRigidity.ConeCore
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact local contract used at every step of the finite cone. -/
def PredecessorRule (Q : Nat → List Nat) (M r : Nat) : Prop :=
  ∀ t c, c+2<M →
    (∀ u, t≤u → u≤t+7 → origin u+2≤c) →
    (∀ u, t≤u → u≤t+7 →
      column Q u (c+1)=reference r u (c+1) ∧
      column Q u (c+2)=reference r u (c+2)) →
    column Q (t+3) c=reference r (t+3) c

private theorem origin_cone_bound (m l : Nat) :
    origin (456*m+36+4*l)≤60*m+l+1 := by
  by_cases hl : l<6
  · have hq : displacement (456*m+36+4*l)/20≤3*m := by
      unfold displacement
      omega
    unfold origin
    omega
  · have hd : displacement (456*m+36+4*l)≤60*m+l+1 := by
      unfold displacement
      omega
    unfold origin
    omega

theorem spatial_cone (Q : Nat → List Nat)
    (M r m : Nat) (hstep : PredecessorRule Q M r) (hM : 212*m+16≤M)
    (hb : ∀ t, t≤1064*m+72 →
      column Q t (212*m+13)=reference r t (212*m+13) ∧
      column Q t (212*m+14)=reference r t (212*m+14)) :
    column Q (456*m+32) (60*m+3)=reference r (456*m+32) (60*m+3) := by
  let k := 152*m+10
  let b := 60*m+3
  have hp : ∀ j, j≤k → ∀ t, 3*j≤t → t+4*j≤7*k+2 →
      column Q t (b+k-j)=reference r t (b+k-j) ∧
      column Q t (b+k-j+1)=reference r t (b+k-j+1) := by
    intro j
    induction j with
    | zero =>
      intro hj t ht hu
      have he := hb t (by dsimp [k] at hu; omega)
      simpa only [Nat.sub_zero,show b+k=212*m+13 by dsimp [b,k]; omega,
        show 212*m+13+1=212*m+14 by omega] using he
    | succ j ih =>
      intro hj t ht hu
      let c := b+k-(j+1)
      have hj' : j≤k := by omega
      have hc : b+k-j=c+1 := by dsimp [c,b]; omega
      have hnew := hstep (t-3) c (by
        dsimp [c,b,k] at *
        omega) (by
          intro u hlu hhu
          let l := k-(j+1)
          have htime : u≤456*m+36+4*l := by dsimp [l,k] at *; omega
          have hor := Nat.le_trans (origin_mono htime) (origin_cone_bound m l)
          dsimp [c,b,l,k] at *
          omega) (by
            intro u hlu hhu
            have hu' := ih hj' u (by omega) (by omega)
            rw [hc] at hu'
            simpa only [show c+1+1=c+2 by omega] using hu')
      have htime : t-3+3=t := by omega
      rw [htime] at hnew
      have hold := (ih hj' t (by omega) (by omega)).1
      rw [hc] at hold
      exact ⟨hnew,hold⟩
  have he := (hp k (by omega) (3*k+2) (by omega) (by omega)).1
  have ht : 3*k+2=456*m+32 := by dsimp [k]; omega
  have hc : b+k-k=60*m+3 := by dsimp [b]; omega
  simpa only [ht,hc] using he

theorem outer_thirteen (Q : Nat → List Nat) (m : Nat) :
    column Q (456*m+32) (60*m+3)=13 := by
  have ht : (456*m+32)%8=0 := by omega
  have hd : displacement (456*m+32)%20=4 := by unfold displacement; omega
  have ho : origin (456*m+32)=60*m := by unfold origin displacement; omega
  have hl : (pieces (456*m+32)).left=[17,3,1,13] := by
    change (outerBands.getD ((456*m+32)%8) []).take
      (displacement (456*m+32)%20)=_
    rw [ht,hd]
    rfl
  simp only [column,ho,show 60*m+3-60*m=3 by omega]
  change (((pieces (456*m+32)).left++Q ((456*m+32)%228))++
    (pieces (456*m+32)).right).getD 3 0=13
  rw [hl]
  rfl

private theorem wave_ne_thirteen (t : Nat) : wave t≠13 := by
  have h : ∀ p : Phase, wave p.val≠13 := by decide +kernel
  simpa only [wave,Nat.mod_mod] using h ⟨t%8,Nat.mod_lt _ (by decide)⟩

/-- Conditional contradiction from the supplied local physical rule.
This theorem alone does not assert that any cap supplies that rule. -/
theorem no_long_spatial_four (Q : Nat → List Nat)
    (M r m : Nat) (hstep : PredecessorRule Q M r) (hM : 212*m+16≤M)
    (hb : ∀ t, t≤1064*m+72 →
      column Q t (212*m+13)=reference r t (212*m+13) ∧
      column Q t (212*m+14)=reference r t (212*m+14)) : False := by
  have he := spatial_cone Q M r m hstep hM hb
  rw [outer_thirteen Q m] at he
  exact wave_ne_thirteen _ he.symm

#print axioms spatial_cone
#print axioms outer_thirteen
#print axioms no_long_spatial_four
end SpatialFourRigidity.ConeCore
