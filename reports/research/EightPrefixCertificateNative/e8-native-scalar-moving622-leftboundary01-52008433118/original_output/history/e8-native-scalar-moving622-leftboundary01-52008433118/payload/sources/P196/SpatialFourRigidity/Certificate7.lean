prelude
import P196.SpatialFourRigidity.Defs
import Init.Omega
import Init.RCases

namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The two original validity equations and the actual next-X equation
leave only the two source branches identified in the existing phase7 review. -/
private theorem phase7_source_x_candidate (s u : State)
    (hs : Valid (7 : Phase) s)
    (hu : Valid (0 : Phase) u)
    (hx : u.x=nextX (7 : Phase) s) :
    (s.x=10 ∧ (s.z+s.a)/10=1) ∨
    (s.x=15 ∧ (s.z+s.a)/10=0) := by
  rcases hs with ⟨hsz,hsx,hsa,hsv⟩
  rcases hu with ⟨huz,hux,hua,huv⟩
  change (3+(s.x+(s.z+s.a)/10)/10)%10+3=7 at hsv
  change (7+(u.x+(u.z+u.a)/10)/10)%10+u.x%10=8 at huv
  change u.x=(s.x+(s.z+s.a)/10)%10+s.x%10 at hx
  have hsc : (s.z+s.a)/10≤1 := by omega
  have hsq : (s.x+(s.z+s.a)/10)/10≤1 := by omega
  have hsone : (s.x+(s.z+s.a)/10)/10=1 := by omega
  have huc : (u.z+u.a)/10≤1 := by omega
  have huq : (u.x+(u.z+u.a)/10)/10≤1 := by omega
  have hutwo : u.x=1 ∨ u.x=10 := by
    clear hx
    have hsmall : 7+(u.x+(u.z+u.a)/10)/10<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at huv
    by_cases hzero : (u.x+(u.z+u.a)/10)/10=0
    · left
      omega
    · right
      have hone : (u.x+(u.z+u.a)/10)/10=1 := by omega
      omega
  rcases hutwo with huone | huten
  · left
    omega
  · right
    omega

/-- At target phase0 the two existing label slices are definitionally equal.
This concerns only the certificate label, not equality of physical carries. -/
private theorem phase7_target_inlet_irrel (s : State) (z x : Nat) :
    RankEdge (7 : Phase) s ⟨z,x,0⟩ =
      RankEdge (7 : Phase) s ⟨z,x,1⟩ := by
  rfl

private theorem phase7_x10_data : ∀ z : Fin 19, ∀ a : Fin 2,
    (z.val+a.val)/10=1 →
    let s : State := ⟨z.val,10,a.val⟩
    RankEdge (7 : Phase) s
      ⟨nextZ (7 : Phase) s 0,nextX (7 : Phase) s,0⟩ := by
  decide +kernel

private theorem phase7_x15_data : ∀ z : Fin 19, ∀ a : Fin 2,
    (z.val+a.val)/10=0 →
    let s : State := ⟨z.val,15,a.val⟩
    RankEdge (7 : Phase) s
      ⟨nextZ (7 : Phase) s 0,nextX (7 : Phase) s,0⟩ := by
  decide +kernel

/-- The original phase7 public interface, with both validity premises and
all actual source coefficients, incoming bits, and farther-left digits. -/
theorem checked_edges_7 :
    ∀ z x : Fin 19, ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (7 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (7 : Phase) s d.val,nextX (7 : Phase) s,b.val⟩
    Valid (next (7 : Phase)) u → RankEdge (7 : Phase) s u := by
  intro z x a
  dsimp only
  intro hs d b hu
  let s : State := ⟨z.val,x.val,a.val⟩
  let u : State := ⟨nextZ (7 : Phase) s d.val,nextX (7 : Phase) s,b.val⟩
  have hc := phase7_source_x_candidate s u hs hu rfl
  have h0 : RankEdge (7 : Phase) s
      ⟨nextZ (7 : Phase) s 0,nextX (7 : Phase) s,0⟩ := by
    rcases hc with ⟨hx,hcarry⟩ | ⟨hx,hcarry⟩
    · change x.val=10 at hx
      simpa only [s,hx] using phase7_x10_data z a hcarry
    · change x.val=15 at hx
      simpa only [s,hx] using phase7_x15_data z a hcarry
  change RankEdge (7 : Phase) s
    ⟨nextZ (7 : Phase) s 0,nextX (7 : Phase) s,b.val⟩
  have hb : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  rcases hb with hb | hb
  · rw [hb]
    exact h0
  · rw [hb]
    exact Eq.mp (phase7_target_inlet_irrel s (nextZ (7 : Phase) s 0)
      (nextX (7 : Phase) s)) h0

#print axioms checked_edges_7
end SpatialFourRigidity
