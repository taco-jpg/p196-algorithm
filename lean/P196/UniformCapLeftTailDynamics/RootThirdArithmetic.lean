import Init

/-! Symbolic arithmetic of the original root-third candidate-domain proof.

Resource split of source8026530e after its compiler reached the1200-second
wall limit with no diagnostic. Statements and proof bodies are unchanged;
three former private helpers use RootThirdInternal for cross-module reuse.
Compilation and official replay of this split remain pending. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace RootThirdInternal

theorem root_third_arithmetic (w k p a z c y : Nat)
    (hw : w≤18) (hk : k≤1) (ha : a≤1) (hc : c≤1)
    (hp : p=6+(w+k)/10+w%10)
    (hcarry : (p+a)/10=1)
    (hz : z=(p+a)%10+p%10)
    (hy : y=7+(z+c)/10+(z+1)%10)
    (hyc : y=12 ∨ y=16) :
    w∈[6,8,9,15,17] ∧ (w=9 → k=1) := by
  have hq : (w+k)/10≤1 := by omega
  have hm : w%10<10 := Nat.mod_lt _ (by decide)
  have hp6 : 6≤p := by omega
  have hp16 : p≤16 := by omega
  have hp9 : 9≤p := by omega
  have hz13 : z≤13 := by
    by_cases hsmall : p<10
    · have hpval : p=9 := by omega
      have haval : a=1 := by omega
      rw [hpval,haval] at hz
      omega
    · have hmod : p%10=p-10 := by omega
      have hmoda : (p+a)%10=p+a-10 := by omega
      rw [hmod,hmoda] at hz
      omega
  have hzc : z=4 ∨ z=8 ∨ z=13 := by
    by_cases hsmall : z<9
    · have hqz : (z+c)/10=0 := by omega
      have hmz : (z+1)%10=z+1 := by omega
      rw [hqz,hmz] at hy
      rcases hyc with hy12 | hy16
      · left
        omega
      · right
        left
        omega
    · by_cases hz9 : z=9
      · rw [hz9] at hy
        have hqz : (9+c)/10≤1 := by omega
        rcases hyc with hy12 | hy16 <;> omega
      · have hz10 : 10≤z := by omega
        have hqz : (z+c)/10=1 := by omega
        have hmz : (z+1)%10=z-9 := by omega
        rw [hqz,hmz] at hy
        rcases hyc with hy12 | hy16
        · right
          right
          omega
        · omega
  have hp10 : 10≤p := by
    by_cases hp10 : 10≤p
    · exact hp10
    · have hpval : p=9 := by omega
      have haval : a=1 := by omega
      rw [hpval,haval] at hz
      rcases hzc with hz4 | hz8 | hz13 <;> omega
  have hmod : p%10=p-10 := by omega
  have hmoda : (p+a)%10=p+a-10 := by omega
  have hlinear : z+20=2*p+a := by omega
  have hpc : p=12 ∨ p=14 ∨ p=16 := by
    rcases hzc with hz4 | hz8 | hz13
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  have hwc : w=6 ∨ w=8 ∨ w=9 ∨ w=15 ∨ w=17 := by
    by_cases hsmall : w<10
    · have hmw : w%10=w := by omega
      rw [hmw] at hp
      rcases hpc with hp12 | hp14 | hp16
      · left
        omega
      · right
        left
        omega
      · right
        right
        left
        omega
    · have hmw : w%10=w-10 := by omega
      have hqw : (w+k)/10=1 := by omega
      rw [hmw,hqw] at hp
      rcases hpc with hp12 | hp14 | hp16
      · right
        right
        right
        left
        omega
      · right
        right
        right
        right
        omega
      · omega
  have hk9 : w=9 → k=1 := by
    intro hw9
    rw [hw9] at hp
    rcases hpc with hp12 | hp14 | hp16 <;> omega
  refine ⟨?_,hk9⟩
  simpa only [List.mem_cons,List.mem_singleton] using hwc

end RootThirdInternal

#print axioms RootThirdInternal.root_third_arithmetic
end UniformCapLeftTailDynamics
