import Std

/-! Exact scalar head equations for the remaining fourth10/source1 arm.
Six following carries are distinct. The preceding terminal-state bound
is explicit; no original orbit attachment is claimed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SevenFourthTenPositiveNextScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fourth_ten_positive_next_heads
    (s a b c d e f u p v z w h : Nat)
    (hs : s≤17)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (hSource : (s+a)/10=1)
    (hU : u=(s+1)%10+(s+a)%10)
    (hP : p=u%10+1+(u+b)/10)
    (hPZero : (p+c)/10=0)
    (hV : v=(p+1)%10+(p+c)%10)
    (hZ : z=v%10+2+(v+d)/10)
    (hZZero : (z+e)/10=0)
    (hW : w=z%10+(z+e)%10)
    (hWZero : (w+f)/10=0)
    (hH : h=w+9) :
    (((s=11 ∧ a=0) ∨ (s=15 ∧ a=1)) ∧
      p=4 ∧ c=1 ∧ v=10 ∧ z=3 ∧ w=6+e ∧ h=15+e) ∨
    (((s=11 ∧ a=1) ∨ (s=16 ∧ a=0)) ∧
      p=5 ∧ c=0 ∧ v=11 ∧ z=4 ∧ w=8+e ∧ h=17+e ∧
      (e=1 → f=0)) := by
  have hz4 : z≤4 := by omega
  have hp1 : 1≤p := by omega
  have hp9 : p≤9 := by omega
  have hu18 : u≤18 := by omega
  have hv18 : v≤18 := by omega
  have hULinear : u+19=2*s+a := by omega
  have hpNe9 : p≠9 := by
    intro hpEq
    have hc0 : c=0 := by omega
    have hv9 : v=9 := by
      simpa only [hpEq,hc0,Nat.reduceAdd,Nat.reduceMod] using hV
    have hZ9 := hZ
    rw [hv9] at hZ9
    simp only [Nat.reduceMod] at hZ9
    omega
  have hp8 : p≤8 := by omega
  have hVLinear : v=2*p+1+c := by omega
  have hv3 : 3≤v := by omega
  have hvCases : v=10 ∨ v=11 := by omega
  rcases hvCases with hv10 | hv11
  · have hp4 : p=4 := by omega
    have hc1 : c=1 := by omega
    have huCases : u=3 ∨ u=12 := by
      by_cases huLt : u<10
      · have hMod : u%10=u := Nat.mod_eq_of_lt huLt
        have huBound : u≤3 := by omega
        have hQuot : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
        exact Or.inl (by omega)
      · have hQuot : (u+b)/10=1 := by omega
        have hMod : u%10=u-10 := by omega
        exact Or.inr (by omega)
    have hsCases : (s=11 ∧ a=0) ∨ (s=15 ∧ a=1) := by
      rcases huCases with hu3 | hu12
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    have hz3 : z=3 := by omega
    have hw6 : w=6+e := by omega
    have hh15 : h=15+e := by omega
    exact Or.inl ⟨hsCases,hp4,hc1,hv10,hz3,hw6,hh15⟩
  · have hp5 : p=5 := by omega
    have hc0 : c=0 := by omega
    have huCases : u=4 ∨ u=13 := by
      by_cases huLt : u<10
      · have hMod : u%10=u := Nat.mod_eq_of_lt huLt
        have huBound : u≤4 := by omega
        have hQuot : (u+b)/10=0 := Nat.div_eq_of_lt (by omega)
        exact Or.inl (by omega)
      · have hQuot : (u+b)/10=1 := by omega
        have hMod : u%10=u-10 := by omega
        exact Or.inr (by omega)
    have hsCases : (s=11 ∧ a=1) ∨ (s=16 ∧ a=0) := by
      rcases huCases with hu4 | hu13
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    have hz4eq : z=4 := by omega
    have hw8 : w=8+e := by omega
    have hh17 : h=17+e := by omega
    have hfZero : e=1 → f=0 := by omega
    exact Or.inr ⟨hsCases,hp5,hc0,hv11,hz4eq,hw8,hh17,hfZero⟩

#print axioms fourth_ten_positive_next_heads
end UniformCapLeftTailDynamics.B581U9SevenFourthTenPositiveNextScalar
