import P196.W20ScalarT240.PrefixWindowCaps

/-! B1 sixth-cell refinement, separate from the frozen31 cohort.
The original42 coordinates are attributed to Head9Third43Cut.
SOURCE ONLY: actual-cap adapter, compilation/replay pending. -/
namespace W20ScalarT240.Terminal43B1SixthFinite
open ExceptionalPrefix PrefixWindow45
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Original42 predecessors of B1 have fifth5 or14, with their actual inlet. -/
theorem phase42_b1_fifth_family (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,14,10,9] c=true) :
    e=5 ∨ e=14 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,14,10,9] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 14=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 10=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 9=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by omega
  have hb' : b=6 ∨ b=15 := by
    have hbit : (b+(d+(e+c)/10)/10)/10=0 ∨
        (b+(d+(e+c)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hd' : d=4 ∨ d=13 := by
    have hbit : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 <;> omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  have hbit : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  rcases hd' with rfl | rfl
  · have hlo4 : (4+(b+a/10)/10)/10=0 := by omega
    rw [hlo4] at e4
    rcases hbit with hbit | hbit <;> simp only [hbit] at e4 <;> omega
  · have hlo4 : (13+(b+a/10)/10)/10=1 := by omega
    rw [hlo4] at e4
    rcases hbit with hbit | hbit <;> simp only [hbit] at e4 <;> omega

/-- The same original42 sixth output is at most15. Its deeper inlet remains free. -/
theorem phase42_b1_sixth_upper (a b d e u r : Nat) (dst : List Nat)
    (he : e=5 ∨ e=14) (hu : u≤18) (hr : r≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,u] dst r=true) :
    dst.getD 5 0≤15 := by
  have hout := stationary_output 42 [4,a,b,d,e,u] dst r (by decide) hedge
  have hs := congrArg (fun P : List Nat => P.getD 5 0) hout
  change (u+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(u+r)/10)%10=
    dst.getD 5 0 at hs
  have hbit : (u+r)/10≤1 := by omega
  have hlo : (u+(e+(d+(b+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  rcases he with rfl | rfl <;> omega

/-- The SAME43/44/45/46 sixth/fifth observations leave three B1 branches. -/
theorem b1_sixth_equations_restrict (s u v q k d r y46 : Nat)
    (hs : s≤15) (hu : u≤18) (hv : v≤18)
    (hq : q≤1) (hk : k≤1) (hd : d≤1) (hr : r≤1)
    (hc43 : (s+q)/10=1)
    (h43 : u=(s+1)%10+(s+q)%10)
    (hc44 : k=(u+d)/10)
    (h44 : v=u%10+k)
    (hc45 : (v+r)/10=0)
    (h45 : y46=v%10+(v+r)%10)
    (h46 : y46=2 ∨ y46=11) :
    (s=10 ∧ q=0) ∨ (s=12 ∧ q=0) ∨ (s=14 ∧ q=1) := by
  have hqbit : q=0 ∨ q=1 := by omega
  have hkbit : k=0 ∨ k=1 := by omega
  have hrbit : r=0 ∨ r=1 := by omega
  rcases hqbit with rfl | rfl <;> rcases hkbit with rfl | rfl <;>
    rcases hrbit with rfl | rfl <;> omega

#print axioms phase42_b1_fifth_family
#print axioms phase42_b1_sixth_upper
#print axioms b1_sixth_equations_restrict
end W20ScalarT240.Terminal43B1SixthFinite
