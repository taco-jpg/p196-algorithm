import P196.W20ScalarT240.ExceptionalPrefix

/-!
Original D14 same-row predecessors and shared sixth-column alternatives.
All unknown coefficients and actual suffix inlets remain symbolic.
Private adapters are credited to Terminal48BackFinite and B14BackFinite.
No new row-domain census. SOURCE ONLY: compilation/replay/audit pending.
-/
namespace W20ScalarT240.Terminal48D14Back
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem coordinates47five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 47 [13,a,z,x,y] dst c = true) :
    dst.getD 1 0=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 47 [13,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem head47 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 47 [13,a,z,x,y] dst c=true) :
    dst.getD 0 0=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 := by
  have hout := stationary_output 47 [13,a,z,x,y] dst c (by decide) he
  rw [←hout]
  rfl

/-- Exact actual47 source and its SAME depth-five inlet for the D14 target. -/
theorem phase47_d_fourteen_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 [13,a,z,x,y] [7,12,5,10,14] c=true) :
    a=5 ∧ z=12 ∧ x=14 ∧ y=16 ∧ c=1 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have e0 := head47 a z x y c [7,12,5,10,14] he
  obtain ⟨e1,e2,e3,e4⟩ := coordinates47five a z x y c [7,12,5,10,14] he
  change 7=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 12=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 5=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 10=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 14=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
  have h1zero : (a+(z+(x+(y+c)/10)/10)/10)/10=0 := by
    have hbits : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · exact hbit
    · simp [hbit] at e0
  have ha5 : a=5 := by
    have hsmall : a+(z+(x+(y+c)/10)/10)/10<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at e1
    omega
  subst a
  have h2one : (z+(x+(y+c)/10)/10)/10=1 := by
    have hbits : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · simp [hbit] at e1
    · exact hbit
  have hz12 : z=12 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbits with hbit | hbit <;>
      simp [hbit] at e2 h2one <;> omega
  subst z
  have h3one : (x+(y+c)/10)/10=1 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · simp [hbit] at e2
    · exact hbit
  have hx14 : x=14 := by
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbits with hbit | hbit <;>
      simp [hbit] at e3 h3one <;> omega
  subst x
  have hy16 : y=16 := by omega
  have hc1 : c=1 := by omega
  exact ⟨rfl,rfl,rfl,hy16,hc1⟩

/-- Shared actual47/48 edges retain all four D14 sixth-column alternatives. -/
theorem phase47_48_d_fourteen_sixth_branches (v w c d : Nat) (dst : List Nat)
    (hv : v≤18) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hentry : (v+c)/10=1)
    (he47 : partialEdgeB 47 [13,5,12,14,16,v] [7,12,5,10,14,w] c=true)
    (he48 : partialEdgeB 48 [7,12,5,10,14,w] dst d=true)
    (hr : dst.getD 4 0=5 ∨ dst.getD 4 0=7) :
    (dst.getD 4 0=5 ∧ v=9 ∧ c=1 ∧ w=0 ∧ (w+d)/10=0) ∨
    (dst.getD 4 0=5 ∧ v=14 ∧ c=0 ∧ w=9 ∧ (w+d)/10=1 ∧ d=1) ∨
    (dst.getD 4 0=7 ∧ v=10 ∧ c=1 ∧ w=2 ∧ (w+d)/10=0) ∨
    (dst.getD 4 0=7 ∧ v=15 ∧ c=0 ∧ w=11 ∧ (w+d)/10=1) := by
  have h47 := stationary_output 47 [13,5,12,14,16,v]
    [7,12,5,10,14,w] c (by decide) he47
  have e47 := congrArg (fun P : List Nat => P.getD 5 0) h47
  change (v+1)%10+(v+c)%10=w at e47
  have h48 := moving_output 48 [7,12,5,10,14,w] dst d (by decide) he48
  have e48 := congrArg (fun P : List Nat => P.getD 4 0) h48
  change (w+1)%10+(14+(w+d)/10)%10=dst.getD 4 0 at e48
  have hin : (w+d)/10≤1 := by omega
  have hw' : w=0 ∨ w=9 ∨ w=2 ∨ w=11 := by
    have hbits : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e48
      change (w+1)%10+4=dst.getD 4 0 at e48
      omega
    · rw [hbit] at e48
      change (w+1)%10+5=dst.getD 4 0 at e48
      omega
  have hc' : c=0 ∨ c=1 := by omega
  have hd' : d=0 ∨ d=1 := by omega
  rcases hw' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega

#print axioms phase47_d_fourteen_predecessor
#print axioms phase47_48_d_fourteen_sixth_branches
end W20ScalarT240.Terminal48D14Back
