import P196.W20ScalarT240.ExceptionalPrefix

/-!
Shared46..49 narrowing for actual48 prefix[7,3,14,10,5].
All additional coefficients and suffix carries remain symbolic. Coordinate
adapters are credited to Terminal48BackFinite and B14BackFinite; no earlier
row-domain census is repeated. SOURCE ONLY: compilation/replay/audit pending.
-/
namespace W20ScalarT240.Terminal48C5Back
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

private theorem coordinates46five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,a,z,x,y] dst c = true) :
    dst.getD 1 0=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 46 [9,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem head47 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 47 [13,a,z,x,y] dst c=true) :
    dst.getD 0 0=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 := by
  have hout := stationary_output 47 [13,a,z,x,y] dst c (by decide) he
  rw [←hout]
  rfl

/-- Exact actual47 source and its SAME depth-five inlet for the C5 target. -/
theorem phase47_c_five_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 [13,a,z,x,y] [7,3,14,10,5] c=true) :
    a=1 ∧ z=7 ∧ x=5 ∧ y=2 ∧ c=1 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have e0 := head47 a z x y c [7,3,14,10,5] he
  obtain ⟨e1,e2,e3,e4⟩ := coordinates47five a z x y c [7,3,14,10,5] he
  change 7=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 3=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 14=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 10=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 5=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
  have h1zero : (a+(z+(x+(y+c)/10)/10)/10)/10=0 := by
    have hbits : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · exact hbit
    · simp [hbit] at e0
  have ha1 : a=1 := by
    have hsmall : a+(z+(x+(y+c)/10)/10)/10<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at e1
    omega
  subst a
  have h2zero : (z+(x+(y+c)/10)/10)/10=0 := by
    have hbits : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · exact hbit
    · simp [hbit] at e1
  have hz7 : z=7 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbits with hbit | hbit <;>
      simp [hbit] at e2 h2zero <;> omega
  subst z
  have h3zero : (x+(y+c)/10)/10=0 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · exact hbit
    · simp [hbit] at e2
  have hx5 : x=5 := by
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbits with hbit | hbit <;>
      simp [hbit] at e3 h3zero <;> omega
  subst x
  have hy2 : y=2 := by omega
  have hc1 : c=1 := by omega
  exact ⟨rfl,rfl,rfl,hy2,hc1⟩

/-- Earlier46 fifth2 or11 follows from the bounded physical equations;
no precomputed row table is required. -/
theorem phase46_c_two_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,a,z,x,y] [13,1,7,5,2] c=true) :
    a=11 ∧ (z=5 ∨ z=14) ∧ (x=0 ∨ x=9) ∧ (y=2 ∨ y=11) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates46five a z x y c [13,1,7,5,2] he
  change 1=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 7=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 5=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 2=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have h1one : (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by
    have hbits : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · simp [hbit] at e1 <;> omega
    · exact hbit
  have ha11 : a=11 := by
    rw [h1one] at e1
    change 1=a%10 at e1
    omega
  subst a
  have hz' : z=5 ∨ z=14 := by
    have hbits : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hx' : x=0 ∨ x=9 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hz' with rfl | rfl <;>
      rcases hbits with hbit | hbit <;> simp [hbit] at e3 <;> omega
  have hy' : y=2 ∨ y=11 := by
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases hbits with hbit | hbit <;> simp [hbit] at e3 e4 <;> omega
  exact ⟨rfl,hz',hx',hy'⟩

private theorem sixth_coordinate46 (z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,11,z,x,y,w] dst c=true) :
    dst.getD 5 0 =
      (w+(y+(x+(z+1)/10)/10)/10)%10+(y+(w+c)/10)%10 := by
  have hout := stationary_output 46 [9,11,z,x,y,w] dst c (by decide) he
  rw [←hout]
  rfl

/-- The preceding shared46 edge bounds the actual47 sixth by12. -/
theorem phase46_c_next_sixth_bound (z x y w c : Nat) (dst : List Nat)
    (hz : z=5 ∨ z=14) (hx : x=0 ∨ x=9) (hy : y=2 ∨ y=11)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,11,z,x,y,w] dst c=true) :
    dst.getD 5 0≤12 := by
  have hlow : (x+(z+1)/10)/10≤1 := by omega
  have hin : (w+c)/10≤1 := by omega
  have e := sixth_coordinate46 z x y w c dst he
  rcases hy with rfl | rfl
  · have hzero : (2+(x+(z+1)/10)/10)/10=0 := by omega
    rw [hzero] at e
    have hbits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e
      change dst.getD 5 0=w%10+2 at e
      omega
    · rw [hbit] at e
      change dst.getD 5 0=w%10+3 at e
      omega
  · have hone : (11+(x+(z+1)/10)/10)/10=1 := by omega
    rw [hone] at e
    have hbits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e
      change dst.getD 5 0=(w+1)%10+1 at e
      omega
    · rw [hbit] at e
      change dst.getD 5 0=(w+1)%10+2 at e
      omega

/-- The SAME adjacent47/48 edges retain two necessary C5 sixth branches.
The earlier46 bound removes the otherwise possible larger sixth values. -/
theorem phase47_48_c_five_sixth_branches (v w c d : Nat) (dst : List Nat)
    (hv : v≤12) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hentry : (v+c)/10=1)
    (he47 : partialEdgeB 47 [13,1,7,5,2,v] [7,3,14,10,5,w] c=true)
    (he48 : partialEdgeB 48 [7,3,14,10,5,w] dst d=true)
    (hr : dst.getD 4 0=5 ∨ dst.getD 4 0=7) :
    (dst.getD 4 0=5 ∧ v=10 ∧ c=0 ∧ w=0 ∧ (w+d)/10=0) ∨
      (dst.getD 4 0=7 ∧ v=11 ∧ c=0 ∧ w=2 ∧ (w+d)/10=0) := by
  have h47 := stationary_output 47 [13,1,7,5,2,v]
    [7,3,14,10,5,w] c (by decide) he47
  have e47 := congrArg (fun P : List Nat => P.getD 5 0) h47
  change v%10+(v+c)%10=w at e47
  have h48 := moving_output 48 [7,3,14,10,5,w] dst d (by decide) he48
  have e48 := congrArg (fun P : List Nat => P.getD 4 0) h48
  change w%10+(5+(w+d)/10)%10=dst.getD 4 0 at e48
  have hin : (w+d)/10≤1 := by omega
  have hw' : w=0 ∨ w=2 ∨ w=11 := by
    have hbits : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e48
      change w%10+5=dst.getD 4 0 at e48
      omega
    · rw [hbit] at e48
      change w%10+6=dst.getD 4 0 at e48
      omega
  omega

#print axioms phase47_c_five_predecessor
#print axioms phase46_c_two_predecessor
#print axioms phase46_c_next_sixth_bound
#print axioms phase47_48_c_five_sixth_branches
end W20ScalarT240.Terminal48C5Back
