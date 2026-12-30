import P196.W20ScalarT240.ExceptionalPrefix

/-!
Shared46..49 obstruction for actual48 prefix[7,3,14,10,14].
All additional coefficients and suffix carries remain symbolic. Coordinate
adapters are credited to Terminal48BackFinite and B14BackFinite; no earlier
row-domain census is repeated. SOURCE ONLY: compilation/replay/audit pending.
-/
namespace W20ScalarT240.Terminal48C14Back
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

/-- Exact actual47 source and its SAME depth-five inlet for the C14 target. -/
theorem phase47_c_fourteen_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 [13,a,z,x,y] [7,3,14,10,14] c=true) :
    a=1 ∧ z=7 ∧ x=5 ∧ y=7 ∧ c=0 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have e0 := head47 a z x y c [7,3,14,10,14] he
  obtain ⟨e1,e2,e3,e4⟩ := coordinates47five a z x y c [7,3,14,10,14] he
  change 7=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 3=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 14=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 10=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 14=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
  have hu0 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 := by
    have hbit : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e0 <;> omega
  obtain ⟨ha1,ht0⟩ : a=1 ∧ (z+(x+(y+c)/10)/10)/10=0 := by
    have hbit : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e1 hu0 <;> omega
  subst a
  obtain ⟨hz7,hs0⟩ : z=7 ∧ (x+(y+c)/10)/10=0 := by
    have hbit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e2 ht0 <;> omega
  subst z
  obtain ⟨hx5,hr0⟩ : x=5 ∧ (y+c)/10=0 := by
    have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e3 hs0 <;> omega
  subst x
  have hy7 : y=7 := by omega
  have hc0 : c=0 := by omega
  exact ⟨rfl,rfl,rfl,hy7,hc0⟩

/-- Earlier46 fifth7 or16 follows from the bounded physical equations;
no precomputed row table is required. -/
theorem phase46_c_seven_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,a,z,x,y] [13,1,7,5,7] c=true) :
    a=11 ∧ (z=5 ∨ z=14) ∧ (x=0 ∨ x=9) ∧ (y=7 ∨ y=16) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates46five a z x y c [13,1,7,5,7] he
  change 1=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 7=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 5=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 7=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ha11 : a=11 := by
    have hbit : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e1 <;> omega
  subst a
  have hz' : z=5 ∨ z=14 := by
    have hbit : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hx' : x=0 ∨ x=9 := by
    have hbit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hbit with hbit | hbit <;>
      simp [hbit] at e3 <;> omega
  have hy' : y=7 ∨ y=16 := by
    have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 e4 <;> omega
  exact ⟨rfl,hz',hx',hy'⟩

private theorem sixth_coordinate46 (z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,11,z,x,y,w] dst c=true) :
    dst.getD 5 0 =
      (w+(y+(x+(z+1)/10)/10)/10)%10+(y+(w+c)/10)%10 := by
  have hout := stationary_output 46 [9,11,z,x,y,w] dst c (by decide) he
  rw [←hout]
  rfl

/-- The earlier shared46 edge gives the lower bound6 on the next sixth. -/
theorem phase46_c_next_sixth_lower (z x y w c : Nat) (dst : List Nat)
    (hz : z=5 ∨ z=14) (hx : x=0 ∨ x=9) (hy : y=7 ∨ y=16)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,11,z,x,y,w] dst c=true) :
    6≤dst.getD 5 0 := by
  have hlow : (x+(z+1)/10)/10≤1 := by omega
  have hin : (w+c)/10≤1 := by omega
  have e := sixth_coordinate46 z x y w c dst he
  have hbit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hy with rfl | rfl
  · have hzero : (7+(x+(z+1)/10)/10)/10=0 := by omega
    rw [hzero] at e
    rcases hbit with hbit | hbit <;> simp [hbit] at e ⊢ <;> omega
  · have hone : (16+(x+(z+1)/10)/10)/10=1 := by omega
    rw [hone] at e
    rcases hbit with hbit | hbit <;> simp [hbit] at e ⊢ <;> omega

/-- The later SAME47/48 edges give the conflicting upper bound5.
The middle sixth coefficient and each original edge inlet are shared. -/
theorem phase47_48_c_sixth_upper (v w c d : Nat) (dst : List Nat)
    (hv : v≤18) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hentry : (v+c)/10=0)
    (he47 : partialEdgeB 47 [13,1,7,5,7,v] [7,3,14,10,14,w] c=true)
    (he48 : partialEdgeB 48 [7,3,14,10,14,w] dst d=true)
    (hr : dst.getD 4 0=5 ∨ dst.getD 4 0=7) :
    v≤5 := by
  have h47 := stationary_output 47 [13,1,7,5,7,v]
    [7,3,14,10,14,w] c (by decide) he47
  have e47 := congrArg (fun P : List Nat => P.getD 5 0) h47
  change v%10+(v+c)%10=w at e47
  have h48 := moving_output 48 [7,3,14,10,14,w] dst d (by decide) he48
  have e48 := congrArg (fun P : List Nat => P.getD 4 0) h48
  change (w+1)%10+(14+(w+d)/10)%10=dst.getD 4 0 at e48
  have hin : (w+d)/10≤1 := by omega
  have hw' : w=0 ∨ w=2 ∨ w=9 ∨ w=11 := by
    have hbit : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e48 hr <;> omega
  omega

#print axioms phase47_c_fourteen_predecessor
#print axioms phase46_c_seven_predecessor
#print axioms phase46_c_next_sixth_lower
#print axioms phase47_48_c_sixth_upper
end W20ScalarT240.Terminal48C14Back
