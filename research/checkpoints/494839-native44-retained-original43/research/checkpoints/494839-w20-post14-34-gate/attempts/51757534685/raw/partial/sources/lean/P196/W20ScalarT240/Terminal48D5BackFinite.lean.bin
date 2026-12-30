import P196.W20ScalarT240.ExceptionalPrefix

/-!
Shared46..49 narrowing for actual48 prefix[7,12,5,10,5].
The sixth cell and every original suffix inlet remain attached to their
actual rows. Adapters are credited to Terminal48BackFinite and B14BackFinite.
No row-domain census is repeated. SOURCE ONLY: compilation/replay pending.
-/
namespace W20ScalarT240.Terminal48D5Back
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

/-- Exact actual47 source and its SAME depth-five inlet for the D5 target. -/
theorem phase47_d_five_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 [13,a,z,x,y] [7,12,5,10,5] c=true) :
    a=5 ∧ z=12 ∧ x=14 ∧ y=12 ∧ c=0 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have e0 := head47 a z x y c [7,12,5,10,5] he
  obtain ⟨e1,e2,e3,e4⟩ := coordinates47five a z x y c [7,12,5,10,5] he
  change 7=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 12=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 5=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 10=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 5=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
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
  have hy12 : y=12 := by omega
  have hc0 : c=0 := by omega
  exact ⟨rfl,rfl,rfl,hy12,hc0⟩

/-- Four earlier46 four-prefix forms and two fifth values follow from
bounded physical coefficients; no precomputed row table is required. -/
theorem phase46_d_twelve_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,a,z,x,y] [13,5,12,14,12] c=true) :
    a=15 ∧ (z=6 ∨ z=15) ∧ (x=8 ∨ x=17) ∧ (y=4 ∨ y=13) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates46five a z x y c [13,5,12,14,12] he
  change 5=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 12=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 14=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 12=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have h1one : (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by
    have hbits : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit
    · simp [hbit] at e1 <;> omega
    · exact hbit
  have ha15 : a=15 := by
    rw [h1one] at e1
    change 5=a%10 at e1
    omega
  subst a
  have hz' : z=6 ∨ z=15 := by
    have hbits : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbits with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hx' : x=8 ∨ x=17 := by
    have hbits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hz' with rfl | rfl <;>
      rcases hbits with hbit | hbit <;> simp [hbit] at e3 <;> omega
  have hy' : y=4 ∨ y=13 := by
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases hbits with hbit | hbit <;> simp [hbit] at e3 e4 <;> omega
  exact ⟨rfl,hz',hx',hy'⟩

private theorem sixth_coordinate46 (z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,15,z,x,y,w] dst c=true) :
    dst.getD 5 0 =
      (w+(y+(x+(z+1)/10)/10)/10)%10+(y+(w+c)/10)%10 := by
  have hout := stationary_output 46 [9,15,z,x,y,w] dst c (by decide) he
  rw [←hout]
  rfl

/-- The preceding shared46 edge forces the actual47 sixth to be at least3. -/
theorem phase46_d_next_sixth_lower (z x y w c : Nat) (dst : List Nat)
    (hz : z=6 ∨ z=15) (hx : x=8 ∨ x=17) (hy : y=4 ∨ y=13)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,15,z,x,y,w] dst c=true) :
    3≤dst.getD 5 0 := by
  have hlow : (x+(z+1)/10)/10≤1 := by omega
  have hin : (w+c)/10≤1 := by omega
  have e := sixth_coordinate46 z x y w c dst he
  rcases hy with rfl | rfl
  · have hzero : (4+(x+(z+1)/10)/10)/10=0 := by omega
    rw [hzero] at e
    have hbits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e
      change dst.getD 5 0=w%10+4 at e
      omega
    · rw [hbit] at e
      change dst.getD 5 0=w%10+5 at e
      omega
  · have hone : (13+(x+(z+1)/10)/10)/10=1 := by omega
    rw [hone] at e
    have hbits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases hbits with hbit | hbit
    · rw [hbit] at e
      change dst.getD 5 0=(w+1)%10+3 at e
      omega
    · rw [hbit] at e
      change dst.getD 5 0=(w+1)%10+4 at e
      omega

/-- The same adjacent47/48 edges retain exactly the D5 sixth branch.
This is a necessary restriction, not a realization of the partial edges. -/
theorem phase47_48_d_five_sixth_forced (v w c d : Nat) (dst : List Nat)
    (hv0 : 3≤v) (hv : v≤18) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hentry : (v+c)/10=0)
    (he47 : partialEdgeB 47 [13,5,12,14,12,v] [7,12,5,10,5,w] c=true)
    (he48 : partialEdgeB 48 [7,12,5,10,5,w] dst d=true)
    (hr : dst.getD 4 0=5 ∨ dst.getD 4 0=7) :
    dst.getD 4 0=7 ∧ v=5 ∧ c=0 ∧ w=11 ∧ (w+d)/10=1 := by
  have h47 := stationary_output 47 [13,5,12,14,12,v]
    [7,12,5,10,5,w] c (by decide) he47
  have e47 := congrArg (fun P : List Nat => P.getD 5 0) h47
  change (v+1)%10+(v+c)%10=w at e47
  have h48 := moving_output 48 [7,12,5,10,5,w] dst d (by decide) he48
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

#print axioms phase47_d_five_predecessor
#print axioms phase46_d_twelve_predecessor
#print axioms phase46_d_next_sixth_lower
#print axioms phase47_48_d_five_sixth_forced
end W20ScalarT240.Terminal48D5Back
