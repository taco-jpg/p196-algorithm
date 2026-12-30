import P196.W20ScalarT240.ExceptionalPrefix

/-!
Symbolic earlier47/46 restrictions for source48[7,12,5,1,14].
All later coefficients and actual omitted-suffix bits remain symbolic.
No row-domain census is used: bounded coefficients and existing physical
prefix equations suffice. Private coordinate projections are copied with
credit to Terminal48BackFinitefe6cbd5a.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal48B14Back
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

/-- Exact actual47 source and its SAME depth-five inlet for the B14 target. -/
theorem phase47_b_fourteen_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 [13,a,z,x,y] [7,12,5,1,14] c=true) :
    a=5 ∧ z=12 ∧ x=10 ∧ y=6 ∧ c=1 := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  have e0 := head47 a z x y c [7,12,5,1,14] he
  obtain ⟨e1,e2,e3,e4⟩ := coordinates47five a z x y c [7,12,5,1,14] he
  change 7=4+(13+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e0
  change 12=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e1
  change 5=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 at e2
  change 1=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 at e3
  change 14=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 at e4
  have hu0 : (a+(z+(x+(y+c)/10)/10)/10)/10=0 := by
    have hbit : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e0 <;> omega
  obtain ⟨ha5,ht1⟩ : a=5 ∧ (z+(x+(y+c)/10)/10)/10=1 := by
    have hbit : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e1 hu0 <;> omega
  subst a
  obtain ⟨hz12,hs1⟩ : z=12 ∧ (x+(y+c)/10)/10=1 := by
    have hbit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e2 ht1 <;> omega
  subst z
  obtain ⟨hx10,hr0⟩ : x=10 ∧ (y+c)/10=0 := by
    have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e3 hs1 <;> omega
  subst x
  have hy6 : y=6 := by omega
  have hc1 : c=1 := by omega
  exact ⟨rfl,rfl,rfl,hy6,hc1⟩

/-- Four earlier46 four-prefix forms and two fifth values follow from
bounded physical coefficients; no precomputed row table is required. -/
theorem phase46_b_fourteen_predecessor (a z x y c : Nat)
    (ha : a≤18) (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,a,z,x,y] [13,5,12,10,6] c=true) :
    a=15 ∧ (z=6 ∨ z=15) ∧ (x=4 ∨ x=13) ∧ (y=2 ∨ y=11) := by
  have h4 : (y+c)/10≤1 := by omega
  have h3 : (x+(y+c)/10)/10≤1 := by omega
  have h2 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(z+(x+(y+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates46five a z x y c [13,5,12,10,6] he
  change 5=a%10+(9+(a+(z+(x+(y+c)/10)/10)/10)/10)%10 at e1
  change 12=(z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 at e2
  change 10=(x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 at e3
  change 6=(y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 at e4
  have ha15 : a=15 := by
    have hbit : (a+(z+(x+(y+c)/10)/10)/10)/10=0 ∨
        (a+(z+(x+(y+c)/10)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e1 <;> omega
  subst a
  have hz' : z=6 ∨ z=15 := by
    have hbit : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hx' : x=4 ∨ x=13 := by
    have hbit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hbit with hbit | hbit <;>
      simp [hbit] at e3 <;> omega
  have hy' : y=2 ∨ y=11 := by
    have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 e4 <;> omega
  exact ⟨rfl,hz',hx',hy'⟩

private theorem sixth_coordinate46 (z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,15,z,x,y,w] dst c=true) :
    dst.getD 5 0 =
      (w+(y+(x+(z+1)/10)/10)/10)%10+(y+(w+c)/10)%10 := by
  have hout := stationary_output 46 [9,15,z,x,y,w] dst c (by decide) he
  rw [←hout]
  rfl

/-- The shared46 edge bounds the actual next sixth coefficient by12.
The bound11 would be stronger and is not asserted. -/
theorem phase46_b_next_sixth_bound (z x y w c : Nat) (dst : List Nat)
    (hz : z=6 ∨ z=15) (hx : x=4 ∨ x=13) (hy : y=2 ∨ y=11)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 46 [9,15,z,x,y,w] dst c=true) :
    dst.getD 5 0≤12 := by
  have hlow : (x+(z+1)/10)/10≤1 := by omega
  have hin : (w+c)/10≤1 := by omega
  have e := sixth_coordinate46 z x y w c dst he
  have hbit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hy with rfl | rfl
  · have hzero : (2+(x+(z+1)/10)/10)/10=0 := by omega
    rw [hzero] at e
    rcases hbit with hbit | hbit <;> simp [hbit] at e ⊢ <;> omega
  · have hone : (11+(x+(z+1)/10)/10)/10=1 := by omega
    rw [hone] at e
    rcases hbit with hbit | hbit <;> simp [hbit] at e ⊢ <;> omega

/-- Two actual adjacent prefix edges share the SAME middle sixth cell.
The deeper inlet at each edge remains its own bounded actual carry. -/
theorem phase47_48_b_sixth_branches (v w c d : Nat) (dst : List Nat)
    (hv : v≤12) (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hentry : (v+c)/10=1)
    (he47 : partialEdgeB 47 [13,5,12,10,6,v] [7,12,5,1,14,w] c=true)
    (he48 : partialEdgeB 48 [7,12,5,1,14,w] dst d=true)
    (hr : dst.getD 4 0=5 ∨ dst.getD 4 0=7) :
    (dst.getD 4 0=5 ∧ v=10 ∧ c=0 ∧ w=0 ∧ (w+d)/10=0) ∨
    (dst.getD 4 0=5 ∧ v=9 ∧ c=1 ∧ w=9 ∧ (w+d)/10=1 ∧ d=1) ∨
    (dst.getD 4 0=7 ∧ v=11 ∧ c=0 ∧ w=2 ∧ (w+d)/10=0) := by
  have h47 := stationary_output 47 [13,5,12,10,6,v]
    [7,12,5,1,14,w] c (by decide) he47
  have e47 := congrArg (fun P : List Nat => P.getD 5 0) h47
  change v%10+(v+c)%10=w at e47
  have h48 := moving_output 48 [7,12,5,1,14,w] dst d (by decide) he48
  have e48 := congrArg (fun P : List Nat => P.getD 4 0) h48
  change (w+1)%10+(14+(w+d)/10)%10=dst.getD 4 0 at e48
  have hin : (w+d)/10≤1 := by omega
  have hbit : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases hbit with hbit | hbit <;> simp [hbit] at e48 hr ⊢ <;> omega

#print axioms phase47_b_fourteen_predecessor
#print axioms phase46_b_fourteen_predecessor
#print axioms phase46_b_next_sixth_bound
#print axioms phase47_48_b_sixth_branches
end W20ScalarT240.Terminal48B14Back
