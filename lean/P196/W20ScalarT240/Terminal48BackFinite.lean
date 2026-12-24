import P196.W20ScalarT240.Terminal53Finite

/-!
Earlier actual48 support cuts for the remaining phase53 third6 branches.
Existing terminal46/47/48 domains are reused without a new state census.
Private output adapters and coordinates48 are credited to source-reviewed
Terminal53FourteenBackFinite. All unknown fifth cells and suffix bits
remain symbolic. SOURCE ONLY: compilation/replay/audit pending.
-/
namespace W20ScalarT240.Terminal48Back
open ExceptionalPrefix PrefixWindow45.Terminal53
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

private theorem coordinates47four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 47 [13,a,z,x] dst c = true) :
    dst.getD 1 0=(a+1)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 47 [13,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem coordinates46four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 46 [9,a,z,x] dst c = true) :
    dst.getD 1 0=a%10+(9+(a+(z+(x+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have hout := stationary_output 46 [9,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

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

private theorem coordinates48 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [7,a,z,x,y] dst c = true) :
    dst.getD 1 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 48 [7,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

/-- Necessary earlier prefix and actual inward bit for the small-first branch. -/
theorem phase47_small_first_predecessor (q dst : List Nat) (c : Nat)
    (hq : q ∈ terminalDomain 47) (hc : c≤1)
    (he : partialEdgeB 47 q dst c = true)
    (hd1 : dst.getD 1 0=3) (hd2 : dst.getD 2 0=5)
    (hd3 : dst.getD 3 0=1) :
    q=[13,1,2,10] ∧ c=1 := by
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 1 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 1 11 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 1 15 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 1 16 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 2 10 c dst he
    have hc1 : c=1 := by omega
    exact ⟨rfl,hc1⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 6 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 6 6 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 7 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 1 7 6 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 10 4 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 10 8 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 10 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 11 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 11 11 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 11 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 11 15 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 12 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 12 11 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 12 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 12 15 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 12 16 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates47four 5 14 18 c dst he
    exfalso
    omega

/-- Necessary earlier prefix and actual inward bit for the small-first branch. -/
theorem phase46_small_first_predecessor (q dst : List Nat) (c : Nat)
    (hq : q ∈ terminalDomain 46) (hc : c≤1)
    (he : partialEdgeB 46 q dst c = true)
    (hd1 : dst.getD 1 0=1) (hd2 : dst.getD 2 0=2)
    (hd3 : dst.getD 3 0=10) :
    q=[9,11,0,9] ∧ c=1 := by
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 0 9 c dst he
    have hc1 : c=1 := by omega
    exact ⟨rfl,hc1⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 4 1 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 4 2 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 4 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 4 11 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 5 0 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 5 1 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 5 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 9 0 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 9 1 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 9 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 9 6 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 13 1 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 13 2 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 13 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 13 11 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 14 0 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 14 1 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 14 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 11 14 10 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 4 0 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 4 4 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 4 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 4 13 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 4 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 6 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 15 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 5 18 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 4 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 8 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 13 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 17 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 6 18 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 8 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 0 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 4 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 9 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 13 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 13 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 14 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 14 6 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 14 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 14 15 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 14 18 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 4 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 5 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 8 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 13 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 14 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 17 c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates46four 15 15 18 c dst he
    exfalso
    omega

/-- Phase48 prefix [7,12,5,1,5] forces this actual47 five-prefix. -/
theorem phase47_small_fifth_predecessor (q dst : List Nat) (y c : Nat)
    (hq : q ∈ terminalDomain 47) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 (q++[y]) dst c = true)
    (hd1 : dst.getD 1 0=12) (hd2 : dst.getD 2 0=5)
    (hd3 : dst.getD 3 0=1) (hd4 : dst.getD 4 0=5) :
    q=[13,5,12,10] ∧ y=2 ∧ c=0 := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 10 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 11 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 15 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 16 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 2 10 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 6 5 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 6 6 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 7 5 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 7 6 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 4 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 8 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 9 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 10 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 11 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 14 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 15 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 10 y c dst he
    have hy2 : y=2 := by omega
    have hc0 : c=0 := by omega
    exact ⟨rfl,hy2,hc0⟩
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 11 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 14 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 15 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 16 y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 14 18 y c dst he
    exfalso
    omega

/-- Actual46 predecessors of either four-prefix cannot output fifth2. -/
theorem phase46_small_fifth_impossible (q dst : List Nat) (y c : Nat)
    (hq : q ∈ terminalDomain 46) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 46 (q++[y]) dst c = true)
    (hd1 : dst.getD 1 0=5) (hd2 : dst.getD 2 0=12)
    (hd3 : dst.getD 3 0=10 ∨ dst.getD 3 0=11)
    (hd4 : dst.getD 4 0=2) : False := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 0 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 4 1 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 4 2 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 4 10 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 4 11 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 5 0 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 5 1 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 5 10 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 9 0 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 9 1 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 9 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 9 6 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 13 1 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 13 2 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 13 10 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 13 11 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 14 0 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 14 1 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 14 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 11 14 10 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 4 0 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 4 4 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 4 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 4 13 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 4 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 6 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 15 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 5 18 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 4 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 8 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 13 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 17 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 6 18 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 8 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 0 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 4 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 9 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 13 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 13 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 14 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 14 6 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 14 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 14 15 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 14 18 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 4 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 5 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 8 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 13 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 14 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 17 y c dst he
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates46five 15 15 18 y c dst he
    omega

/-- Existing48 support of actual49 prefix[10,8,6,6], retaining all branches. -/
theorem phase48_six_six_predecessor (q : List Nat) (y c : Nat)
    (hq : q ∈ terminalDomain 48) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 48 (q++[y]) [10,8,6,6] c = true) :
    (q=[7,3,5,1] ∨ q=[7,12,5,1] ∨ q=[7,3,14,10] ∨
      q=[7,12,5,10]) ∧
      (y=5 ∨ y=14) := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 1 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 6 = (1+(3+3/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 6 = (y+(1+(3+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 2 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 6 = (2+(3+3/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 6 = (y+(2+(3+3/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 3 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 6 = (3+(3+3/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 6 = (y+(3+(3+3/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 10 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 6 = (10+(3+3/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 6 = (y+(10+(3+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 11 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 6 = (11+(3+3/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 6 = (y+(11+(3+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 12 y c [10,8,6,6] he
    change 8 = (3+3/10)%10+(3+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 6 = (12+(3+3/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 6 = (y+(12+(3+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 5 1 y c [10,8,6,6] he
    change 8 = (5+3/10)%10+(3+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 6 = (1+(5+3/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 6 = (y+(1+(5+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    refine ⟨?_, ?_⟩
    · exact Or.inl rfl
    · have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 10 y c [10,8,6,6] he
    change 8 = (12+3/10)%10+(3+(12+(10+(y+c)/10)/10)/10)%10 at h1
    change 6 = (10+(12+3/10)/10)%10+(12+(10+(y+c)/10)/10)%10 at h2
    change 6 = (y+(10+(12+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 11 y c [10,8,6,6] he
    change 8 = (12+3/10)%10+(3+(12+(11+(y+c)/10)/10)/10)%10 at h1
    change 6 = (11+(12+3/10)/10)%10+(12+(11+(y+c)/10)/10)%10 at h2
    change 6 = (y+(11+(12+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 12 y c [10,8,6,6] he
    change 8 = (12+3/10)%10+(3+(12+(12+(y+c)/10)/10)/10)%10 at h1
    change 6 = (12+(12+3/10)/10)%10+(12+(12+(y+c)/10)/10)%10 at h2
    change 6 = (y+(12+(12+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 10 y c [10,8,6,6] he
    change 8 = (14+3/10)%10+(3+(14+(10+(y+c)/10)/10)/10)%10 at h1
    change 6 = (10+(14+3/10)/10)%10+(14+(10+(y+c)/10)/10)%10 at h2
    change 6 = (y+(10+(14+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    refine ⟨?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 11 y c [10,8,6,6] he
    change 8 = (14+3/10)%10+(3+(14+(11+(y+c)/10)/10)/10)%10 at h1
    change 6 = (11+(14+3/10)/10)%10+(14+(11+(y+c)/10)/10)%10 at h2
    change 6 = (y+(11+(14+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 12 y c [10,8,6,6] he
    change 8 = (14+3/10)%10+(3+(14+(12+(y+c)/10)/10)/10)%10 at h1
    change 6 = (12+(14+3/10)/10)%10+(14+(12+(y+c)/10)/10)%10 at h2
    change 6 = (y+(12+(14+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 13 y c [10,8,6,6] he
    change 8 = (14+3/10)%10+(3+(14+(13+(y+c)/10)/10)/10)%10 at h1
    change 6 = (13+(14+3/10)/10)%10+(14+(13+(y+c)/10)/10)%10 at h2
    change 6 = (y+(13+(14+3/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 9 y c [10,8,6,6] he
    change 8 = (0+12/10)%10+(12+(0+(9+(y+c)/10)/10)/10)%10 at h1
    change 6 = (9+(0+12/10)/10)%10+(0+(9+(y+c)/10)/10)%10 at h2
    change 6 = (y+(9+(0+12/10)/10)/10)%10+(9+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 18 y c [10,8,6,6] he
    change 8 = (0+12/10)%10+(12+(0+(18+(y+c)/10)/10)/10)%10 at h1
    change 6 = (18+(0+12/10)/10)%10+(0+(18+(y+c)/10)/10)%10 at h2
    change 6 = (y+(18+(0+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 1 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 6 = (1+(3+12/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 6 = (y+(1+(3+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 2 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 6 = (2+(3+12/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 6 = (y+(2+(3+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 3 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 6 = (3+(3+12/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 6 = (y+(3+(3+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 10 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 6 = (10+(3+12/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 6 = (y+(10+(3+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 11 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 6 = (11+(3+12/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 6 = (y+(11+(3+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 12 y c [10,8,6,6] he
    change 8 = (3+12/10)%10+(12+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 6 = (12+(3+12/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 6 = (y+(12+(3+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 1 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 6 = (1+(5+12/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 6 = (y+(1+(5+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    refine ⟨?_, ?_⟩
    · exact Or.inr (Or.inl rfl)
    · have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 2 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(2+(y+c)/10)/10)/10)%10 at h1
    change 6 = (2+(5+12/10)/10)%10+(5+(2+(y+c)/10)/10)%10 at h2
    change 6 = (y+(2+(5+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 3 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(3+(y+c)/10)/10)/10)%10 at h1
    change 6 = (3+(5+12/10)/10)%10+(5+(3+(y+c)/10)/10)%10 at h2
    change 6 = (y+(3+(5+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 4 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(4+(y+c)/10)/10)/10)%10 at h1
    change 6 = (4+(5+12/10)/10)%10+(5+(4+(y+c)/10)/10)%10 at h2
    change 6 = (y+(4+(5+12/10)/10)/10)%10+(4+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 10 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(10+(y+c)/10)/10)/10)%10 at h1
    change 6 = (10+(5+12/10)/10)%10+(5+(10+(y+c)/10)/10)%10 at h2
    change 6 = (y+(10+(5+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    refine ⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 11 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(11+(y+c)/10)/10)/10)%10 at h1
    change 6 = (11+(5+12/10)/10)%10+(5+(11+(y+c)/10)/10)%10 at h2
    change 6 = (y+(11+(5+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 12 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(12+(y+c)/10)/10)/10)%10 at h1
    change 6 = (12+(5+12/10)/10)%10+(5+(12+(y+c)/10)/10)%10 at h2
    change 6 = (y+(12+(5+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 13 y c [10,8,6,6] he
    change 8 = (5+12/10)%10+(12+(5+(13+(y+c)/10)/10)/10)%10 at h1
    change 6 = (13+(5+12/10)/10)%10+(5+(13+(y+c)/10)/10)%10 at h2
    change 6 = (y+(13+(5+12/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 9 18 y c [10,8,6,6] he
    change 8 = (9+12/10)%10+(12+(9+(18+(y+c)/10)/10)/10)%10 at h1
    change 6 = (18+(9+12/10)/10)%10+(9+(18+(y+c)/10)/10)%10 at h2
    change 6 = (y+(18+(9+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega

/-- Correction to the omitted fourth case in the uncompiled ea883edc draft.
This is a partial-edge witness, not a full-cap witness. -/
theorem omitted_fourth_branch_witness :
    partialEdgeB 48 [7,12,5,10,5] [10,8,6,6] 0 = true := by
  decide +kernel

#print axioms omitted_fourth_branch_witness
#print axioms phase47_small_first_predecessor
#print axioms phase46_small_first_predecessor
#print axioms phase47_small_fifth_predecessor
#print axioms phase46_small_fifth_impossible
#print axioms phase48_six_six_predecessor
end W20ScalarT240.Terminal48Back
