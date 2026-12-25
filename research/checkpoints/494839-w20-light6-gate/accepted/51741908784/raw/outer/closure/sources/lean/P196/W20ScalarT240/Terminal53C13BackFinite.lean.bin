import P196.W20ScalarT240.Terminal53Finite

/-!
Symbolic history of source52[13,17,11,13,18]. Existing terminal tables
are reused, not recomputed. No forward fourth-domain theorem is assumed.
Private stationary_output/moving_output/coordinates48 are credited exact copies from
FourteenBackFinite9fa7ff96; coordinates51 from TwelveBackFinitec43294d9;
coordinates49 from C4BackFinite961c0745. No new credit for these adapters.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C13Back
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


private theorem coordinates51 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 51 [6,a,z,x,y] dst c = true) :
    dst.getD 1 0 = a%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 51 [6,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩


private theorem coordinates49 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 49 [10,a,z,x,y] dst c=true) :
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 49 [10,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩


private theorem coordinates48 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [7,a,z,x,y] dst c = true) :
    dst.getD 1 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 48 [7,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩



/-- The exact C13 fifth18 source fixes the same phase51 prefix and inlet1. -/
theorem phase51_c13_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q∈terminalDomain 51) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 51 (q++[x,y]) dst c=true)
    (h1 : dst.getD 1 0=17) (h2 : dst.getD 2 0=11)
    (h3 : dst.getD 3 0=13) (h4 : dst.getD 4 0=18) :
    q=[6,8,15] ∧ x=16 ∧ y=8 ∧ c=1 := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 4 3 x y c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 4 5 x y c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 4 7 x y c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 11 x y c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 13 x y c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 15 x y c dst he
    have hx16 : x=16 := by
      have hsecond : 11=5+(15+(x+(y+c)/10)/10)%10 := by
        simpa only [h2] using e2
      have hthird : 13=(x+1)%10+(x+(y+c)/10)%10 := by
        simpa only [h3] using e3
      have hnear1 : (x+(y+c)/10)/10=1 := by omega
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;>
        simp [hbit] at hnear1 hthird <;> omega
    have hy8 : y=8 := by omega
    have hc1 : c=1 := by omega
    exact ⟨rfl,hx16,hy8,hc1⟩
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 17 x y c dst he
    exfalso
    omega

/-- Actual target50 prefix[0,17,16,18,9] fixes phase49's source/inlet. -/
theorem phase49_c13_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q∈terminalDomain 49) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 49 (q++[x,y]) dst c=true)
    (h2 : dst.getD 2 0=16) (h3 : dst.getD 3 0=18)
    (h4 : dst.getD 4 0=9) :
    q=[10,8,8] ∧ x=9 ∧ y=4 ∧ c=1 := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e2,e3,e4⟩ := coordinates49 3 9 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 4 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 5 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 6 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 6 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 7 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 8 x y c dst he
    have hx9 : x=9 := by omega
    have hy4 : y=4 := by omega
    have hc1 : c=1 := by omega
    exact ⟨rfl,hx9,hy4,hc1⟩
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 9 x y c dst he
    exfalso
    omega

/-- All three existing phase48 four-prefix branches must be retained.
The omitted-suffix inlet remains the same arbitrary bounded c. -/
theorem phase48_c13_predecessor (q : List Nat) (y c : Nat)
    (hq : q∈terminalDomain 48) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 48 (q++[y]) [10,8,8,9] c=true) :
    (q=[7,3,14,12] ∨ q=[7,12,5,3] ∨ q=[7,12,5,12]) ∧
      (y=6 ∨ y=15) := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 1 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 8=(1+(3+3/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 9=(y+(1+(3+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 2 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 8=(2+(3+3/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 9=(y+(2+(3+3/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 3 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 8=(3+(3+3/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 9=(y+(3+(3+3/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 10 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 8=(10+(3+3/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 9=(y+(10+(3+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 11 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 8=(11+(3+3/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 9=(y+(11+(3+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 12 y c [10,8,8,9] he
    change 8=(3+3/10)%10+(3+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 8=(12+(3+3/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 9=(y+(12+(3+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 5 1 y c [10,8,8,9] he
    change 8=(5+3/10)%10+(3+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 8=(1+(5+3/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 9=(y+(1+(5+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 10 y c [10,8,8,9] he
    change 8=(12+3/10)%10+(3+(12+(10+(y+c)/10)/10)/10)%10 at h1
    change 8=(10+(12+3/10)/10)%10+(12+(10+(y+c)/10)/10)%10 at h2
    change 9=(y+(10+(12+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 11 y c [10,8,8,9] he
    change 8=(12+3/10)%10+(3+(12+(11+(y+c)/10)/10)/10)%10 at h1
    change 8=(11+(12+3/10)/10)%10+(12+(11+(y+c)/10)/10)%10 at h2
    change 9=(y+(11+(12+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 12 y c [10,8,8,9] he
    change 8=(12+3/10)%10+(3+(12+(12+(y+c)/10)/10)/10)%10 at h1
    change 8=(12+(12+3/10)/10)%10+(12+(12+(y+c)/10)/10)%10 at h2
    change 9=(y+(12+(12+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 10 y c [10,8,8,9] he
    change 8=(14+3/10)%10+(3+(14+(10+(y+c)/10)/10)/10)%10 at h1
    change 8=(10+(14+3/10)/10)%10+(14+(10+(y+c)/10)/10)%10 at h2
    change 9=(y+(10+(14+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 11 y c [10,8,8,9] he
    change 8=(14+3/10)%10+(3+(14+(11+(y+c)/10)/10)/10)%10 at h1
    change 8=(11+(14+3/10)/10)%10+(14+(11+(y+c)/10)/10)%10 at h2
    change 9=(y+(11+(14+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 12 y c [10,8,8,9] he
    change 8=(14+3/10)%10+(3+(14+(12+(y+c)/10)/10)/10)%10 at h1
    change 8=(12+(14+3/10)/10)%10+(14+(12+(y+c)/10)/10)%10 at h2
    change 9=(y+(12+(14+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    have hys : y=6 ∨ y=15 := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inl rfl,hys⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 13 y c [10,8,8,9] he
    change 8=(14+3/10)%10+(3+(14+(13+(y+c)/10)/10)/10)%10 at h1
    change 8=(13+(14+3/10)/10)%10+(14+(13+(y+c)/10)/10)%10 at h2
    change 9=(y+(13+(14+3/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 9 y c [10,8,8,9] he
    change 8=(0+12/10)%10+(12+(0+(9+(y+c)/10)/10)/10)%10 at h1
    change 8=(9+(0+12/10)/10)%10+(0+(9+(y+c)/10)/10)%10 at h2
    change 9=(y+(9+(0+12/10)/10)/10)%10+(9+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 18 y c [10,8,8,9] he
    change 8=(0+12/10)%10+(12+(0+(18+(y+c)/10)/10)/10)%10 at h1
    change 8=(18+(0+12/10)/10)%10+(0+(18+(y+c)/10)/10)%10 at h2
    change 9=(y+(18+(0+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 1 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 8=(1+(3+12/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 9=(y+(1+(3+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 2 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 8=(2+(3+12/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 9=(y+(2+(3+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 3 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 8=(3+(3+12/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 9=(y+(3+(3+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 10 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 8=(10+(3+12/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 9=(y+(10+(3+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 11 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 8=(11+(3+12/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 9=(y+(11+(3+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 12 y c [10,8,8,9] he
    change 8=(3+12/10)%10+(12+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 8=(12+(3+12/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 9=(y+(12+(3+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 1 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 8=(1+(5+12/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 9=(y+(1+(5+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 2 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(2+(y+c)/10)/10)/10)%10 at h1
    change 8=(2+(5+12/10)/10)%10+(5+(2+(y+c)/10)/10)%10 at h2
    change 9=(y+(2+(5+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 3 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(3+(y+c)/10)/10)/10)%10 at h1
    change 8=(3+(5+12/10)/10)%10+(5+(3+(y+c)/10)/10)%10 at h2
    change 9=(y+(3+(5+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    have hys : y=6 ∨ y=15 := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inr (Or.inl rfl),hys⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 4 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(4+(y+c)/10)/10)/10)%10 at h1
    change 8=(4+(5+12/10)/10)%10+(5+(4+(y+c)/10)/10)%10 at h2
    change 9=(y+(4+(5+12/10)/10)/10)%10+(4+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 10 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(10+(y+c)/10)/10)/10)%10 at h1
    change 8=(10+(5+12/10)/10)%10+(5+(10+(y+c)/10)/10)%10 at h2
    change 9=(y+(10+(5+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 11 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(11+(y+c)/10)/10)/10)%10 at h1
    change 8=(11+(5+12/10)/10)%10+(5+(11+(y+c)/10)/10)%10 at h2
    change 9=(y+(11+(5+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 12 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(12+(y+c)/10)/10)/10)%10 at h1
    change 8=(12+(5+12/10)/10)%10+(5+(12+(y+c)/10)/10)%10 at h2
    change 9=(y+(12+(5+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    have hys : y=6 ∨ y=15 := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inr (Or.inr rfl),hys⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 13 y c [10,8,8,9] he
    change 8=(5+12/10)%10+(12+(5+(13+(y+c)/10)/10)/10)%10 at h1
    change 8=(13+(5+12/10)/10)%10+(5+(13+(y+c)/10)/10)%10 at h2
    change 9=(y+(13+(5+12/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 9 18 y c [10,8,8,9] he
    change 8=(9+12/10)%10+(12+(9+(18+(y+c)/10)/10)/10)%10 at h1
    change 8=(18+(9+12/10)/10)%10+(9+(18+(y+c)/10)/10)%10 at h2
    change 9=(y+(18+(9+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega

/-- A closed partial-edge example explains why the middle branch cannot
be discarded from the necessary prefix relation. This is not a capsB witness. -/
theorem phase48_third_branch_example :
    [7,12,5,3]∈terminalDomain 48 ∧
      partialEdgeB 48 [7,12,5,3,6] [10,8,8,9] 0=true := by
  decide +kernel


/- Exact private coordinates47five copy credited to Terminal48BackFinitefe6cbd5a. -/
private theorem coordinates47five (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 47 [13,a,z,x,y] dst c = true) :
    dst.getD 1 0=(a+1)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 47 [13,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- The locally valid third48 branch has this unique actual47 predecessor. -/
theorem phase47_third_branch_predecessor (q : List Nat) (y c : Nat)
    (hq : q∈terminalDomain 47) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 47 (q++[y]) [7,12,5,3,6] c=true) :
    q=[13,5,12,11] ∧ y=2 ∧ c=1 := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 10 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(1+(10+(y+c)/10)/10)/10)%10 at h1
    change 5=(1+(1+1)/10)%10+(1+(10+(y+c)/10)/10)%10 at h2
    change 3=(10+(1+(1+1)/10)/10)%10+(10+(y+c)/10)%10 at h3
    change 6=(y+(10+(1+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 11 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(1+(11+(y+c)/10)/10)/10)%10 at h1
    change 5=(1+(1+1)/10)%10+(1+(11+(y+c)/10)/10)%10 at h2
    change 3=(11+(1+(1+1)/10)/10)%10+(11+(y+c)/10)%10 at h3
    change 6=(y+(11+(1+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 15 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(1+(15+(y+c)/10)/10)/10)%10 at h1
    change 5=(1+(1+1)/10)%10+(1+(15+(y+c)/10)/10)%10 at h2
    change 3=(15+(1+(1+1)/10)/10)%10+(15+(y+c)/10)%10 at h3
    change 6=(y+(15+(1+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 1 16 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(1+(16+(y+c)/10)/10)/10)%10 at h1
    change 5=(1+(1+1)/10)%10+(1+(16+(y+c)/10)/10)%10 at h2
    change 3=(16+(1+(1+1)/10)/10)%10+(16+(y+c)/10)%10 at h3
    change 6=(y+(16+(1+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 2 10 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(2+(10+(y+c)/10)/10)/10)%10 at h1
    change 5=(2+(1+1)/10)%10+(2+(10+(y+c)/10)/10)%10 at h2
    change 3=(10+(2+(1+1)/10)/10)%10+(10+(y+c)/10)%10 at h3
    change 6=(y+(10+(2+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 6 5 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(6+(5+(y+c)/10)/10)/10)%10 at h1
    change 5=(6+(1+1)/10)%10+(6+(5+(y+c)/10)/10)%10 at h2
    change 3=(5+(6+(1+1)/10)/10)%10+(5+(y+c)/10)%10 at h3
    change 6=(y+(5+(6+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 6 6 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(6+(6+(y+c)/10)/10)/10)%10 at h1
    change 5=(6+(1+1)/10)%10+(6+(6+(y+c)/10)/10)%10 at h2
    change 3=(6+(6+(1+1)/10)/10)%10+(6+(y+c)/10)%10 at h3
    change 6=(y+(6+(6+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 7 5 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(7+(5+(y+c)/10)/10)/10)%10 at h1
    change 5=(7+(1+1)/10)%10+(7+(5+(y+c)/10)/10)%10 at h2
    change 3=(5+(7+(1+1)/10)/10)%10+(5+(y+c)/10)%10 at h3
    change 6=(y+(5+(7+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 1 7 6 y c [7,12,5,3,6] he
    change 12=(1+1)%10+(1+(7+(6+(y+c)/10)/10)/10)%10 at h1
    change 5=(7+(1+1)/10)%10+(7+(6+(y+c)/10)/10)%10 at h2
    change 3=(6+(7+(1+1)/10)/10)%10+(6+(y+c)/10)%10 at h3
    change 6=(y+(6+(7+(1+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 4 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(10+(4+(y+c)/10)/10)/10)%10 at h1
    change 5=(10+(5+1)/10)%10+(10+(4+(y+c)/10)/10)%10 at h2
    change 3=(4+(10+(5+1)/10)/10)%10+(4+(y+c)/10)%10 at h3
    change 6=(y+(4+(10+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 8 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(10+(8+(y+c)/10)/10)/10)%10 at h1
    change 5=(10+(5+1)/10)%10+(10+(8+(y+c)/10)/10)%10 at h2
    change 3=(8+(10+(5+1)/10)/10)%10+(8+(y+c)/10)%10 at h3
    change 6=(y+(8+(10+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 10 9 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(10+(9+(y+c)/10)/10)/10)%10 at h1
    change 5=(10+(5+1)/10)%10+(10+(9+(y+c)/10)/10)%10 at h2
    change 3=(9+(10+(5+1)/10)/10)%10+(9+(y+c)/10)%10 at h3
    change 6=(y+(9+(10+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 10 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(11+(10+(y+c)/10)/10)/10)%10 at h1
    change 5=(11+(5+1)/10)%10+(11+(10+(y+c)/10)/10)%10 at h2
    change 3=(10+(11+(5+1)/10)/10)%10+(10+(y+c)/10)%10 at h3
    change 6=(y+(10+(11+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 11 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(11+(11+(y+c)/10)/10)/10)%10 at h1
    change 5=(11+(5+1)/10)%10+(11+(11+(y+c)/10)/10)%10 at h2
    change 3=(11+(11+(5+1)/10)/10)%10+(11+(y+c)/10)%10 at h3
    change 6=(y+(11+(11+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 14 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(11+(14+(y+c)/10)/10)/10)%10 at h1
    change 5=(11+(5+1)/10)%10+(11+(14+(y+c)/10)/10)%10 at h2
    change 3=(14+(11+(5+1)/10)/10)%10+(14+(y+c)/10)%10 at h3
    change 6=(y+(14+(11+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 11 15 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(11+(15+(y+c)/10)/10)/10)%10 at h1
    change 5=(11+(5+1)/10)%10+(11+(15+(y+c)/10)/10)%10 at h2
    change 3=(15+(11+(5+1)/10)/10)%10+(15+(y+c)/10)%10 at h3
    change 6=(y+(15+(11+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 10 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(12+(10+(y+c)/10)/10)/10)%10 at h1
    change 5=(12+(5+1)/10)%10+(12+(10+(y+c)/10)/10)%10 at h2
    change 3=(10+(12+(5+1)/10)/10)%10+(10+(y+c)/10)%10 at h3
    change 6=(y+(10+(12+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 11 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(12+(11+(y+c)/10)/10)/10)%10 at h1
    change 5=(12+(5+1)/10)%10+(12+(11+(y+c)/10)/10)%10 at h2
    change 3=(11+(12+(5+1)/10)/10)%10+(11+(y+c)/10)%10 at h3
    change 6=(y+(11+(12+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    have hy2 : y=2 := by omega
    have hc1 : c=1 := by omega
    exact ⟨rfl,hy2,hc1⟩
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 14 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(12+(14+(y+c)/10)/10)/10)%10 at h1
    change 5=(12+(5+1)/10)%10+(12+(14+(y+c)/10)/10)%10 at h2
    change 3=(14+(12+(5+1)/10)/10)%10+(14+(y+c)/10)%10 at h3
    change 6=(y+(14+(12+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 15 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(12+(15+(y+c)/10)/10)/10)%10 at h1
    change 5=(12+(5+1)/10)%10+(12+(15+(y+c)/10)/10)%10 at h2
    change 3=(15+(12+(5+1)/10)/10)%10+(15+(y+c)/10)%10 at h3
    change 6=(y+(15+(12+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 12 16 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(12+(16+(y+c)/10)/10)/10)%10 at h1
    change 5=(12+(5+1)/10)%10+(12+(16+(y+c)/10)/10)%10 at h2
    change 3=(16+(12+(5+1)/10)/10)%10+(16+(y+c)/10)%10 at h3
    change 6=(y+(16+(12+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates47five 5 14 18 y c [7,12,5,3,6] he
    change 12=(5+1)%10+(5+(14+(18+(y+c)/10)/10)/10)%10 at h1
    change 5=(14+(5+1)/10)%10+(14+(18+(y+c)/10)/10)%10 at h2
    change 3=(18+(14+(5+1)/10)/10)%10+(18+(y+c)/10)%10 at h3
    change 6=(y+(18+(14+(5+1)/10)/10)/10)%10+(y+c)%10 at h4
    exfalso
    omega

#print axioms phase51_c13_predecessor
#print axioms phase49_c13_predecessor
#print axioms phase48_c13_predecessor
#print axioms phase48_third_branch_example
#print axioms phase47_third_branch_predecessor
end W20ScalarT240.Terminal53C13Back
