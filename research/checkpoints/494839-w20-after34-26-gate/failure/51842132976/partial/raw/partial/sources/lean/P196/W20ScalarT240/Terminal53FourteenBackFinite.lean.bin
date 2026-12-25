import P196.W20ScalarT240.Terminal53Finite

/-! Backward implications for the proposed actual-cap exclusion of fourth14
when third53 is6. Existing terminal domains are reused unchanged.
Unknown coefficients and actual suffix bits remain symbolic.
SOURCE ONLY: canonical compilation, replay, and axiom audit pending. -/
namespace W20ScalarT240.Terminal53FourteenBack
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
    dst.getD 2 0 = (z+a/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 51 [6,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem coordinates50 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 50 [0,a,z,x,y] dst c = true) :
    dst.getD 2 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 50 [0,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem coordinates49 (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 49 [10,a,z,x] dst c = true) :
    dst.getD 2 0 = (z+(a+1)/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0 = (x+(z+(a+1)/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 49 [10,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl⟩

private theorem coordinates48 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [7,a,z,x,y] dst c = true) :
    dst.getD 1 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 48 [7,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

/-- Three necessary phase51 branches for the equality14 source patterns.
The first two branches will be rejected by the actual preceding edge. -/
theorem phase51_branches (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 51) (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 51 (q ++ [x,y]) dst c = true)
    (hthird : dst.getD 2 0 = 11 ∨ dst.getD 2 0 = 2)
    (hfourth : dst.getD 3 0 = 4) (hfifth : dst.getD 4 0 = 9) :
    (q=[6,4,5] ∧ x=12) ∨ (q=[6,8,11] ∧ x=1) ∨
      (q=[6,8,15] ∧ x=11 ∧ y=14 ∧ c=0) := by
  have hin : (y+c)/10 ≤ 1 := by omega
  have hnear : (x+(y+c)/10)/10 ≤ 1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h2,h3,h4⟩ := coordinates51 4 3 x y c dst he
    exfalso
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates51 4 5 x y c dst he
    have hx12 : x=12 := by
      have hsecond : dst.getD 2 0=5+(5+(x+(y+c)/10)/10)%10 := h2
      have hnear1 : (x+(y+c)/10)/10=1 := by
        rcases hthird with ht | ht <;> rw [ht] at hsecond <;> omega
      have hfour : 4=x%10+(x+(y+c)/10)%10 := by
        simpa only [hfourth] using h3
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;>
        simp [hbit] at hnear1 hfour <;> omega
    exact Or.inl ⟨rfl,hx12⟩
  · obtain ⟨h2,h3,h4⟩ := coordinates51 4 7 x y c dst he
    exfalso
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates51 8 11 x y c dst he
    have hx1 : x=1 := by omega
    exact Or.inr (Or.inl ⟨rfl,hx1⟩)
  · obtain ⟨h2,h3,h4⟩ := coordinates51 8 13 x y c dst he
    exfalso
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates51 8 15 x y c dst he
    have hx11 : x=11 := by
      have hsecond : dst.getD 2 0=5+(15+(x+(y+c)/10)/10)%10 := h2
      have hnear1 : (x+(y+c)/10)/10=1 := by
        rcases hthird with ht | ht <;> rw [ht] at hsecond <;> omega
      have hfour : 4=(x+1)%10+(x+(y+c)/10)%10 := by
        simpa only [hfourth] using h3
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;>
        simp [hbit] at hnear1 hfour <;> omega
    have hy14 : y=14 := by omega
    have hc0 : c=0 := by omega
    exact Or.inr (Or.inr ⟨rfl,hx11,hy14,hc0⟩)
  · obtain ⟨h2,h3,h4⟩ := coordinates51 8 17 x y c dst he
    exfalso
    omega

/-- The preceding even edge rejects two branches and fixes the remaining
source prefix and its same omitted-suffix inlet. -/
theorem phase50_source (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 50) (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 50 (q ++ [x,y]) dst c = true)
    (hbranch :
      (dst.getD 2 0=5 ∧ dst.getD 3 0=12) ∨
      (dst.getD 2 0=11 ∧ dst.getD 3 0=1) ∨
      (dst.getD 2 0=15 ∧ dst.getD 3 0=11 ∧ dst.getD 4 0=14)) :
    q=[0,17,16] ∧ x=4 ∧ y=9 ∧ c=1 := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  have bits : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h2,h3,h4⟩ := coordinates50 8 9 x y c dst he
    have ht : dst.getD 2 0=17 ∨ dst.getD 2 0=18 := by
      rcases bits with hn | hn
      · left
        simpa only [hn] using h2
      · right
        simpa only [hn] using h2
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 9 x y c dst he
    have ht : dst.getD 2 0=3 ∨ dst.getD 2 0=4 := by
      rcases bits with hn | hn
      · left
        simpa only [hn] using h2
      · right
        simpa only [hn] using h2
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 10 x y c dst he
    have hn : (10+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=5 := by simpa only [hn] using h2
    have hlo : (x+1)%10<10 := Nat.mod_lt _ (by decide)
    have hhi : (10+(x+(y+c)/10)/10)%10≤1 := by omega
    change dst.getD 3 0=(x+1)%10+(10+(x+(y+c)/10)/10)%10 at h3
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 12 x y c dst he
    have hn : (12+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=7 := by simpa only [hn] using h2
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 12 x y c dst he
    have hn : (12+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=11 := by simpa only [hn] using h2
    have hhi : 2≤(12+(x+(y+c)/10)/10)%10 := by omega
    change dst.getD 3 0=(x+1)%10+(12+(x+(y+c)/10)/10)%10 at h3
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 14 x y c dst he
    have hn : (14+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=13 := by simpa only [hn] using h2
    omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 16 x y c dst he
    have hn : (16+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=15 := by simpa only [hn] using h2
    have ht3 : dst.getD 3 0=11 := by omega
    have ht4 : dst.getD 4 0=14 := by omega
    have hfour : 11=(x+1)%10+(16+(x+(y+c)/10)/10)%10 := by
      simpa only [ht3] using h3
    have choices : x=4 ∨ x=13 := by
      rcases bits with hn | hn <;> rw [hn] at hfour <;> omega
    rcases choices with rfl | rfl
    · have hf : 14=y%10+(4+(y+c)/10)%10 := by
        simpa only [ht4] using h4
      have fixed : y=9 ∧ c=1 := by
        have hb : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
        rcases hb with hb | hb <;> rw [hb] at hf <;> omega
      exact ⟨rfl,rfl,fixed.1,fixed.2⟩
    · have hlo : (y+1)%10<10 := Nat.mod_lt _ (by decide)
      have hhi : (13+(y+c)/10)%10≤4 := by omega
      change dst.getD 4 0=(y+1)%10+(13+(y+c)/10)%10 at h4
      omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 18 x y c dst he
    have hn : (18+(x+(y+c)/10)/10)/10=1 := by omega
    have ht : dst.getD 2 0=17 := by simpa only [hn] using h2
    omega

/-- The actual row49 prefix and depth4 high inlet are both fixed. -/
theorem phase49_source (q dst : List Nat) (x c : Nat)
    (hq : q ∈ terminalDomain 49) (hx : x ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 49 (q ++ [x]) dst c = true)
    (hthird : dst.getD 2 0=16) (hfourth : dst.getD 3 0=4) :
    q=[10,8,8] ∧ x=2 ∧ c=0 := by
  have hin : (x+c)/10 ≤ 1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h2,h3⟩ := coordinates49 3 9 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 6 4 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 6 5 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 6 6 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 8 6 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 8 7 x c dst he
    exfalso
    omega
  · obtain ⟨h2,h3⟩ := coordinates49 8 8 x c dst he
    have hx2 : x=2 := by omega
    have hc0 : c=0 := by omega
    exact ⟨rfl,hx2,hc0⟩
  · obtain ⟨h2,h3⟩ := coordinates49 8 9 x c dst he
    exfalso
    omega

/-- The moving48 edge forces a literal nine with the complementary
source carry. Both surviving earlier four-prefixes are retained. -/
theorem phase48_source (q : List Nat) (y c : Nat)
    (hq : q ∈ terminalDomain 48) (hy : y ≤ 18) (hc : c ≤ 1)
    (he : partialEdgeB 48 (q ++ [y]) [10,8,8,2] c = true) :
    (q=[7,3,14,12] ∨ q=[7,12,5,12]) ∧ y=9 ∧ c=0 := by
  have hin : (y+c)/10 ≤ 1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 1 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 8 = (1+(3+3/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 2 = (y+(1+(3+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 2 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 8 = (2+(3+3/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 2 = (y+(2+(3+3/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 3 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 8 = (3+(3+3/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 2 = (y+(3+(3+3/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 10 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 8 = (10+(3+3/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 2 = (y+(10+(3+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 11 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 8 = (11+(3+3/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 2 = (y+(11+(3+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 12 y c [10,8,8,2] he
    change 8 = (3+3/10)%10+(3+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 8 = (12+(3+3/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 2 = (y+(12+(3+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 5 1 y c [10,8,8,2] he
    change 8 = (5+3/10)%10+(3+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 8 = (1+(5+3/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 2 = (y+(1+(5+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 10 y c [10,8,8,2] he
    change 8 = (12+3/10)%10+(3+(12+(10+(y+c)/10)/10)/10)%10 at h1
    change 8 = (10+(12+3/10)/10)%10+(12+(10+(y+c)/10)/10)%10 at h2
    change 2 = (y+(10+(12+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 11 y c [10,8,8,2] he
    change 8 = (12+3/10)%10+(3+(12+(11+(y+c)/10)/10)/10)%10 at h1
    change 8 = (11+(12+3/10)/10)%10+(12+(11+(y+c)/10)/10)%10 at h2
    change 2 = (y+(11+(12+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 12 y c [10,8,8,2] he
    change 8 = (12+3/10)%10+(3+(12+(12+(y+c)/10)/10)/10)%10 at h1
    change 8 = (12+(12+3/10)/10)%10+(12+(12+(y+c)/10)/10)%10 at h2
    change 2 = (y+(12+(12+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 10 y c [10,8,8,2] he
    change 8 = (14+3/10)%10+(3+(14+(10+(y+c)/10)/10)/10)%10 at h1
    change 8 = (10+(14+3/10)/10)%10+(14+(10+(y+c)/10)/10)%10 at h2
    change 2 = (y+(10+(14+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 11 y c [10,8,8,2] he
    change 8 = (14+3/10)%10+(3+(14+(11+(y+c)/10)/10)/10)%10 at h1
    change 8 = (11+(14+3/10)/10)%10+(14+(11+(y+c)/10)/10)%10 at h2
    change 2 = (y+(11+(14+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 12 y c [10,8,8,2] he
    change 8 = (14+3/10)%10+(3+(14+(12+(y+c)/10)/10)/10)%10 at h1
    change 8 = (12+(14+3/10)/10)%10+(14+(12+(y+c)/10)/10)%10 at h2
    change 2 = (y+(12+(14+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    have hy9 : y=9 := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    have hc0 : c=0 := by omega
    exact ⟨Or.inl rfl,hy9,hc0⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 13 y c [10,8,8,2] he
    change 8 = (14+3/10)%10+(3+(14+(13+(y+c)/10)/10)/10)%10 at h1
    change 8 = (13+(14+3/10)/10)%10+(14+(13+(y+c)/10)/10)%10 at h2
    change 2 = (y+(13+(14+3/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 9 y c [10,8,8,2] he
    change 8 = (0+12/10)%10+(12+(0+(9+(y+c)/10)/10)/10)%10 at h1
    change 8 = (9+(0+12/10)/10)%10+(0+(9+(y+c)/10)/10)%10 at h2
    change 2 = (y+(9+(0+12/10)/10)/10)%10+(9+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 18 y c [10,8,8,2] he
    change 8 = (0+12/10)%10+(12+(0+(18+(y+c)/10)/10)/10)%10 at h1
    change 8 = (18+(0+12/10)/10)%10+(0+(18+(y+c)/10)/10)%10 at h2
    change 2 = (y+(18+(0+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 1 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 8 = (1+(3+12/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 2 = (y+(1+(3+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 2 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 8 = (2+(3+12/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 2 = (y+(2+(3+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 3 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 8 = (3+(3+12/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 2 = (y+(3+(3+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 10 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 8 = (10+(3+12/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 2 = (y+(10+(3+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 11 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 8 = (11+(3+12/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 2 = (y+(11+(3+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 12 y c [10,8,8,2] he
    change 8 = (3+12/10)%10+(12+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 8 = (12+(3+12/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 2 = (y+(12+(3+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 1 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 8 = (1+(5+12/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 2 = (y+(1+(5+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 2 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(2+(y+c)/10)/10)/10)%10 at h1
    change 8 = (2+(5+12/10)/10)%10+(5+(2+(y+c)/10)/10)%10 at h2
    change 2 = (y+(2+(5+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 3 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(3+(y+c)/10)/10)/10)%10 at h1
    change 8 = (3+(5+12/10)/10)%10+(5+(3+(y+c)/10)/10)%10 at h2
    change 2 = (y+(3+(5+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 4 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(4+(y+c)/10)/10)/10)%10 at h1
    change 8 = (4+(5+12/10)/10)%10+(5+(4+(y+c)/10)/10)%10 at h2
    change 2 = (y+(4+(5+12/10)/10)/10)%10+(4+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 10 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(10+(y+c)/10)/10)/10)%10 at h1
    change 8 = (10+(5+12/10)/10)%10+(5+(10+(y+c)/10)/10)%10 at h2
    change 2 = (y+(10+(5+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 11 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(11+(y+c)/10)/10)/10)%10 at h1
    change 8 = (11+(5+12/10)/10)%10+(5+(11+(y+c)/10)/10)%10 at h2
    change 2 = (y+(11+(5+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 12 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(12+(y+c)/10)/10)/10)%10 at h1
    change 8 = (12+(5+12/10)/10)%10+(5+(12+(y+c)/10)/10)%10 at h2
    change 2 = (y+(12+(5+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    have hy9 : y=9 := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    have hc0 : c=0 := by omega
    exact ⟨Or.inr rfl,hy9,hc0⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 13 y c [10,8,8,2] he
    change 8 = (5+12/10)%10+(12+(5+(13+(y+c)/10)/10)/10)%10 at h1
    change 8 = (13+(5+12/10)/10)%10+(5+(13+(y+c)/10)/10)%10 at h2
    change 2 = (y+(13+(5+12/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 9 18 y c [10,8,8,2] he
    change 8 = (9+12/10)%10+(12+(9+(18+(y+c)/10)/10)/10)%10 at h1
    change 8 = (18+(9+12/10)/10)%10+(9+(18+(y+c)/10)/10)%10 at h2
    change 2 = (y+(18+(9+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega

#print axioms phase51_branches
#print axioms phase50_source
#print axioms phase49_source
#print axioms phase48_source
end W20ScalarT240.Terminal53FourteenBack
