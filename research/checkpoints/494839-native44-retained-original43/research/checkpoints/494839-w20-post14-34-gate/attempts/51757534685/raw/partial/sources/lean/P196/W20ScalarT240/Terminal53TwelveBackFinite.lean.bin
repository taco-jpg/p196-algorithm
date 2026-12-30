import P196.W20ScalarT240.Terminal53SixFourthRefinement

/-!
Symbolic backward implications for actual target53 third6/fourth12.
Existing phase50/51 domains and the min12 theorem are reused unchanged.
No forward lower bound, new state census, or full-cap witness is assumed.

stationary_output and coordinates50 are copied from source-reviewed
Terminal53FourteenBackFinite (9fa7ff96), with no new-result credit.
edge_last_two is copied unchanged from Terminal53SixFourthRefinement
(3c76f800), which credits Terminal53SixFourthFinite (ca2e42e3).
SOURCE ONLY: canonical compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53TwelveBack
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


private theorem coordinates51 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 51 [6,a,z,x,y] dst c = true) :
    dst.getD 1 0 = a%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (z+a/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 51 [6,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem coordinates50 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 50 [0,a,z,x,y] dst c = true) :
    dst.getD 2 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 3 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 4 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := stationary_output 50 [0,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩


private theorem edge_last_two (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 52 [13,a,z,x,y] dst c = true) :
    dst.getD 2 0 =
      (x + (z + (a+1)/10)/10)%10 +
        (z + (x + (y+c)/10)/10)%10 ∧
    dst.getD 3 0 =
      (y + (x + (z + (a+1)/10)/10)/10)%10 +
        (x + (y+c)/10)%10 := by
  have ha : advance 52 = 1 := by decide
  simp only [partialEdgeB, ha, if_pos, Bool.and_eq_true,
    decide_eq_true_eq] at he
  have hout : (partialRaw 52 [13,a,z,x,y] c).drop 1 = dst := he.2.2
  constructor <;> rw [← hout] <;> rfl

/-- Three candidate four-prefixes at52 have only these earlier51 branches.
The actual preceding50 edge will reject both alternatives. -/
theorem phase51_bad_four_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 51) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 51 (q++[x,y]) dst c = true)
    (hbad :
      (dst.getD 1 0=8 ∧ dst.getD 2 0=11 ∧
        (dst.getD 3 0=4 ∨ dst.getD 3 0=13)) ∨
      (dst.getD 1 0=17 ∧ dst.getD 2 0=2 ∧ dst.getD 3 0=4)) :
    (q=[6,4,5] ∧ (x=12 ∨ x=16)) ∨ (q=[6,8,11] ∧ x=1) := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 4 3 x y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 4 5 x y c dst he
    have hxs : x=12 ∨ x=16 := by omega
    exact Or.inl ⟨rfl,hxs⟩
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 4 7 x y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 8 11 x y c dst he
    have hx1 : x=1 := by omega
    exact Or.inr ⟨rfl,hx1⟩
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 8 13 x y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 8 15 x y c dst he
    exfalso
    omega
  · obtain ⟨h1,h2,h3,h4⟩ := coordinates51 8 17 x y c dst he
    exfalso
    omega

/-- The actual clock-one50 edge cannot produce either earlier branch. -/
theorem phase50_bad_four_impossible (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 50) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 50 (q++[x,y]) dst c = true)
    (hbad :
      (dst.getD 2 0=5 ∧ (dst.getD 3 0=12 ∨ dst.getD 3 0=16)) ∨
      (dst.getD 2 0=11 ∧ dst.getD 3 0=1)) : False := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  have hnear_bits : (x+(y+c)/10)/10=0 ∨
      (x+(y+c)/10)/10=1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h2,h3,h4⟩ := coordinates50 8 9 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 9 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 10 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 13 12 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 12 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 14 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 16 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega
  · obtain ⟨h2,h3,h4⟩ := coordinates50 17 18 x y c dst he
    rcases hnear_bits with hn | hn <;>
      simp [hn] at h2 h3 hbad <;> omega

/-- For source52 prefix[13,17,11,13] and fifth8/17, the SAME51 inlet
is fixed together with its fifth coefficient. -/
theorem phase51_small_fifth_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 51) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 51 (q++[x,y]) dst c = true)
    (h1 : dst.getD 1 0=17) (h2 : dst.getD 2 0=11)
    (h3 : dst.getD 3 0=13) (h4 : dst.getD 4 0=8 ∨ dst.getD 4 0=17) :
    q=[6,8,15] ∧ x=16 ∧ ((y=3 ∧ c=1) ∨ (y=8 ∧ c=0)) := by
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
    have hx16 : x=16 := by omega
    have hlast : (y=3 ∧ c=1) ∨ (y=8 ∧ c=0) := by omega
    exact ⟨rfl,hx16,hlast⟩
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 17 x y c dst he
    exfalso
    omega

/-- The preceding50 edge forces a literal source nine and its high inlet0.
The target fifth is8, so the SAME51 inlet in the preceding theorem is0. -/
theorem phase50_small_fifth_source (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 50) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 50 (q++[x,y]) dst c = true)
    (h2 : dst.getD 2 0=15) (h3 : dst.getD 3 0=16)
    (h4 : dst.getD 4 0≤8) :
    q=[0,17,16] ∧ x=18 ∧ y=9 ∧ c=0 ∧ dst.getD 4 0=8 := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have hnear_bits : (x+(y+c)/10)/10=0 ∨
      (x+(y+c)/10)/10=1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e2,e3,e4⟩ := coordinates50 8 9 x y c dst he
    exfalso
    rcases hnear_bits with hn | hn <;>
      simp [hn] at e2 h2 <;> omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 13 9 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 13 10 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 13 12 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 17 12 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 17 14 x y c dst he
    exfalso
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates50 17 16 x y c dst he
    have hx18 : x=18 := by
      rcases hnear_bits with hn | hn <;>
        simp [hn] at e3 h3 <;> omega
    rw [hx18] at e4
    change dst.getD 4 0=(y+1)%10+(18+(y+c)/10)%10 at e4
    have hy9 : y=9 := by
      rcases hbits with hb | hb <;> simp [hb] at e4 h4 <;> omega
    have hc0 : c=0 := by
      rcases hbits with hb | hb <;> simp [hb] at e4 h4 <;> omega
    have h48 : dst.getD 4 0=8 := by
      simpa [hy9,hc0] using e4
    exact ⟨rfl,hx18,hy9,hc0,h48⟩
  · obtain ⟨e2,e3,e4⟩ := coordinates50 17 18 x y c dst he
    exfalso
    rcases hnear_bits with hn | hn <;>
      simp [hn] at e2 h2 <;> omega

/-- Exact target fourth12 fixes the preceding fifth to8 or17.
The existing min12 theorem's lower bound comes only from explicit equality12. -/
theorem fifth_of_twelve (q dst : List Nat) (x y c : Nat)
    (hq : q ∈ terminalDomain 52) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 52 (q++[x,y]) dst c = true)
    (h6 : dst.getD 2 0=6) (h12 : dst.getD 3 0=12) :
    y=8 ∨ y=17 := by
  obtain ⟨hshape,hxy⟩ :=
    Terminal53SixFourthRefinement.source_of_six_fourth_ge_twelve
      q dst x y c hq hx hy hc he h6 (by omega)
  have hin : (y+c)/10≤1 := by omega
  rcases hshape with rfl | rfl | rfl
  · rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · obtain ⟨e2,e3⟩ := edge_last_two 8 11 4 y c dst he
      omega
    · obtain ⟨e2,e3⟩ := edge_last_two 8 11 13 y c dst he
      omega
  · rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · obtain ⟨e2,e3⟩ := edge_last_two 17 2 4 y c dst he
      omega
    · obtain ⟨e2,e3⟩ := edge_last_two 17 2 13 y c dst he
      omega
  · rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · obtain ⟨e2,e3⟩ := edge_last_two 17 11 4 y c dst he
      omega
    · obtain ⟨e2,e3⟩ := edge_last_two 17 11 13 y c dst he
      omega

#print axioms phase51_bad_four_predecessor
#print axioms phase50_bad_four_impossible
#print axioms phase51_small_fifth_predecessor
#print axioms phase50_small_fifth_source
#print axioms fifth_of_twelve
end W20ScalarT240.Terminal53TwelveBack
