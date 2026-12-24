import P196.W20ScalarT240.Terminal53Finite

/-!
Original48-to49 four1 obstruction: symbolic cases over the EXISTING31
terminal-domain rows, with later coefficients and inlets left symbolic.
Moving-output and coordinate adapters are credited to FourteenBackFinite,
C13BackFinite, and C13BoundaryFinite. No domain census is recomputed.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal49OneBack
open ExceptionalPrefix PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem coordinates48 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [7,a,z,x,y] dst c = true) :
    dst.getD 1 0 = (z+a/10)%10+(a+(z+(x+(y+c)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (x+(z+a/10)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0 = (y+(x+(z+a/10)/10)/10)%10+(x+(y+c)/10)%10 := by
  have hout := moving_output 48 [7,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem fifth_coordinate48 (a z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [7,a,z,x,y,w] dst c=true) :
    dst.getD 4 0 =
      (w+(y+(x+(z+a/10)/10)/10)/10)%10+(y+(w+c)/10)%10 := by
  have hout := moving_output 48 [7,a,z,x,y,w] dst c (by decide) he
  rw [←hout]
  rfl

/-- Only four existing source four-prefixes can lead to target49 four1.
A source fifth9 necessarily uses the SAME depth-five inlet1. -/
theorem phase48_four_one_predecessor (q : List Nat) (y c : Nat)
    (hq : q∈terminalDomain 48) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 48 (q++[y]) [10,8,6,1] c=true) :
    (q=[7,3,5,1] ∨ q=[7,12,5,1] ∨
      q=[7,3,14,10] ∨ q=[7,12,5,10]) ∧
      (y=0 ∨ (y=9 ∧ c=1)) := by
  have hin : (y+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 1 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 6=(1+(3+3/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 1=(y+(1+(3+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 2 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 6=(2+(3+3/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 1=(y+(2+(3+3/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 3 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 6=(3+(3+3/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 1=(y+(3+(3+3/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 10 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 6=(10+(3+3/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 1=(y+(10+(3+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 11 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 6=(11+(3+3/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 1=(y+(11+(3+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 3 12 y c [10,8,6,1] he
    change 8=(3+3/10)%10+(3+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 6=(12+(3+3/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 1=(y+(12+(3+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 5 1 y c [10,8,6,1] he
    change 8=(5+3/10)%10+(3+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 6=(1+(5+3/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 1=(y+(1+(5+3/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    have hyc : y=0 ∨ (y=9 ∧ c=1) := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inl rfl,hyc⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 10 y c [10,8,6,1] he
    change 8=(12+3/10)%10+(3+(12+(10+(y+c)/10)/10)/10)%10 at h1
    change 6=(10+(12+3/10)/10)%10+(12+(10+(y+c)/10)/10)%10 at h2
    change 1=(y+(10+(12+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 11 y c [10,8,6,1] he
    change 8=(12+3/10)%10+(3+(12+(11+(y+c)/10)/10)/10)%10 at h1
    change 6=(11+(12+3/10)/10)%10+(12+(11+(y+c)/10)/10)%10 at h2
    change 1=(y+(11+(12+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 12 12 y c [10,8,6,1] he
    change 8=(12+3/10)%10+(3+(12+(12+(y+c)/10)/10)/10)%10 at h1
    change 6=(12+(12+3/10)/10)%10+(12+(12+(y+c)/10)/10)%10 at h2
    change 1=(y+(12+(12+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 10 y c [10,8,6,1] he
    change 8=(14+3/10)%10+(3+(14+(10+(y+c)/10)/10)/10)%10 at h1
    change 6=(10+(14+3/10)/10)%10+(14+(10+(y+c)/10)/10)%10 at h2
    change 1=(y+(10+(14+3/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    have hyc : y=0 ∨ (y=9 ∧ c=1) := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inr (Or.inr (Or.inl rfl)),hyc⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 11 y c [10,8,6,1] he
    change 8=(14+3/10)%10+(3+(14+(11+(y+c)/10)/10)/10)%10 at h1
    change 6=(11+(14+3/10)/10)%10+(14+(11+(y+c)/10)/10)%10 at h2
    change 1=(y+(11+(14+3/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 12 y c [10,8,6,1] he
    change 8=(14+3/10)%10+(3+(14+(12+(y+c)/10)/10)/10)%10 at h1
    change 6=(12+(14+3/10)/10)%10+(14+(12+(y+c)/10)/10)%10 at h2
    change 1=(y+(12+(14+3/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 3 14 13 y c [10,8,6,1] he
    change 8=(14+3/10)%10+(3+(14+(13+(y+c)/10)/10)/10)%10 at h1
    change 6=(13+(14+3/10)/10)%10+(14+(13+(y+c)/10)/10)%10 at h2
    change 1=(y+(13+(14+3/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 9 y c [10,8,6,1] he
    change 8=(0+12/10)%10+(12+(0+(9+(y+c)/10)/10)/10)%10 at h1
    change 6=(9+(0+12/10)/10)%10+(0+(9+(y+c)/10)/10)%10 at h2
    change 1=(y+(9+(0+12/10)/10)/10)%10+(9+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 0 18 y c [10,8,6,1] he
    change 8=(0+12/10)%10+(12+(0+(18+(y+c)/10)/10)/10)%10 at h1
    change 6=(18+(0+12/10)/10)%10+(0+(18+(y+c)/10)/10)%10 at h2
    change 1=(y+(18+(0+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 1 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(1+(y+c)/10)/10)/10)%10 at h1
    change 6=(1+(3+12/10)/10)%10+(3+(1+(y+c)/10)/10)%10 at h2
    change 1=(y+(1+(3+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 2 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(2+(y+c)/10)/10)/10)%10 at h1
    change 6=(2+(3+12/10)/10)%10+(3+(2+(y+c)/10)/10)%10 at h2
    change 1=(y+(2+(3+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 3 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(3+(y+c)/10)/10)/10)%10 at h1
    change 6=(3+(3+12/10)/10)%10+(3+(3+(y+c)/10)/10)%10 at h2
    change 1=(y+(3+(3+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 10 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(10+(y+c)/10)/10)/10)%10 at h1
    change 6=(10+(3+12/10)/10)%10+(3+(10+(y+c)/10)/10)%10 at h2
    change 1=(y+(10+(3+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 11 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(11+(y+c)/10)/10)/10)%10 at h1
    change 6=(11+(3+12/10)/10)%10+(3+(11+(y+c)/10)/10)%10 at h2
    change 1=(y+(11+(3+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 3 12 y c [10,8,6,1] he
    change 8=(3+12/10)%10+(12+(3+(12+(y+c)/10)/10)/10)%10 at h1
    change 6=(12+(3+12/10)/10)%10+(3+(12+(y+c)/10)/10)%10 at h2
    change 1=(y+(12+(3+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 1 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(1+(y+c)/10)/10)/10)%10 at h1
    change 6=(1+(5+12/10)/10)%10+(5+(1+(y+c)/10)/10)%10 at h2
    change 1=(y+(1+(5+12/10)/10)/10)%10+(1+(y+c)/10)%10 at h3
    have hyc : y=0 ∨ (y=9 ∧ c=1) := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inr (Or.inl rfl),hyc⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 2 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(2+(y+c)/10)/10)/10)%10 at h1
    change 6=(2+(5+12/10)/10)%10+(5+(2+(y+c)/10)/10)%10 at h2
    change 1=(y+(2+(5+12/10)/10)/10)%10+(2+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 3 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(3+(y+c)/10)/10)/10)%10 at h1
    change 6=(3+(5+12/10)/10)%10+(5+(3+(y+c)/10)/10)%10 at h2
    change 1=(y+(3+(5+12/10)/10)/10)%10+(3+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 4 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(4+(y+c)/10)/10)/10)%10 at h1
    change 6=(4+(5+12/10)/10)%10+(5+(4+(y+c)/10)/10)%10 at h2
    change 1=(y+(4+(5+12/10)/10)/10)%10+(4+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 10 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(10+(y+c)/10)/10)/10)%10 at h1
    change 6=(10+(5+12/10)/10)%10+(5+(10+(y+c)/10)/10)%10 at h2
    change 1=(y+(10+(5+12/10)/10)/10)%10+(10+(y+c)/10)%10 at h3
    have hyc : y=0 ∨ (y=9 ∧ c=1) := by
      have hbit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
      rcases hbit with hbit | hbit <;> simp [hbit] at h3 <;> omega
    exact ⟨Or.inr (Or.inr (Or.inr rfl)),hyc⟩
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 11 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(11+(y+c)/10)/10)/10)%10 at h1
    change 6=(11+(5+12/10)/10)%10+(5+(11+(y+c)/10)/10)%10 at h2
    change 1=(y+(11+(5+12/10)/10)/10)%10+(11+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 12 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(12+(y+c)/10)/10)/10)%10 at h1
    change 6=(12+(5+12/10)/10)%10+(5+(12+(y+c)/10)/10)%10 at h2
    change 1=(y+(12+(5+12/10)/10)/10)%10+(12+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 5 13 y c [10,8,6,1] he
    change 8=(5+12/10)%10+(12+(5+(13+(y+c)/10)/10)/10)%10 at h1
    change 6=(13+(5+12/10)/10)%10+(5+(13+(y+c)/10)/10)%10 at h2
    change 1=(y+(13+(5+12/10)/10)/10)%10+(13+(y+c)/10)%10 at h3
    exfalso
    omega
  · obtain ⟨h1,h2,h3⟩ := coordinates48 12 9 18 y c [10,8,6,1] he
    change 8=(9+12/10)%10+(12+(9+(18+(y+c)/10)/10)/10)%10 at h1
    change 6=(18+(9+12/10)/10)%10+(9+(18+(y+c)/10)/10)%10 at h2
    change 1=(y+(18+(9+12/10)/10)/10)%10+(18+(y+c)/10)%10 at h3
    exfalso
    omega

/-- A target fifth at least10 forces source fifth0, sixth9, and SAME
depth-six inlet1. In particular the target fifth is exactly10. -/
theorem phase48_large_fifth_forcing (q dst : List Nat) (y w c : Nat)
    (hq : q=[7,3,5,1] ∨ q=[7,12,5,1] ∨
      q=[7,3,14,10] ∨ q=[7,12,5,10])
    (hyc : y=0 ∨ (y=9 ∧ (w+c)/10=1))
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 48 (q++[y,w]) dst c=true)
    (hlarge : 10≤dst.getD 4 0) :
    y=0 ∧ w=9 ∧ c=1 ∧ dst.getD 4 0=10 := by
  have hin : (w+c)/10≤1 := by omega
  rcases hq with rfl | rfl | rfl | rfl
  · rcases hyc with rfl | ⟨rfl,hcarry⟩
    · have e := fifth_coordinate48 3 5 1 0 w c dst he
      have hw9 : w=9 := by omega
      have hc1 : c=1 := by omega
      have hd10 : dst.getD 4 0=10 := by omega
      exact ⟨rfl,hw9,hc1,hd10⟩
    · have e := fifth_coordinate48 3 5 1 9 w c dst he
      exfalso
      omega
  · rcases hyc with rfl | ⟨rfl,hcarry⟩
    · have e := fifth_coordinate48 12 5 1 0 w c dst he
      have hw9 : w=9 := by omega
      have hc1 : c=1 := by omega
      have hd10 : dst.getD 4 0=10 := by omega
      exact ⟨rfl,hw9,hc1,hd10⟩
    · have e := fifth_coordinate48 12 5 1 9 w c dst he
      exfalso
      omega
  · rcases hyc with rfl | ⟨rfl,hcarry⟩
    · have e := fifth_coordinate48 3 14 10 0 w c dst he
      have hw9 : w=9 := by omega
      have hc1 : c=1 := by omega
      have hd10 : dst.getD 4 0=10 := by omega
      exact ⟨rfl,hw9,hc1,hd10⟩
    · have e := fifth_coordinate48 3 14 10 9 w c dst he
      exfalso
      omega
  · rcases hyc with rfl | ⟨rfl,hcarry⟩
    · have e := fifth_coordinate48 12 5 10 0 w c dst he
      have hw9 : w=9 := by omega
      have hc1 : c=1 := by omega
      have hd10 : dst.getD 4 0=10 := by omega
      exact ⟨rfl,hw9,hc1,hd10⟩
    · have e := fifth_coordinate48 12 5 10 9 w c dst he
      exfalso
      omega

#print axioms phase48_four_one_predecessor
#print axioms phase48_large_fifth_forcing
end W20ScalarT240.Terminal49OneBack
