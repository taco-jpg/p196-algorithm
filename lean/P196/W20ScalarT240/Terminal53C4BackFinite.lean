import P196.W20ScalarT240.Terminal53Finite

/-!
Symbolic backward restrictions for source52 prefix[13,17,11,4].
Existing domain tables are unchanged; suffix coefficients/inlets are symbolic.
No forward fourth-domain theorem is assumed.
stationary_output and coordinates50 are exact private copies credited to
Terminal53FourteenBackFinite (9fa7ff96); coordinates51 is copied from
Terminal53TwelveBackFinite (c43294d9). These adapters are implementation reuse.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C4Back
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


private theorem coordinates49 (a z x y c : Nat) (dst : List Nat)
    (he : partialEdgeB 49 [10,a,z,x,y] dst c=true) :
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+(y+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+(y+c)/10)%10 ∧
    dst.getD 4 0=(y+(x+(z+(a+1)/10)/10)/10)%10+(y+c)%10 := by
  have hout := stationary_output 49 [10,a,z,x,y] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

/-- Source52 fifth8/17/18 forces phase51 fifth13 or18. -/
theorem phase51_c4_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q∈terminalDomain 51) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 51 (q++[x,y]) dst c=true)
    (h1 : dst.getD 1 0=17) (h2 : dst.getD 2 0=11)
    (h3 : dst.getD 3 0=4)
    (h4 : dst.getD 4 0=8 ∨ dst.getD 4 0=17 ∨ dst.getD 4 0=18) :
    q=[6,8,15] ∧ x=11 ∧ (y=13 ∨ y=18) := by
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
    have hx11 : x=11 := by omega
    have hys : y=13 ∨ y=18 := by omega
    exact ⟨rfl,hx11,hys⟩
  · obtain ⟨e1,e2,e3,e4⟩ := coordinates51 8 17 x y c dst he
    exfalso
    omega

/-- The same preceding50 edge rejects fifth18 and fixes the remaining
source alternatives, including the original depth-five inlet when needed. -/
theorem phase50_c4_predecessor (q dst : List Nat) (x y c : Nat)
    (hq : q∈terminalDomain 50) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 50 (q++[x,y]) dst c=true)
    (h2 : dst.getD 2 0=15) (h3 : dst.getD 3 0=11)
    (h4 : dst.getD 4 0=13 ∨ dst.getD 4 0=18) :
    q=[0,17,16] ∧
      ((x=4 ∧ ((y=9 ∧ c=0) ∨ y=18)) ∨ (x=13 ∧ y=18)) := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e2,e3,e4⟩ := coordinates50 8 9 x y c dst he
    exfalso
    omega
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
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    have hxs : x=4 ∨ x=13 := by
      have hnear_bits : (x+(y+c)/10)/10=0 ∨
          (x+(y+c)/10)/10=1 := by omega
      have hout : (x+1)%10+(16+(x+(y+c)/10)/10)%10=11 :=
        e3.symm.trans h3
      rcases hnear_bits with hn | hn <;> rw [hn] at hout <;> omega
    rcases hxs with rfl | rfl
    · have hyc : (y=9 ∧ c=0) ∨ y=18 := by
        have hout := h4
        rw [e4] at hout
        rcases hbits with hb | hb <;> simp [hb] at hout <;> omega
      exact ⟨rfl,Or.inl ⟨rfl,hyc⟩⟩
    · have hy18 : y=18 := by
        have hout := h4
        rw [e4] at hout
        rcases hbits with hb | hb <;> simp [hb] at hout <;> omega
      exact ⟨rfl,Or.inr ⟨rfl,hy18⟩⟩
  · obtain ⟨e2,e3,e4⟩ := coordinates50 17 18 x y c dst he
    exfalso
    omega

/-- Original49 cannot produce target[0,17,16,13,18].
The target fourth forces actual source H49(4)=1, while the fifth18
forces the incompatible zero high carry at that same depth. -/
theorem phase49_thirteen_eighteen_impossible
    (q dst : List Nat) (x y c : Nat)
    (hq : q∈terminalDomain 49) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 49 (q++[x,y]) dst c=true)
    (h2 : dst.getD 2 0=16) (h3 : dst.getD 3 0=13)
    (h4 : dst.getD 4 0=18) : False := by
  have hin : (y+c)/10≤1 := by omega
  have hnear : (x+(y+c)/10)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e2,e3,e4⟩ := coordinates49 3 9 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 4 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 5 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 6 6 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 6 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 7 x y c dst he
    omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 8 x y c dst he
    rw [h2] at e2
    rw [h3] at e3
    rw [h4] at e4
    have hn0 : (x+(y+c)/10)/10=0 := by
      have hnear_bits : (x+(y+c)/10)/10=0 ∨
          (x+(y+c)/10)/10=1 := by omega
      rcases hnear_bits with hn | hn <;> simp [hn] at e2 <;> omega
    have hlow : x/10=0 := by omega
    have hbits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hbits with hb | hb <;> simp [hb, hlow] at e3 e4 <;> omega
  · obtain ⟨e2,e3,e4⟩ := coordinates49 8 9 x y c dst he
    omega

#print axioms phase51_c4_predecessor
#print axioms phase50_c4_predecessor
#print axioms phase49_thirteen_eighteen_impossible
end W20ScalarT240.Terminal53C4Back
