import P196.W20ScalarT240.Terminal53Finite

/-!
Complete local backward bridge for the remaining B13 phase52 prefix.
Existing terminal49/50/51 domains are reused in their exact original order.
The stationary_output helper is copied from Terminal48BackFinite fe6cbd5a,
with no new-result credit. All source inlets remain symbolic.
The two phase50 fourth alternatives are retained explicitly.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53B13Back
open ExceptionalPrefix PrefixWindow45.Terminal53
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates51four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 51 [6,a,z,x] dst c=true) :
    dst.getD 1 0=a%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 51 [6,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

private theorem coordinates50four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 50 [0,a,z,x] dst c=true) :
    dst.getD 2 0=(z+a/10)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 3 0=(x+(z+a/10)/10)%10+(z+(x+c)/10)%10 := by
  have hout := stationary_output 50 [0,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl⟩

private theorem coordinates49four (a z x c : Nat) (dst : List Nat)
    (he : partialEdgeB 49 [10,a,z,x] dst c=true) :
    dst.getD 1 0=(a+1)%10+(a+(z+(x+c)/10)/10)%10 ∧
    dst.getD 2 0=(z+(a+1)/10)%10+(z+(x+c)/10)%10 ∧
    dst.getD 3 0=(x+(z+(a+1)/10)/10)%10+(x+c)%10 := by
  have hout := stationary_output 49 [10,a,z,x] dst c (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl⟩

/-- The actual B13 four-prefix fixes its preceding51 four-prefix and inlet. -/
theorem phase51_b13_predecessor (q dst : List Nat) (x c : Nat)
    (hq : q∈terminalDomain 51) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 51 (q++[x]) dst c=true)
    (h1 : dst.getD 1 0=17) (h2 : dst.getD 2 0=2)
    (h3 : dst.getD 3 0=13) :
    q=[6,8,11] ∧ x=6 ∧ c=0 := by
  have hnear : (x+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 4 3 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 4 5 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 4 7 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 8 11 x c dst he
    have hx6 : x=6 := by omega
    have hc0 : c=0 := by omega
    exact ⟨rfl,hx6,hc0⟩
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 8 13 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 8 15 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates51four 8 17 x c dst he
    exfalso
    omega

/-- Both source fourth3 and12 are needed. No suffix carry is selected. -/
theorem phase50_b13_predecessor (q dst : List Nat) (x c : Nat)
    (hq : q∈terminalDomain 50) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 50 (q++[x]) dst c=true)
    (h2 : dst.getD 2 0=11) (h3 : dst.getD 3 0=6) :
    q=[0,17,12] ∧ (x=3 ∨ x=12) := by
  have hnear : (x+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e2,e3⟩ := coordinates50four 8 9 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 13 9 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 13 10 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 13 12 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 17 12 x c dst he
    have hxs : x=3 ∨ x=12 := by
      have hbits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
      have hout : (x+1)%10+(12+(x+c)/10)%10=6 :=
        e3.symm.trans h3
      rcases hbits with hb | hb <;> rw [hb] at hout <;> omega
    exact ⟨rfl,hxs⟩
  · obtain ⟨e2,e3⟩ := coordinates50four 17 14 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 17 16 x c dst he
    exfalso
    omega
  · obtain ⟨e2,e3⟩ := coordinates50four 17 18 x c dst he
    exfalso
    omega

/-- The two preceding49 branches retain their correlation with target50. -/
theorem phase49_b13_predecessor (q dst : List Nat) (x c : Nat)
    (hq : q∈terminalDomain 49) (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 49 (q++[x]) dst c=true)
    (h1 : dst.getD 1 0=17) (h2 : dst.getD 2 0=12)
    (h3 : dst.getD 3 0=3 ∨ dst.getD 3 0=12) :
    q=[10,8,6] ∧
      ((x=1 ∧ c=1 ∧ dst.getD 3 0=3) ∨
       (x=6 ∧ c=0 ∧ dst.getD 3 0=12)) := by
  have hnear : (x+c)/10≤1 := by omega
  simp only [terminalDomain,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 3 9 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 6 4 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 6 5 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 6 6 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 8 6 x c dst he
    have hcases : (x=1 ∧ c=1 ∧ dst.getD 3 0=3) ∨
        (x=6 ∧ c=0 ∧ dst.getD 3 0=12) := by omega
    exact ⟨rfl,hcases⟩
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 8 7 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 8 8 x c dst he
    exfalso
    omega
  · obtain ⟨e1,e2,e3⟩ := coordinates49four 8 9 x c dst he
    exfalso
    omega

/-- A literal partial-edge chain witnesses the alternative omitted by the
earlier informal fourth12-only inference. This is not a physical cap. -/
theorem fourth_three_partial_chain :
    partialEdgeB 49 [10,8,6,1] [0,17,12,3] 1=true ∧
    partialEdgeB 50 [0,17,12,3] [6,8,11,6] 0=true ∧
    partialEdgeB 51 [6,8,11,6] [13,17,2,13] 0=true := by
  decide +kernel

#print axioms phase51_b13_predecessor
#print axioms phase50_b13_predecessor
#print axioms phase49_b13_predecessor
#print axioms fourth_three_partial_chain
end W20ScalarT240.Terminal53B13Back
