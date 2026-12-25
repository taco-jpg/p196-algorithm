import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps

/-!
The C fifth profile retains two shared sixth histories across original43..46.
Every carry belongs to the same actual row and the moving44 crop is explicit.
Structural helpers are credited copies from Terminal43B2Sixth and JointPhysical.
Separate from fixed23, fixed31 and the post31 fixed6 cohort.
SOURCE ONLY: compilation, official SAME-object replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal43CSixth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl


private theorem phase43_c_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,15,9] dst 0=true) :
    dst=[3,6,10,11,9] := by
  have h := stationary_output 43 [11,12,14,15,9] dst 0 (by decide) he
  change [3,6,10,11,9]=dst at h
  exact h.symm

private theorem phase43_c_sixth (s q : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,15,9,s] dst q=true) :
    dst.getD 5 0=(s+1)%10+(s+q)%10 := by
  have h := stationary_output 43 [11,12,14,15,9,s] dst q (by decide) he
  rw [←h] <;> rfl

private theorem phase44_c_prefix (dst : List Nat) (k : Nat)
    (hk : k≤1) (he : partialEdgeB 44 [3,6,10,11,9] dst k=true) :
    dst=[9,7,3,1+k] := by
  have h := moving_output 44 [3,6,10,11,9] dst k (by decide) he
  have bits : k=0 ∨ k=1 := by omega
  rcases bits with rfl | rfl
  · change [9,7,3,1]=dst at h
    exact h.symm
  · change [9,7,3,2]=dst at h
    exact h.symm

private theorem phase44_c_fifth (u d : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,6,10,11,9,u] dst d=true) :
    dst.getD 4 0=(u+1)%10+(9+(u+d)/10)%10 := by
  have h := moving_output 44 [3,6,10,11,9,u] dst d (by decide) he
  rw [←h] <;> rfl

private theorem phase45_c_coordinates (k v r : Nat) (dst : List Nat)
    (hk : k≤1) (he : partialEdgeB 45 [9,7,3,1+k,v] dst r=true) :
    dst.getD 3 0=(1+k)+(1+k+(v+r)/10)%10 ∧
      dst.getD 4 0=v%10+(v+r)%10 := by
  have h := stationary_output 45 [9,7,3,1+k,v] dst r (by decide) he
  rw [←h]
  have bits : k=0 ∨ k=1 := by omega
  rcases bits with rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem phase45_c_one_prefix (dst : List Nat)
    (he : partialEdgeB 45 [9,7,3,2,1] dst 0=true) :
    dst=[9,15,6,4,2] := by
  have h := stationary_output 45 [9,7,3,2,1] dst 0 (by decide) he
  change [9,15,6,4,2]=dst at h
  exact h.symm

private theorem phase45_c_five_prefix (dst : List Nat)
    (he : partialEdgeB 45 [9,7,3,2,5] dst 1=true) :
    dst=[9,15,6,4,11] := by
  have h := stationary_output 45 [9,7,3,2,5] dst 1 (by decide) he
  change [9,15,6,4,11]=dst at h
  exact h.symm

private theorem c_sixth_equations
    (s q u k d v r : Nat)
    (hs : s≤18) (hu : u≤18) (hv : v≤18)
    (hq : q≤1) (hd : d≤1) (hr : r≤1)
    (hsource : (s+q)/10=0)
    (h43 : u=(s+1)%10+(s+q)%10)
    (h44carry : k=(u+d)/10)
    (h44 : v=(u+1)%10+(9+k)%10)
    (hfour : (1+k)+(1+k+(v+r)/10)%10=4 ∨
      (1+k)+(1+k+(v+r)/10)%10=13)
    (hnext : v%10+(v+r)%10=2 ∨ v%10+(v+r)%10=11) :
    q=1 ∧ k=1 ∧
      ((s=4 ∧ u=10 ∧ v=1 ∧ r=0) ∨
       (s=6 ∧ u=14 ∧ v=5 ∧ r=1)) := by
  have hk : k≤1 := by omega
  have hin : (v+r)/10≤1 := by omega
  have kbit : k=0 ∨ k=1 := by omega
  have inbit : (v+r)/10=0 ∨ (v+r)/10=1 := by omega
  have forced : k=1 ∧ (v+r)/10=0 := by
    rcases kbit with hk0 | hk1 <;> rcases inbit with hi0 | hi1
    all_goals simp only [*] at hfour
    all_goals omega
  rw [forced.1] at h44
  change v=(u+1)%10 at h44
  have final : (v=1 ∧ r=0) ∨ (v=5 ∧ r=1) := by
    rcases hnext with h2 | h11 <;> omega
  have hu9 : 9≤u := by omega
  have hs9 : s≤9 := by omega
  have hs8 : s≤8 := by
    by_contra hn
    have hs' : s=9 := by omega
    have hq' : q=0 := by omega
    rw [hs',hq'] at h43
    have hu' : u=9 := by simpa only [] using h43
    rw [hu'] at h44
    omega
  have hsum : s+q<10 := by omega
  have h43lin : u=2*s+1+q := by
    rw [Nat.mod_eq_of_lt (by omega : s+1<10),
      Nat.mod_eq_of_lt hsum] at h43
    omega
  rcases final with ⟨hv1,hr0⟩ | ⟨hv5,hr1⟩
  · have hu10 : u=10 := by omega
    have hs4 : s=4 := by omega
    have hq1 : q=1 := by omega
    exact ⟨hq1,forced.1,Or.inl ⟨hs4,hu10,hv1,hr0⟩⟩
  · have hu14 : u=14 := by omega
    have hs6 : s=6 := by omega
    have hq1 : q=1 := by omega
    exact ⟨hq1,forced.1,Or.inr ⟨hs6,hu14,hv5,hr1⟩⟩

/-- Two necessary histories for the original C fifth profile. -/
theorem caps_phase43_c_sixth_restricted
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,15,9])
    (h43zero : highCarry (b+43) (rows.getD (b+43) []) 5=0)
    (h46fourth : (rows.getD (b+46) []).getD 3 0=4 ∨
      (rows.getD (b+46) []).getD 3 0=13)
    (h46fifth : (rows.getD (b+46) []).getD 4 0=2 ∨
      (rows.getD (b+46) []).getD 4 0=11) :
    let Q (j : Nat) := rows.getD (b+j) []
    highCarry (b+43) (Q 43) 6=1 ∧ highCarry (b+44) (Q 44) 5=1 ∧
      (((Q 43).getD 5 0=4 ∧ (Q 44).take 6=[3,6,10,11,9,10] ∧
         (Q 45).take 5=[9,7,3,2,1] ∧ highCarry (b+45) (Q 45) 5=0 ∧
         (Q 46).take 5=[9,15,6,4,2]) ∨
       ((Q 43).getD 5 0=6 ∧ (Q 44).take 6=[3,6,10,11,9,14] ∧
         (Q 45).take 5=[9,7,3,2,5] ∧ highCarry (b+45) (Q 45) 5=1 ∧
         (Q 46).take 5=[9,15,6,4,11])) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let s := (Q 43).getD 5 0
  let u := (Q 44).getD 5 0
  let v := (Q 45).getD 4 0
  change c 43 6=1 ∧ c 44 5=1 ∧
    ((s=4 ∧ (Q 44).take 6=[3,6,10,11,9,10] ∧
       (Q 45).take 5=[9,7,3,2,1] ∧ c 45 5=0 ∧
       (Q 46).take 5=[9,15,6,4,2]) ∨
     (s=6 ∧ (Q 44).take 6=[3,6,10,11,9,14] ∧
       (Q 45).take 5=[9,7,3,2,5] ∧ c 45 5=1 ∧
       (Q 46).take 5=[9,15,6,4,11]))
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,14,15,9] at h43
  change c 43 5=0 at h43zero
  change (Q 46).getD 3 0=4 ∨ (Q 46).getD 3 0=13 at h46fourth
  change (Q 46).getD 4 0=2 ∨ (Q 46).getD 4 0=11 at h46fifth
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43zero] at edge43five
  have p44five : (Q 44).take 5=[3,6,10,11,9] :=
    phase43_c_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,14,15,9,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : u=(s+1)%10+(s+c 43 6)%10 := by
    have h := phase43_c_sixth s (c 43 6) ((Q 44).take 6) edge43six
    simpa only [getD_take_lt (Q 44) 6 5 (by decide)] using h
  have step43 := high_carry_step (b+43) (Q 43) 5
    (by have := hlen 43 (by decide); omega)
  change c 43 5=(s+c 43 6)/10 at step43
  rw [h43zero] at step43
  have edge44five := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true
    at edge44five
  rw [p44five] at edge44five
  have g44five := partial_bounds 44 _ _ _ edge44five
  have p45four : (Q 45).take 4=[9,7,3,1+c 44 5] :=
    phase44_c_prefix _ (c 44 5) g44five.2 edge44five
  have p44six : (Q 44).take 6=[3,6,10,11,9,u] := by
    rw [take_succ_getD (Q 44) 5 (by have := hlen 44 (by decide); omega),p44five] <;> rfl
  have edge44six := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true
    at edge44six
  rw [p44six] at edge44six
  have g44six := partial_bounds 44 _ _ _ edge44six
  have step44 := high_carry_step (b+44) (Q 44) 5
    (by have := hlen 44 (by decide); omega)
  change c 44 5=(u+c 44 6)/10 at step44
  have output44 : v=(u+1)%10+(9+c 44 5)%10 := by
    have h := phase44_c_fifth u (c 44 6) ((Q 45).take 5) edge44six
    rw [getD_take_lt (Q 45) 5 4 (by decide)] at h
    change v=(u+1)%10+(9+(u+c 44 6)/10)%10 at h
    rw [←step44] at h
    exact h
  have p45five : (Q 45).take 5=[9,7,3,1+c 44 5,v] := by
    rw [take_succ_getD (Q 45) 4 (by have := hlen 45 (by decide); omega),p45four] <;> rfl
  have edge45five := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) hw5
  change partialEdgeB 45 ((Q 45).take 5) ((Q 46).take 5) (c 45 5)=true
    at edge45five
  rw [p45five] at edge45five
  have g45 := partial_bounds 45 _ _ _ edge45five
  have coords45 := phase45_c_coordinates (c 44 5) v (c 45 5)
    ((Q 46).take 5) g44five.2 edge45five
  have fourth45 : (Q 46).getD 3 0=
      (1+c 44 5)+(1+c 44 5+(v+c 45 5)/10)%10 := by
    simpa only [getD_take_lt (Q 46) 5 3 (by decide)] using coords45.1
  have fifth45 : (Q 46).getD 4 0=v%10+(v+c 45 5)%10 := by
    simpa only [getD_take_lt (Q 46) 5 4 (by decide)] using coords45.2
  have nextFour :
      (1+c 44 5)+(1+c 44 5+(v+c 45 5)/10)%10=4 ∨
      (1+c 44 5)+(1+c 44 5+(v+c 45 5)/10)%10=13 := by
    simpa only [fourth45] using h46fourth
  have nextFive : v%10+(v+c 45 5)%10=2 ∨
      v%10+(v+c 45 5)%10=11 := by
    simpa only [fifth45] using h46fifth
  have hs : s≤18 := g43six.1 _ (by simp)
  have hu : u≤18 := g44six.1 _ (by simp)
  have hv : v≤18 := g45.1 _ (by simp)
  obtain ⟨hq1,hk1,casesC⟩ := c_sixth_equations
    s (c 43 6) u (c 44 5) (c 44 6) v (c 45 5)
    hs hu hv g43six.2 g44six.2 g45.2 step43.symm
    output43 step44 output44 nextFour nextFive
  refine ⟨hq1,hk1,?_⟩
  rcases casesC with ⟨hs4,hu10,hv1,hr0⟩ | ⟨hs6,hu14,hv5,hr1⟩
  · have exact44 : (Q 44).take 6=[3,6,10,11,9,10] := by
      simpa only [hu10] using p44six
    have exact45 : (Q 45).take 5=[9,7,3,2,1] := by
      simpa only [hk1,hv1] using p45five
    have fixed45 : partialEdgeB 45 [9,7,3,2,1] ((Q 46).take 5) 0=true := by
      simpa only [hk1,hv1,hr0] using edge45five
    have exact46 : (Q 46).take 5=[9,15,6,4,2] :=
      phase45_c_one_prefix _ fixed45
    exact Or.inl ⟨hs4,exact44,exact45,hr0,exact46⟩
  · have exact44 : (Q 44).take 6=[3,6,10,11,9,14] := by
      simpa only [hu14] using p44six
    have exact45 : (Q 45).take 5=[9,7,3,2,5] := by
      simpa only [hk1,hv5] using p45five
    have fixed45 : partialEdgeB 45 [9,7,3,2,5] ((Q 46).take 5) 1=true := by
      simpa only [hk1,hv5,hr1] using edge45five
    have exact46 : (Q 46).take 5=[9,15,6,4,11] :=
      phase45_c_five_prefix _ fixed45
    exact Or.inr ⟨hs6,exact44,exact45,hr1,exact46⟩

/-- B14 supplies the same original46 restrictions for the C refinement. -/
theorem caps_phase48_b_fourteen_c_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,15,9])
    (h43zero : highCarry (b+43) (rows.getD (b+43) []) 5=0) :
    let Q (j : Nat) := rows.getD (b+j) []
    highCarry (b+43) (Q 43) 6=1 ∧ highCarry (b+44) (Q 44) 5=1 ∧
      (((Q 43).getD 5 0=4 ∧ (Q 44).take 6=[3,6,10,11,9,10] ∧
         (Q 45).take 5=[9,7,3,2,1] ∧ highCarry (b+45) (Q 45) 5=0 ∧
         (Q 46).take 5=[9,15,6,4,2]) ∨
       ((Q 43).getD 5 0=6 ∧ (Q 44).take 6=[3,6,10,11,9,14] ∧
         (Q 45).take 5=[9,7,3,2,5] ∧ highCarry (b+45) (Q 45) 5=1 ∧
         (Q 46).take 5=[9,15,6,4,11])) := by
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  exact caps_phase43_c_sixth_restricted width rows hc hw6 b hb
    h43 h43zero h46fourth h46fifth

#print axioms caps_phase43_c_sixth_restricted
#print axioms caps_phase48_b_fourteen_c_sixth
end W20ScalarT240.Terminal43CSixth
