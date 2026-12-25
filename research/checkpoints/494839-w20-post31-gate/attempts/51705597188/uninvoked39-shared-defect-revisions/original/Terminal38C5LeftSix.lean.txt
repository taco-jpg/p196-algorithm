import P196.W20ScalarT240.Terminal38ElevenHistory
import P196.W20ScalarT240.Terminal40ZeroSevenHistory
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Two paired same38/37 six-prefixes for the left surviving second-C5 history.
The original40/39 premises keep the previously established common inverse explicit.
List/projection helpers and phase38_fourth are copied from prior sources288337/0634975b.
No actual source/target suffix carries are identified.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal38C5LeftSix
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

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem phase38_fourth (r c x : Nat)
    (hr : r≤18) (hc : c≤1) (hx : x=1 ∨ x=5)
    (he : partialEdgeB 38 [6,3,9,r] [10,9,13,x] c=true) :
    r=x+10 := by
  have out := stationary_output 38 _ _ _ (by decide) he
  have h2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have h3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(3+(9+(r+c)/10)/10)%10=13 at h2
  change r%10+(9+(r+c)/10)%10=x at h3
  have hbit : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  have hnear : (r+c)/10=1 := by
    rcases hbit with h0 | h1
    · simp only [h0] at h2 <;> omega
    · exact h1
  rw [hnear] at h3
  change r%10=x at h3
  rcases hx with hx1 | hx5 <;> omega


private theorem phase38_left_fifth (s c : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,s] [10,9,13,1,7] c=true) :
    s=5 ∨ s=14 := by
  have e := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change (s+1)%10+(11+(s+c)/10)%10=7 at e
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases bits with h0 | h1
  · simp only [h0] at e
    exact Or.inl (by omega)
  · simp only [h1] at e
    exact Or.inr (by omega)

private theorem phase38_left_sixth (u c : Nat)
    (hu : u≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,3,9,11,5,u] [10,9,13,1,7,6] c=true) :
    u=1 ∨ u=10 := by
  have e := congrArg (fun P : List Nat => P.getD 5 0)
    (stationary_output 38 _ _ _ (by decide) he)
  change u%10+(5+(u+c)/10)%10=6 at e
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases bits with h0 | h1
  · simp only [h0] at e
    exact Or.inl (by omega)
  · simp only [h1] at e
    exact Or.inr (by omega)

private theorem phase37_fifth_twelve (y c : Nat)
    (hy : y≤14) (hc : c≤1)
    (he : partialEdgeB 37 [12,11,4,5,y] [6,3,9,11,5] c=true) :
    y=12 ∧ c=1 := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 5+(5+(y+c)/10)%10=11 at e3
  change y%10+(y+c)%10=5 at e4
  have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  have hnear : (y+c)/10=1 := by
    rcases bits with h0 | h1
    · simp only [h0] at e3 <;> omega
    · exact h1
  constructor <;> omega

private theorem phase37_sixth_pair (t c u : Nat)
    (ht : t≤18) (hc : c≤1) (hu : u=1 ∨ u=10)
    (he : partialEdgeB 37 [12,11,4,5,12,t] [6,3,9,11,5,u] c=true) :
    (u=1 ∧ t=10 ∧ c=0) ∨ (u=10 ∧ t=14 ∧ c=1) := by
  have out := stationary_output 37 _ _ _ (by decide) he
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  have e5 := congrArg (fun P : List Nat => P.getD 5 0) out
  change 2+(12+(t+c)/10)%10=5 at e4
  change (t+1)%10+(t+c)%10=u at e5
  have bits : (t+c)/10=0 ∨ (t+c)/10=1 := by omega
  have hnear : (t+c)/10=1 := by
    rcases bits with h0 | h1
    · simp only [h0] at e4 <;> omega
    · exact h1
  rcases hu with hu1 | hu10
  · exact Or.inl ⟨hu1,by omega,by omega⟩
  · exact Or.inr ⟨hu10,by omega,by omega⟩

/-- The left surviving second-C5 history has two correlated predecessors.
Both complete prefixes and the final high inlet concern the same original rows. -/
theorem caps_phase39_left_six_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h40 : (rows.getD (b+40) []).take 3=[2,0,7])
    (h39 : (rows.getD (b+39) []).take 6=[10,9,13,1,7,6]) :
    ((rows.getD (b+38) []).take 6=[6,3,9,11,5,1] ∧
     (rows.getD (b+37) []).take 6=[12,11,4,5,12,10] ∧
     highCarry (b+37) (rows.getD (b+37) []) 6=0) ∨
    ((rows.getD (b+38) []).take 6=[6,3,9,11,5,10] ∧
     (rows.getD (b+37) []).take 6=[12,11,4,5,12,14] ∧
     highCarry (b+37) (rows.getD (b+37) []) 6=1) := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let r := (Q 38).getD 3 0
  let s := (Q 38).getD 4 0
  let u := (Q 38).getD 5 0
  let y := (Q 37).getD 4 0
  let t := (Q 37).getD 5 0
  change (Q 40).take 3=[2,0,7] at h40
  change (Q 39).take 6=[10,9,13,1,7,6] at h39
  change ((Q 38).take 6=[6,3,9,11,5,1] ∧
    (Q 37).take 6=[12,11,4,5,12,10] ∧ c 37 6=0) ∨
    ((Q 38).take 6=[6,3,9,11,5,10] ∧
    (Q 37).take 6=[12,11,4,5,12,14] ∧ c 37 6=1)
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤40) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  obtain ⟨_,_,p38three,_⟩ :=
    Terminal40ZeroSevenHistory.caps_phase40_zero_seven_history width rows hc b hb h40
  change (Q 38).take 3=[6,3,9] at p38three
  have p39four : (Q 39).take 4=[10,9,13,1] := by
    have h := congrArg (fun P : List Nat => P.take 4) h39
    simpa [List.take_take] using h
  have p39five : (Q 39).take 5=[10,9,13,1,7] := by
    have h := congrArg (fun P : List Nat => P.take 5) h39
    simpa [List.take_take] using h
  have p38r : (Q 38).take 4=[6,3,9,r] := by
    rw [take_succ_getD (Q 38) 3 (by have := hlen 38 (by decide); omega),p38three] <;> rfl
  have e38four := caps_window_partial_edge width rows hc b hb
    38 (by decide) 4 (by decide) hw4
  change partialEdgeB 38 ((Q 38).take 4) ((Q 39).take 4) (c 38 4)=true at e38four
  rw [p38r,p39four] at e38four
  have g38four := partial_bounds 38 _ _ _ e38four
  have hr11 : r=11 := phase38_fourth r (c 38 4) 1
    (g38four.1 _ (by simp)) g38four.2 (Or.inl rfl) e38four
  have p38four : (Q 38).take 4=[6,3,9,11] := by
    simpa only [hr11] using p38r
  obtain ⟨p37four,_,hy14,hs9⟩ :=
    Terminal38ElevenHistory.caps_phase38_eleven_history width rows hc b hb p38four
  change (Q 37).take 4=[12,11,4,5] at p37four
  change y≤14 at hy14
  change s≤9 at hs9
  have p38five : (Q 38).take 5=[6,3,9,11,s] := by
    rw [take_succ_getD (Q 38) 4 (by have := hlen 38 (by decide); omega),p38four] <;> rfl
  have e38five := caps_window_partial_edge width rows hc b hb
    38 (by decide) 5 (by decide) hw5
  change partialEdgeB 38 ((Q 38).take 5) ((Q 39).take 5) (c 38 5)=true at e38five
  rw [p38five,p39five] at e38five
  have g38five := partial_bounds 38 _ _ _ e38five
  have hschoices := phase38_left_fifth s (c 38 5)
    (g38five.1 _ (by simp)) g38five.2 e38five
  have hs5 : s=5 := by omega
  have p38five5 : (Q 38).take 5=[6,3,9,11,5] := by
    simpa only [hs5] using p38five
  have p38six : (Q 38).take 6=[6,3,9,11,5,u] := by
    rw [take_succ_getD (Q 38) 5 (by have := hlen 38 (by decide); omega),p38five5] <;> rfl
  have e38six := caps_window_partial_edge width rows hc b hb
    38 (by decide) 6 (by decide) hw6
  change partialEdgeB 38 ((Q 38).take 6) ((Q 39).take 6) (c 38 6)=true at e38six
  rw [p38six,h39] at e38six
  have g38six := partial_bounds 38 _ _ _ e38six
  have hu := phase38_left_sixth u (c 38 6)
    (g38six.1 _ (by simp)) g38six.2 e38six
  have p37five : (Q 37).take 5=[12,11,4,5,y] := by
    rw [take_succ_getD (Q 37) 4 (by have := hlen 37 (by decide); omega),p37four] <;> rfl
  have e37five := caps_window_partial_edge width rows hc b hb
    37 (by decide) 5 (by decide) hw5
  change partialEdgeB 37 ((Q 37).take 5) ((Q 38).take 5) (c 37 5)=true at e37five
  rw [p37five,p38five5] at e37five
  have g37five := partial_bounds 37 _ _ _ e37five
  obtain ⟨hy12,_⟩ := phase37_fifth_twelve y (c 37 5) hy14 g37five.2 e37five
  have p37five12 : (Q 37).take 5=[12,11,4,5,12] := by
    simpa only [hy12] using p37five
  have p37six : (Q 37).take 6=[12,11,4,5,12,t] := by
    rw [take_succ_getD (Q 37) 5 (by have := hlen 37 (by decide); omega),p37five12] <;> rfl
  have e37six := caps_window_partial_edge width rows hc b hb
    37 (by decide) 6 (by decide) hw6
  change partialEdgeB 37 ((Q 37).take 6) ((Q 38).take 6) (c 37 6)=true at e37six
  rw [p37six,p38six] at e37six
  have g37six := partial_bounds 37 _ _ _ e37six
  have paired := phase37_sixth_pair t (c 37 6) u
    (g37six.1 _ (by simp)) g37six.2 hu e37six
  rcases paired with ⟨hu1,ht10,hc0⟩ | ⟨hu10,ht14,hc1⟩
  · refine Or.inl ⟨?_,?_,hc0⟩
    · simpa only [hu1] using p38six
    · simpa only [ht10] using p37six
  · refine Or.inr ⟨?_,?_,hc1⟩
    · simpa only [hu10] using p38six
    · simpa only [ht14] using p37six

#print axioms caps_phase39_left_six_predecessors
end W20ScalarT240.Terminal38C5LeftSix
