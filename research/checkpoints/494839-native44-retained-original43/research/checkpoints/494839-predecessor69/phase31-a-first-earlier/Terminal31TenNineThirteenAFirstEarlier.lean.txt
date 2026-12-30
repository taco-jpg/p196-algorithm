import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.Terminal25TenOneEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenALowSixth
import P196.W20ScalarT240.Terminal23EightTenNinePriorFive

/-!
Earlier original-row histories for the A1 prefix [8,12,10,1,1].
The high actual24 history is excluded by its SAME actual23 carry.
The remaining actual23 seventh4 alternative gives a regular-nine
witness on the full original even22 edge at depth7.
All original offsets and omitted-suffix carries remain bound.
No odd23 tail theorem or whole-A1 exclusion is asserted.
Copied complete helpers are credited in HELPER_IDENTITY.json.
Source only: native compilation, replay and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenAFirstEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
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

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem getD_from_take (Q P : List Nat) (n : Nat)
    (h : Q.take n=P) (j : Nat) (hj : j<n) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase23_high_six_inverse (f c : Nat)
    (hf : f≤18) (hc : c≤1) (hz : (f+c)/10=0)
    (he : (f+1)%10+(f+c)%10=10) :
    f=4 ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase24_high_seven_inverse (g c T : Nat)
    (hg : g≤18) (hc : c≤1) (hT : T=10 ∨ T=11)
    (he : (g+1)%10+(10+(g+c)/10)%10=T) :
    g=18 ∧ T=10 := by
  have bits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;>
    rcases hT with ht | ht <;> omega

private theorem phase23_high_eighteen_impossible (r c : Nat)
    (hr : r≤18) (hc : c≤1) (hone : (r+c)/10=1)
    (he : r%10+(r+c)%10=18) : False := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase23_low_six_inverse (f c S : Nat)
    (hf : f≤18) (hc : c≤1) (hS : S=1 ∨ S=10)
    (hone : (f+c)/10=1)
    (he : (f+1)%10+(f+c)%10=S) :
    (S=1 ∧ f=10 ∧ c=0) ∨ (S=10 ∧ f=14 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> rcases hS with hs | hs <;> omega

private theorem phase24_low_seven_profiles (S g c T : Nat)
    (hS : S=1 ∨ S=10) (hg : g≤18) (hc : c≤1)
    (hT : T=10 ∨ T=11)
    (he : (g+S/10)%10+(S+(g+c)/10)%10=T) :
    (S=1 ∧ T=10 ∧ g=9 ∧ c=0) ∨
    (S=1 ∧ T=10 ∧ g=18) ∨
    (S=1 ∧ T=11 ∧ g=9 ∧ c=1) ∨
    (S=10 ∧ T=10 ∧ g=18) := by
  have bits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
  rcases hS with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> rcases hT with ht | ht <;> omega

private theorem phase23_low_zero_seven_profiles (r c G : Nat)
    (hr : r≤18) (hc : c≤1) (hz : (r+c)/10=0)
    (hG : G=9 ∨ G=18)
    (he : (r+1)%10+(r+c)%10=G) :
    (G=9 ∧ r=4 ∧ c=0) ∨
    (G=9 ∧ r=9 ∧ c=0) ∨
    (G=18 ∧ r=8 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> rcases hG with hg | hg <;> omega

private theorem phase23_low_one_seven_inverse (r c : Nat)
    (hr : r≤18) (hc : c≤1) (hone : (r+c)/10=1)
    (he : (r+1)%10+(r+c)%10=18) :
    r=18 ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase22_fifth_to_ten_six (D f c : Nat)
    (hD : D=5 ∨ D=14) (hf : f≤18) (hc : c≤1)
    (he : (f+(D+1)/10)%10+(D+(f+c)/10)%10=10) :
    f=5 ∨ f=14 := by
  have bits : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases hD with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase22_sixth_to_four_seven (D f z c : Nat)
    (hD : D=5 ∨ D=14) (hf : f=5 ∨ f=14)
    (hz : z≤18) (hc : c≤1)
    (he : (z+(f+(D+1)/10)/10)%10+(f+(z+c)/10)%10=4) :
    f=14 ∧ z=9 ∧ c=0 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hD with rfl | rfl <;> rcases hf with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem caps_A_first_four_source_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (q r D : Nat)
    (shape : (q=6 ∧ r=13 ∧ D=5) ∨ (q=6 ∧ r=13 ∧ D=14) ∨
      (q=15 ∧ r=4 ∧ D=5))
    (p22 : (rows.getD (b+22) []).take 5=[18,11,q,r,D])
    (p23 : (rows.getD (b+23) []).take 7=[16,11,8,10,9,10,4])
    (targetzero : highCarry (b+23) (rows.getD (b+23) []) 7=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 22).take 5=[18,11,q,r,D] at p22
  change (Q 23).take 7=[16,11,8,10,9,10,4] at p23
  change c 23 7=0 at targetzero
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p22six : (Q 22).take 6=[18,11,q,r,D,a 22 5] := by
    rw [take_succ_getD (Q 22) 5 (by have := hlen 22 (by decide); omega),p22] <;> rfl
  have p22seven : (Q 22).take 7=[18,11,q,r,D,a 22 5,a 22 6] := by
    rw [take_succ_getD (Q 22) 6 (by have := hlen 22 (by decide); omega),p22six] <;> rfl
  have p23six : (Q 23).take 6=[16,11,8,10,9,10] := by
    simpa only [List.take_take] using congrArg (List.take 6) p23
  have e6 := caps_window_partial_edge width rows hc b hb
    22 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 6) ((Q 23).take 6) (c 22 6)=true at e6
  rw [p22six,p23six] at e6
  have g6 := partial_bounds _ _ _ _ e6
  have out6 := stationary_output 22 _ _ _ (by decide) e6
  have eq6 := congrArg (fun P : List Nat => P.getD 5 0) out6
  have scalar6 :
      (a 22 5+(D+1)/10)%10+(D+(a 22 5+c 22 6)/10)%10=10 := by
    rcases shape with first | second | third
    · rcases first with ⟨rfl,rfl,rfl⟩
      change (a 22 5)%10+(5+(a 22 5+c 22 6)/10)%10=10 at eq6
      exact eq6
    · rcases second with ⟨rfl,rfl,rfl⟩
      change (a 22 5+1)%10+(14+(a 22 5+c 22 6)/10)%10=10 at eq6
      exact eq6
    · rcases third with ⟨rfl,rfl,rfl⟩
      change (a 22 5)%10+(5+(a 22 5+c 22 6)/10)%10=10 at eq6
      exact eq6
  have domainD : D=5 ∨ D=14 := by
    rcases shape with first | second | third <;> omega
  have domainF := phase22_fifth_to_ten_six D (a 22 5) (c 22 6)
    domainD (g6.1 _ (by simp)) g6.2 scalar6
  have e7 := caps_window_partial_edge width rows hc b hb
    22 (by decide) 7 (by decide) hw
  change partialEdgeB 22 ((Q 22).take 7) ((Q 23).take 7) (c 22 7)=true at e7
  rw [p22seven,p23] at e7
  have g7 := partial_bounds _ _ _ _ e7
  have out7 := stationary_output 22 _ _ _ (by decide) e7
  have eq7 := congrArg (fun P : List Nat => P.getD 6 0) out7
  have scalar7 :
      (a 22 6+(a 22 5+(D+1)/10)/10)%10+
        (a 22 5+(a 22 6+c 22 7)/10)%10=4 := by
    rcases shape with first | second | third
    · rcases first with ⟨rfl,rfl,rfl⟩
      change (a 22 6+(a 22 5)/10)%10+
        (a 22 5+(a 22 6+c 22 7)/10)%10=4 at eq7
      exact eq7
    · rcases second with ⟨rfl,rfl,rfl⟩
      change (a 22 6+(a 22 5+1)/10)%10+
        (a 22 5+(a 22 6+c 22 7)/10)%10=4 at eq7
      exact eq7
    · rcases third with ⟨rfl,rfl,rfl⟩
      change (a 22 6+(a 22 5)/10)%10+
        (a 22 5+(a 22 6+c 22 7)/10)%10=4 at eq7
      exact eq7
  have forced := phase22_sixth_to_four_seven D (a 22 5) (a 22 6) (c 22 7)
    domainD domainF (g7.1 _ (by simp)) g7.2 scalar7
  rw [forced.1,forced.2.1] at p22seven
  have low22 : lowCarry (b+22) (Q 22) 7=1 := by
    unfold lowCarry
    rw [p22seven]
    rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases hb with rfl | rfl | rfl <;> decide +kernel
  have physical := caps_edge width rows hc (b+22) (by omega)
  have next : (b+22+1)%240=b+23 := by omega
  rw [next] at physical
  have clock22 : clock (b+22)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have advance22 : advance (b+22)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  exact StationaryNineTail.stationary_nine_tail_impossible
    width (b+22) (b+23) (Q 22) (Q 23) 7 physical clock22 advance22
    (by decide) hw forced.2.1 low22 forced.2.2 targetzero

private theorem caps_A_first_four_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (p23 : (rows.getD (b+23) []).take 7=[16,11,8,10,9,10,4])
    (targetzero : highCarry (b+23) (rows.getD (b+23) []) 7=0) : False := by
  have p23five : (rows.getD (b+23) []).take 5=[16,11,8,10,9] := by
    simpa only [List.take_take] using congrArg (List.take 5) p23
  have prior := Terminal23EightTenNinePriorFive.caps_phase23_eight_ten_nine_prior_five
    width rows hc b hb p23five
  rcases prior with first | second | third
  · exact caps_A_first_four_source_impossible width rows hc b hb hw 6 13 5
      (Or.inl ⟨rfl,rfl,rfl⟩) first.1 p23 targetzero
  · exact caps_A_first_four_source_impossible width rows hc b hb hw 6 13 14
      (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) second.1 p23 targetzero
  · exact caps_A_first_four_source_impossible width rows hc b hb hw 15 4 5
      (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) third.1 p23 targetzero

private theorem caps_A_first_high_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (p23 : (rows.getD (b+23) []).take 5=[16,11,8,15,9])
    (p24 : (rows.getD (b+24) []).take 6=[14,3,18,10,9,10])
    (p25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1])
    (high23 : highCarry (b+23) (rows.getD (b+23) []) 5=0)
    (six25 : (rows.getD (b+25) []).getD 5 0=10 ∨
      (rows.getD (b+25) []).getD 5 0=11) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 5=[16,11,8,15,9] at p23
  change (Q 24).take 6=[14,3,18,10,9,10] at p24
  change (Q 25).take 5=[8,12,10,1,1] at p25
  change c 23 5=0 at high23
  change a 25 5=10 ∨ a 25 5=11 at six25
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p23six : (Q 23).take 6=[16,11,8,15,9,a 23 5] := by
    rw [take_succ_getD (Q 23) 5 (by have := hlen 23 (by decide); omega),p23] <;> rfl
  have p24seven : (Q 24).take 7=[14,3,18,10,9,10,a 24 6] := by
    rw [take_succ_getD (Q 24) 6 (by have := hlen 24 (by decide); omega),p24] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,1,1,a 25 5] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); omega),p25] <;> rfl
  have e23six := caps_window_partial_edge width rows hc b hb
    23 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 6) ((Q 24).take 6) (c 23 6)=true at e23six
  rw [p23six,p24] at e23six
  have g23six := partial_bounds _ _ _ _ e23six
  have out23six := stationary_output 23 _ _ _ (by decide) e23six
  have eq23six := congrArg (fun P : List Nat => P.getD 5 0) out23six
  change (a 23 5+1)%10+(a 23 5+c 23 6)%10=10 at eq23six
  have step23five := high_carry_step (b+23) (Q 23) 5
    (by have := hlen 23 (by decide); omega)
  change c 23 5=(a 23 5+c 23 6)/10 at step23five
  have zero : (a 23 5+c 23 6)/10=0 := step23five.symm.trans high23
  have inverse23 := phase23_high_six_inverse (a 23 5) (c 23 6)
    (g23six.1 _ (by simp)) g23six.2 zero eq23six
  rw [inverse23.1] at p23six
  have p23seven : (Q 23).take 7=[16,11,8,15,9,4,a 23 6] := by
    rw [take_succ_getD (Q 23) 6 (by have := hlen 23 (by decide); omega),p23six] <;> rfl
  have e24seven := caps_window_partial_edge width rows hc b hb
    24 (by decide) 7 (by decide) hw
  change partialEdgeB 24 ((Q 24).take 7) ((Q 25).take 6) (c 24 7)=true at e24seven
  rw [p24seven,p25six] at e24seven
  have g24seven := partial_bounds _ _ _ _ e24seven
  have out24seven := moving_output 24 _ _ _ (by decide) e24seven
  have eq24seven := congrArg (fun P : List Nat => P.getD 5 0) out24seven
  change (a 24 6+1)%10+(10+(a 24 6+c 24 7)/10)%10=a 25 5 at eq24seven
  have inverse24 := phase24_high_seven_inverse (a 24 6) (c 24 7) (a 25 5)
    (g24seven.1 _ (by simp)) g24seven.2 six25 eq24seven
  rw [inverse24.1] at p24seven
  have e23seven := caps_window_partial_edge width rows hc b hb
    23 (by decide) 7 (by decide) hw
  change partialEdgeB 23 ((Q 23).take 7) ((Q 24).take 7) (c 23 7)=true at e23seven
  rw [p23seven,p24seven] at e23seven
  have g23seven := partial_bounds _ _ _ _ e23seven
  have out23seven := stationary_output 23 _ _ _ (by decide) e23seven
  have eq23seven := congrArg (fun P : List Nat => P.getD 6 0) out23seven
  change (a 23 6)%10+(a 23 6+c 23 7)%10=18 at eq23seven
  have step23six := high_carry_step (b+23) (Q 23) 6
    (by have := hlen 23 (by decide); omega)
  change c 23 6=(a 23 6+c 23 7)/10 at step23six
  have one : (a 23 6+c 23 7)/10=1 := step23six.symm.trans inverse23.2
  exact phase23_high_eighteen_impossible (a 23 6) (c 23 7)
    (g23seven.1 _ (by simp)) g23seven.2 one eq23seven

private theorem caps_A_first_low_profiles
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 7≤width)
    (p23 : (rows.getD (b+23) []).take 5=[16,11,8,10,9])
    (p24 : (rows.getD (b+24) []).take 5=[14,3,18,1,0])
    (p25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1])
    (high23 : highCarry (b+23) (rows.getD (b+23) []) 5=1)
    (six24 : (rows.getD (b+24) []).getD 5 0=1 ∨
      (rows.getD (b+24) []).getD 5 0=10)
    (six25 : (rows.getD (b+25) []).getD 5 0=10 ∨
      (rows.getD (b+25) []).getD 5 0=11) :
    (((rows.getD (b+23) []).take 7=[16,11,8,10,9,10,9] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=0 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,9] ∧
      (((rows.getD (b+25) []).getD 5 0=10 ∧
          highCarry (b+24) (rows.getD (b+24) []) 7=0) ∨
       ((rows.getD (b+25) []).getD 5 0=11 ∧
          highCarry (b+24) (rows.getD (b+24) []) 7=1))) ∨
    ((rows.getD (b+23) []).take 7=[16,11,8,10,9,10,8] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=1 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,18] ∧
      (rows.getD (b+25) []).getD 5 0=10) ∨
    ((rows.getD (b+23) []).take 7=[16,11,8,10,9,14,18] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=1 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=1 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,10,18] ∧
      (rows.getD (b+25) []).getD 5 0=10)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 5=[16,11,8,10,9] at p23
  change (Q 24).take 5=[14,3,18,1,0] at p24
  change (Q 25).take 5=[8,12,10,1,1] at p25
  change c 23 5=1 at high23
  change a 24 5=1 ∨ a 24 5=10 at six24
  change a 25 5=10 ∨ a 25 5=11 at six25
  change (((Q 23).take 7=[16,11,8,10,9,10,9] ∧ c 23 6=0 ∧ c 23 7=0 ∧
      (Q 24).take 7=[14,3,18,1,0,1,9] ∧
      ((a 25 5=10 ∧ c 24 7=0) ∨ (a 25 5=11 ∧ c 24 7=1))) ∨
    ((Q 23).take 7=[16,11,8,10,9,10,8] ∧ c 23 6=0 ∧ c 23 7=1 ∧
      (Q 24).take 7=[14,3,18,1,0,1,18] ∧ a 25 5=10) ∨
    ((Q 23).take 7=[16,11,8,10,9,14,18] ∧ c 23 6=1 ∧ c 23 7=1 ∧
      (Q 24).take 7=[14,3,18,1,0,10,18] ∧ a 25 5=10))
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p23six : (Q 23).take 6=[16,11,8,10,9,a 23 5] := by
    rw [take_succ_getD (Q 23) 5 (by have := hlen 23 (by decide); omega),p23] <;> rfl
  have p23seven : (Q 23).take 7=[16,11,8,10,9,a 23 5,a 23 6] := by
    rw [take_succ_getD (Q 23) 6 (by have := hlen 23 (by decide); omega),p23six] <;> rfl
  have p24six : (Q 24).take 6=[14,3,18,1,0,a 24 5] := by
    rw [take_succ_getD (Q 24) 5 (by have := hlen 24 (by decide); omega),p24] <;> rfl
  have p24seven : (Q 24).take 7=[14,3,18,1,0,a 24 5,a 24 6] := by
    rw [take_succ_getD (Q 24) 6 (by have := hlen 24 (by decide); omega),p24six] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,1,1,a 25 5] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); omega),p25] <;> rfl
  have e23six := caps_window_partial_edge width rows hc b hb
    23 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 6) ((Q 24).take 6) (c 23 6)=true at e23six
  rw [p23six,p24six] at e23six
  have g23six := partial_bounds _ _ _ _ e23six
  have out23six := stationary_output 23 _ _ _ (by decide) e23six
  have eq23six := congrArg (fun P : List Nat => P.getD 5 0) out23six
  change (a 23 5+1)%10+(a 23 5+c 23 6)%10=a 24 5 at eq23six
  have step23five := high_carry_step (b+23) (Q 23) 5
    (by have := hlen 23 (by decide); omega)
  change c 23 5=(a 23 5+c 23 6)/10 at step23five
  have one5 : (a 23 5+c 23 6)/10=1 := step23five.symm.trans high23
  have sixth := phase23_low_six_inverse (a 23 5) (c 23 6) (a 24 5)
    (g23six.1 _ (by simp)) g23six.2 six24 one5 eq23six
  have e24seven := caps_window_partial_edge width rows hc b hb
    24 (by decide) 7 (by decide) hw
  change partialEdgeB 24 ((Q 24).take 7) ((Q 25).take 6) (c 24 7)=true at e24seven
  rw [p24seven,p25six] at e24seven
  have g24seven := partial_bounds _ _ _ _ e24seven
  have out24seven := moving_output 24 _ _ _ (by decide) e24seven
  have eq24seven := congrArg (fun P : List Nat => P.getD 5 0) out24seven
  change (a 24 6+(a 24 5)/10)%10+
    (a 24 5+(a 24 6+c 24 7)/10)%10=a 25 5 at eq24seven
  have moved := phase24_low_seven_profiles (a 24 5) (a 24 6) (c 24 7) (a 25 5)
    six24 (g24seven.1 _ (by simp)) g24seven.2 six25 eq24seven
  have seventh24 : a 24 6=9 ∨ a 24 6=18 := by
    rcases moved with first | second | third | fourth <;> omega
  have e23seven := caps_window_partial_edge width rows hc b hb
    23 (by decide) 7 (by decide) hw
  change partialEdgeB 23 ((Q 23).take 7) ((Q 24).take 7) (c 23 7)=true at e23seven
  rw [p23seven,p24seven] at e23seven
  have g23seven := partial_bounds _ _ _ _ e23seven
  have out23seven := stationary_output 23 _ _ _ (by decide) e23seven
  have eq23seven := congrArg (fun P : List Nat => P.getD 6 0) out23seven
  change (a 23 6+(a 23 5+1)/10)%10+
    (a 23 6+c 23 7)%10=a 24 6 at eq23seven
  have low6 : (a 23 5+1)/10=1 := by
    rcases sixth with low | high <;> omega
  rw [low6] at eq23seven
  have step23six := high_carry_step (b+23) (Q 23) 6
    (by have := hlen 23 (by decide); omega)
  change c 23 6=(a 23 6+c 23 7)/10 at step23six
  rcases sixth with low | high
  · have zero6 : (a 23 6+c 23 7)/10=0 := step23six.symm.trans low.2.2
    have seventh := phase23_low_zero_seven_profiles (a 23 6) (c 23 7) (a 24 6)
      (g23seven.1 _ (by simp)) g23seven.2 zero6 seventh24 eq23seven
    rcases seventh with discarded | nine | eight
    · have badprefix : (Q 23).take 7=[16,11,8,10,9,10,4] := by
        simpa only [low.2.1,discarded.2.1] using p23seven
      exact False.elim (caps_A_first_four_impossible width rows hc b hb hw
        badprefix discarded.2.2)
    · have p23final : (Q 23).take 7=[16,11,8,10,9,10,9] := by
        simpa only [low.2.1,nine.2.1] using p23seven
      have p24final : (Q 24).take 7=[14,3,18,1,0,1,9] := by
        simpa only [low.1,nine.1] using p24seven
      have paired : (a 25 5=10 ∧ c 24 7=0) ∨ (a 25 5=11 ∧ c 24 7=1) := by
        rcases moved with first | second | third | fourth <;> omega
      exact Or.inl ⟨p23final,low.2.2,nine.2.2,p24final,paired⟩
    · have p23final : (Q 23).take 7=[16,11,8,10,9,10,8] := by
        simpa only [low.2.1,eight.2.1] using p23seven
      have p24final : (Q 24).take 7=[14,3,18,1,0,1,18] := by
        simpa only [low.1,eight.1] using p24seven
      have target : a 25 5=10 := by
        rcases moved with first | second | third | fourth <;> omega
      exact Or.inr (Or.inl ⟨p23final,low.2.2,eight.2.2,p24final,target⟩)
  · have one6 : (a 23 6+c 23 7)/10=1 := step23six.symm.trans high.2.2
    have output : a 24 6=18 := by
      rcases moved with first | second | third | fourth <;> omega
    rw [output] at eq23seven
    have seventh := phase23_low_one_seven_inverse (a 23 6) (c 23 7)
      (g23seven.1 _ (by simp)) g23seven.2 one6 eq23seven
    have p23final : (Q 23).take 7=[16,11,8,10,9,14,18] := by
      simpa only [high.2.1,seventh.1] using p23seven
    have p24final : (Q 24).take 7=[14,3,18,1,0,10,18] := by
      simpa only [high.1,output] using p24seven
    have target : a 25 5=10 := by
      rcases moved with first | second | third | fourth <;> omega
    exact Or.inr (Or.inr ⟨p23final,high.2.2,seventh.2,p24final,target⟩)

theorem caps_phase31_ten_nine_thirteen_A_first_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    7≤width ∧ highCarry (b+23) (rows.getD (b+23) []) 5=1 ∧
    (((rows.getD (b+23) []).take 7=[16,11,8,10,9,10,9] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=0 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,9] ∧
      (((rows.getD (b+25) []).getD 5 0=10 ∧
          highCarry (b+24) (rows.getD (b+24) []) 7=0) ∨
       ((rows.getD (b+25) []).getD 5 0=11 ∧
          highCarry (b+24) (rows.getD (b+24) []) 7=1))) ∨
    ((rows.getD (b+23) []).take 7=[16,11,8,10,9,10,8] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=1 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,18] ∧
      (rows.getD (b+25) []).getD 5 0=10) ∨
    ((rows.getD (b+23) []).take 7=[16,11,8,10,9,14,18] ∧
      highCarry (b+23) (rows.getD (b+23) []) 6=1 ∧
      highCarry (b+23) (rows.getD (b+23) []) 7=1 ∧
      (rows.getD (b+24) []).take 7=[14,3,18,1,0,10,18] ∧
      (rows.getD (b+25) []).getD 5 0=10)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have forward :=
    Terminal31TenNineThirteenALowSixth.caps_phase31_ten_nine_thirteen_A_first_sixth
      width rows hc b hb h31 h27 h25
  have hw : 7≤width := forward.1
  have target : a 25 5=10 ∨ a 25 5=11 := by
    rcases forward.2.2.2 with low | high
    · exact Or.inl low.1
    · exact Or.inr high.1
  have p25four : (Q 25).take 4=[8,12,10,1] := by
    simpa only [List.take_take] using congrArg (List.take 4) h25
  have fifth25 : a 25 4=1 :=
    getD_from_take (Q 25) [8,12,10,1,1] 5 h25 4 (by decide)
  have history := Terminal25TenOneEarlier.caps_phase25_ten_one_earlier_sixth_profiles
    width rows hc b hb p25four (Or.inl fifth25)
  rcases history with low | high
  · have source : a 24 5=1 ∨ a 24 5=10 := by
      rcases low.2.2.2 with first | second
      · exact first.2
      · have wrong := second.1
        omega
    have paired := caps_A_first_low_profiles width rows hc b hb hw
      low.2.1 low.1 h25 low.2.2.1 source target
    exact ⟨hw,low.2.2.1,paired⟩
  · have sixth24 : a 24 5=10 := by
      rcases high.2.2.2.2 with first | second
      · exact first.2
      · have wrong := second.1
        omega
    have len24 : (Q 24).length=width :=
      (caps_head_data width rows hc (b+24) (by omega)).source_length
    have p24six : (Q 24).take 6=[14,3,18,10,9,10] := by
      rw [take_succ_getD (Q 24) 5 (by omega),high.1]
      change [14,3,18,10,9]++[a 24 5]=_
      rw [sixth24] <;> rfl
    exact False.elim (caps_A_first_high_impossible width rows hc b hb hw
      high.2.1 p24six h25 high.2.2.1 target)

end W20ScalarT240.Terminal31TenNineThirteenAFirstEarlier
