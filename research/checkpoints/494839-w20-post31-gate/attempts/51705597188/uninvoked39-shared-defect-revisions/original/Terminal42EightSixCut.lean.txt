import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFour
import P196.W20ScalarT240.MovingNineTail

/-!
Original42 cannot begin [4,8,6]. This is independent of the B2 history.
The SAME original41 predecessor must begin [2,4,3] with actual H41(3)=0.
The SAME moving40 predecessor then begins [2,0,13,9] with L40(4)=1
and H40(4)=0. The accepted moving nine-tail obstruction applies at depth4.
Physical/list helpers are credited copies from the prior actual-prefix
adapters and JointPhysical. No prefix census or generic induction is repeated.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal42EightSixCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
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

private theorem coordinates41 (a z c : Nat) (dst : List Nat)
    (he : partialEdgeB 41 [2,a,z] dst c=true) :
    dst.getD 0 0=2+(2+(a+(z+c)/10)/10)%10 ∧
    dst.getD 1 0=a%10+(a+(z+c)/10)%10 ∧
    dst.getD 2 0=(z+a/10)%10+(z+c)%10 := by
  have h := stationary_output 41 [2,a,z] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem predecessor41 (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a,z] [4,8,6] c=true) :
    a=4 ∧ z=3 ∧ c=0 := by
  have h2 : (z+c)/10≤1 := by omega
  have h1 : (a+(z+c)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2⟩ := coordinates41 a z c [4,8,6] he
  change 4=2+(2+(a+(z+c)/10)/10)%10 at e0
  change 8=a%10+(a+(z+c)/10)%10 at e1
  change 6=(z+a/10)%10+(z+c)%10 at e2
  have hsmall : 2+(a+(z+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e0
  have h10 : (a+(z+c)/10)/10=0 := by omega
  have hasum : a+(z+c)/10<10 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9,Nat.mod_eq_of_lt hasum] at e1
  have ha4 : a=4 := by omega
  have h20 : (z+c)/10=0 := by omega
  have hzsum : z+c<10 := by omega
  rw [ha4] at e2
  change 6=z%10+(z+c)%10 at e2
  rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt hzsum] at e2
  exact ⟨ha4,by omega,by omega⟩

private theorem coordinates40 (a z d c : Nat) (dst : List Nat)
    (he : partialEdgeB 40 [2,a,z,d] dst c=true) :
    dst.getD 0 0=a%10+(2+(a+(z+(d+c)/10)/10)/10)%10 ∧
    dst.getD 1 0=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 ∧
    dst.getD 2 0=(d+(z+a/10)/10)%10+(z+(d+c)/10)%10 := by
  have h := moving_output 40 [2,a,z,d] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl⟩

private theorem predecessor40 (a z d c : Nat)
    (ha : a≤18) (hz : z≤18) (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z,d] [2,4,3] c=true) :
    a=0 ∧ z=13 ∧ d=9 ∧ c=0 := by
  have h3 : (d+c)/10≤1 := by omega
  have h2 : (z+(d+c)/10)/10≤1 := by omega
  have h1 : (a+(z+(d+c)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2⟩ := coordinates40 a z d c [2,4,3] he
  change 2=a%10+(2+(a+(z+(d+c)/10)/10)/10)%10 at e0
  change 4=(z+a/10)%10+(a+(z+(d+c)/10)/10)%10 at e1
  change 3=(d+(z+a/10)/10)%10+(z+(d+c)/10)%10 at e2
  have hsmall : 2+(a+(z+(d+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e0
  have h10 : (a+(z+(d+c)/10)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at e0
  have ha0 : a=0 := by omega
  rw [ha0] at e1
  change 4=z%10+((z+(d+c)/10)/10)%10 at e1
  rw [Nat.mod_eq_of_lt (show (z+(d+c)/10)/10<10 by omega)] at e1
  have hzshape : z=4 ∨ z=13 := by
    have hbit : (z+(d+c)/10)/10=0 ∨ (z+(d+c)/10)/10=1 := by omega
    rcases hbit with hn | hn <;> rw [hn] at e1 <;> omega
  rcases hzshape with hz4 | hz13
  · rw [ha0,hz4] at e2
    change 3=d%10+(4+(d+c)/10)%10 at e2
    rw [Nat.mod_eq_of_lt (show 4+(d+c)/10<10 by omega)] at e2
    omega
  · rw [ha0,hz13] at e2
    change 3=(d+1)%10+(13+(d+c)/10)%10 at e2
    have hmod : (13+(d+c)/10)%10=3+(d+c)/10 := by omega
    rw [hmod] at e2
    have h30 : (d+c)/10=0 := by omega
    have hdsum : d+c<10 := by omega
    have hd9 : d=9 := by omega
    exact ⟨ha0,hz13,hd9,by omega⟩

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- This exclusion is under original capsB alone, independent of B2 or B14. -/
theorem caps_phase42_eight_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+42) []).take 3≠[4,8,6] := by
  intro h42
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  let a41 := (Q 41).getD 1 0
  let z41 := (Q 41).getD 2 0
  let a40 := (Q 40).getD 1 0
  let z40 := (Q 40).getD 2 0
  let d40 := (Q 40).getD 3 0
  change (Q 42).take 3=[4,8,6] at h42
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have hlen (j : Nat) (hj : j≤42) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have head41 := caps_head_eq_bulk_outside_exceptions width rows hc (b+41)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk41 : (leftRow (b+41)).getD (cut (b+41)%20) 0=2 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head41
  rw [bulk41] at head41
  change (Q 41).getD 0 0=2 at head41
  have p41 : (Q 41).take 3=[2,a41,z41] := by
    have h := three_prefix (Q 41) (by have := hlen 41 (by decide); omega)
    change (Q 41).take 3=[(Q 41).getD 0 0,a41,z41] at h
    rw [head41] at h
    exact h
  have edge41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 3 (by decide) hw3
  change partialEdgeB 41 ((Q 41).take 3) ((Q 42).take 3) (c 41 3)=true at edge41
  rw [p41,h42] at edge41
  have g41 := partial_bounds 41 _ _ _ edge41
  obtain ⟨ha4,hz3,hc41⟩ := predecessor41 a41 z41 (c 41 3)
    (g41.1 _ (by simp)) (g41.1 _ (by simp)) g41.2 edge41
  have exact41 : (Q 41).take 3=[2,4,3] := by
    simpa only [ha4,hz3] using p41
  have head40 := caps_head_eq_bulk_outside_exceptions width rows hc (b+40)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk40 : (leftRow (b+40)).getD (cut (b+40)%20) 0=2 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head40
  rw [bulk40] at head40
  change (Q 40).getD 0 0=2 at head40
  have p40 : (Q 40).take 4=[2,a40,z40,d40] := by
    have h := four_prefix (Q 40) (by have := hlen 40 (by decide); omega)
    change (Q 40).take 4=[(Q 40).getD 0 0,a40,z40,d40] at h
    rw [head40] at h
    exact h
  have edge40 := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) hw4
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at edge40
  rw [p40,exact41] at edge40
  have g40 := partial_bounds 40 _ _ _ edge40
  obtain ⟨ha0,hz13,hd9,hc40⟩ := predecessor40 a40 z40 d40 (c 40 4)
    (g40.1 _ (by simp)) (g40.1 _ (by simp)) (g40.1 _ (by simp)) g40.2 edge40
  have exact40 : (Q 40).take 4=[2,0,13,9] := by
    simpa only [ha0,hz13,hd9] using p40
  have ports : clock (b+40)=1 ∧ advance (b+40)=1 ∧
      leftLow (b+40) (cut (b+40))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low : lowCarry (b+40) (Q 40) 4=1 := by
    unfold lowCarry
    rw [exact40,ports.2.2] <;> rfl
  have full := caps_edge_at width rows hc (b+40) (by omega)
  have hindex : (b+40+1)%240=b+41 := by omega
  rw [hindex] at full
  change edgeB width (b+40) (Q 40) (Q 41)=true at full
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+40) (b+41) (Q 40) (Q 41) 4 full ports.1 ports.2.1
    (by decide) hw4 hd9 low hc40 hc41

#print axioms caps_phase42_eight_six_excluded
end W20ScalarT240.Terminal42EightSixCut
