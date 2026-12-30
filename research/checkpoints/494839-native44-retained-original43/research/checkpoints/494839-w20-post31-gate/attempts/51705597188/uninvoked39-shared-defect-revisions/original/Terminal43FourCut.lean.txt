import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps

/-!
The A1 fifth-profile case is incompatible with the SAME original42..46 rows.
The original42 predecessor bounds the actual43 sixth cell. Shared43/44
carry recurrences then force a pair of nines, so moving44 gives actual45
fifth0 and clock0 at45 gives actual46 fifth at most1. B14's already written
actual history requires that fifth to be2 or11 and supplies width at least6.
No separate inward bit, finite census, or forward classification is used.

The stationary/moving output and coordinate helpers are credited copies
or one-coordinate specializations of Terminal42FifthBounds and
Terminal48B14EarlierProfile. List and high-carry helpers are unchanged
attributed copies from Terminal48B14Back / accepted JointPhysical.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal43FourCut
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

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem phase42_four_fifth (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,10,5,4] c=true) :
    e=1 ∨ e=10 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  have hb4 : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  have hb3 : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
  have hb2 : (b+(d+(e+c)/10)/10)/10=0 ∨
      (b+(d+(e+c)/10)/10)/10=1 := by omega
  have hb1 : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
      (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,10,5,4] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 10=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 5=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 4=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rcases hb2 with hn | hn <;> rcases hb1 with hm | hm <;> rw [hm] at e1
    all_goals rw [hn] at hm
    all_goals omega
  have hb' : b=2 ∨ b=11 := by
    rcases ha' with rfl | rfl <;> rcases hb3 with hn | hn <;>
      rcases hb2 with hm | hm <;> simp [hm] at e2
    all_goals rw [hn] at hm
    all_goals omega
  have hd' : d=3 ∨ d=12 := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;> simp [hm] at e3
    all_goals rw [hn] at hm
    all_goals omega
  have hlo2 : a/10≤1 := by omega
  have hlo3 : (b+a/10)/10≤1 := by omega
  rcases hd' with rfl | rfl
  · have hlo4 : (3+(b+a/10)/10)/10=0 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega
  · have hlo4 : (12+(b+a/10)/10)/10=1 := by omega
    rw [hlo4] at e4
    rcases hb4 with hn | hn <;> simp only [hn] at e4 <;> omega

private theorem phase42_small_fifth_sixth_bound
    (a b d e v c : Nat) (dst : List Nat)
    (he : e=1 ∨ e=10) (hv : v≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e,v] dst c=true) :
    dst.getD 5 0≤11 := by
  have h := stationary_output 42 [4,a,b,d,e,v] dst c (by decide) hedge
  have coord : dst.getD 5 0 =
      (v+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(v+c)/10)%10 := by
    rw [←h] <;> rfl
  have hin : (v+c)/10≤1 := by omega
  have high : (e+(v+c)/10)%10≤2 := by
    rcases he with rfl | rfl <;> omega
  have low : (v+(e+(d+(b+a/10)/10)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem phase43_four_one_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,5,4] dst 1=true) :
    dst=[3,6,1,11,9] := by
  have h := stationary_output 43 [11,12,10,5,4] dst 1 (by decide) he
  change [3,6,1,11,9]=dst at h
  exact h.symm

private theorem phase43_four_sixth (v c : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,10,5,4,v] dst c=true) :
    dst.getD 5 0=v%10+(v+c)%10 := by
  have h := stationary_output 43 [11,12,10,5,4,v] dst c (by decide) he
  rw [←h] <;> rfl

private theorem phase44_nine_inlet (dst : List Nat) (c : Nat)
    (hc : c≤1) (he : partialEdgeB 44 [3,6,1,11,9] dst c=true)
    (ht : dst.getD 3 0=2) : c=1 := by
  have h := moving_output 44 [3,6,1,11,9] dst c (by decide) he
  have coord : dst.getD 3 0=(11+(9+c)/10)%10 := by
    rw [←h] <;> rfl
  omega

private theorem coupled_sixth_nines (v c w k : Nat)
    (hv : v≤11) (hc : c≤1) (hk : k≤1)
    (hsource : (v+c)/10=1)
    (houtput : w=v%10+(v+c)%10)
    (htarget : (w+k)/10=1) :
    v=9 ∧ c=1 ∧ w=9 ∧ k=1 := by
  have hv' : v=9 ∨ v=10 ∨ v=11 := by omega
  rcases hv' with rfl | rfl | rfl
  · have hc1 : c=1 := by omega
    rw [hc1] at houtput
    have hw9 : w=9 := by simpa using houtput
    exact ⟨rfl,hc1,hw9,by omega⟩
  · simp only [Nat.mod_self] at houtput
    omega
  · omega

private theorem phase44_two_nines_output (dst : List Nat)
    (he : partialEdgeB 44 [3,6,1,11,9,9] dst 1=true) :
    dst=[9,7,3,2,0] := by
  have h := moving_output 44 [3,6,1,11,9,9] dst 1 (by decide) he
  change [9,7,3,2,0]=dst at h
  exact h.symm

private theorem phase45_zero_fifth_bound (dst : List Nat) (c : Nat)
    (hc : c≤1) (he : partialEdgeB 45 [9,7,3,2,0] dst c=true) :
    dst.getD 4 0≤1 := by
  have h := stationary_output 45 [9,7,3,2,0] dst c (by decide) he
  have coord : dst.getD 4 0=c%10 := by
    rw [←h] <;> rfl
  omega

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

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

/-- The actual six-cell history forces a small fifth coefficient at46.
Every inward carry is the normalization suffix of its own original row. -/
theorem caps_phase43_ten_five_four_one_fifth46_le_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,5,4])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45two : (rows.getD (b+45) []).getD 3 0=2) :
    (rows.getD (b+46) []).getD 4 0≤1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  let a := (Q 42).getD 1 0
  let v := (Q 42).getD 2 0
  let d := (Q 42).getD 3 0
  let e := (Q 42).getD 4 0
  let r := (Q 42).getD 5 0
  let s := (Q 43).getD 5 0
  let w := (Q 44).getD 5 0
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,10,5,4] at h43
  change c 43 5=1 at h43one
  change (Q 45).getD 3 0=2 at h45two
  have head := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
  have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head
  rw [hp] at head
  change (Q 42).getD 0 0=4 at head
  have p42five : (Q 42).take 5=[4,a,v,d,e] := by
    have p := five_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 5=[(Q 42).getD 0 0,a,v,d,e] at p
    rw [head] at p
    exact p
  have edge42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true
    at edge42five
  rw [p42five,h43] at edge42five
  have g42 := partial_bounds 42 _ _ _ edge42five
  have small := phase42_four_fifth a v d e (c 42 5)
    (g42.1 _ (by simp)) (g42.1 _ (by simp))
    (g42.1 _ (by simp)) (g42.1 _ (by simp)) g42.2 edge42five
  have p42six : (Q 42).take 6=[4,a,v,d,e,r] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),p42five] <;> rfl
  have edge42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true
    at edge42six
  rw [p42six] at edge42six
  have g42six := partial_bounds 42 _ _ _ edge42six
  have hs : s≤11 := by
    have h := phase42_small_fifth_sixth_bound a v d e r (c 42 6)
      ((Q 43).take 6) small (g42six.1 _ (by simp)) g42six.2 edge42six
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using h
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43one] at edge43five
  have p44five : (Q 44).take 5=[3,6,1,11,9] :=
    phase43_four_one_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,10,5,4,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : w=s%10+(s+c 43 6)%10 := by
    have h := phase43_four_sixth s (c 43 6) ((Q 44).take 6) edge43six
    simpa only [getD_take_lt (Q 44) 6 5 (by decide)] using h
  have step43 := high_carry_step (b+43) (Q 43) 5
    (by have := hlen 43 (by decide); omega)
  change c 43 5=(s+c 43 6)/10 at step43
  rw [h43one] at step43
  have edge44five := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true
    at edge44five
  rw [p44five] at edge44five
  have g44five := partial_bounds 44 _ _ _ edge44five
  have h44one : c 44 5=1 := phase44_nine_inlet ((Q 45).take 4)
    (c 44 5) g44five.2 edge44five
    (by simpa only [getD_take_lt (Q 45) 4 3 (by decide)] using h45two)
  have edge44six := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true
    at edge44six
  have g44six := partial_bounds 44 _ _ _ edge44six
  have step44 := high_carry_step (b+44) (Q 44) 5
    (by have := hlen 44 (by decide); omega)
  change c 44 5=(w+c 44 6)/10 at step44
  rw [h44one] at step44
  obtain ⟨hs9,hc439,hw9,hc449⟩ := coupled_sixth_nines s (c 43 6) w (c 44 6)
    hs g43six.2 g44six.2 step43.symm output43 step44.symm
  have p44six : (Q 44).take 6=[3,6,1,11,9,9] := by
    rw [take_succ_getD (Q 44) 5 (by have := hlen 44 (by decide); omega),p44five]
    change [3,6,1,11,9,w]=[3,6,1,11,9,9]
    rw [hw9]
  rw [p44six,hc449] at edge44six
  have p45five : (Q 45).take 5=[9,7,3,2,0] :=
    phase44_two_nines_output _ edge44six
  have edge45five := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) hw5
  change partialEdgeB 45 ((Q 45).take 5) ((Q 46).take 5) (c 45 5)=true
    at edge45five
  rw [p45five] at edge45five
  have g45 := partial_bounds 45 _ _ _ edge45five
  have small46 := phase45_zero_fifth_bound ((Q 46).take 5) (c 45 5) g45.2 edge45five
  simpa only [getD_take_lt (Q 46) 5 4 (by decide)] using small46

/-- The A1 alternative in the B14 fifth profile is impossible. Width at least6
and the contradictory actual46 fifth2/11 both come from the SAME B14 history. -/
theorem caps_phase48_b_fourteen_ten_five_four_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,5,4])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45two : (rows.getD (b+45) []).getD 3 0=2) : False := by
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  have small := caps_phase43_ten_five_four_one_fifth46_le_one
    width rows hc hw6 b hb h43 h43one h45two
  omega

#print axioms caps_phase43_ten_five_four_one_fifth46_le_one
#print axioms caps_phase48_b_fourteen_ten_five_four_one_excluded
end W20ScalarT240.Terminal43FourCut
