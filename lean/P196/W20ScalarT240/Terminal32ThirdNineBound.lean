import P196.W20ScalarT240.Terminal32SecondOne
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

/-! Original32 third coefficient is at most9. The SAME30/31/32 history
first bounds it by10; equality10 forces the accepted stationary dual-nine
contradiction on actual30/31 at depth3. Actual33 second5 then fixes
the SAME32 first-three prefix[18,1,4], without an A-family premise.
Five structural helpers are exact credited1cb96 copies; three_prefix is
from82d074 and caps_edge_at from3baab936.
Terminal32SecondOne is source-reviewed but canonical-pending.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal32ThirdNineBound
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem phase31_one_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,a] [18,1] c=true) :
    a=10 ∧ c=1 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 9+(8+(a+c)/10)%10=18 at e0
  change a%10+(a+c)%10=1 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have outer : (a+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have anine : a≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e1
  have large : 10≤a := by omega
  have low : a%10=a-10 := by omega
  have high : (a+c)%10=a+c-10 := by omega
  rw [low,high] at e1
  exact ⟨by omega,by omega⟩

private theorem phase30_ten_third_bound (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z] [8,10,T] c=true) :
    T≤14 ∧ (T=14 → a=4 ∧ z=9 ∧ c=1) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a+1)%10+(15+(a+(z+c)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=T at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have choices : a=4 ∨ a=13 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  rcases choices with ha4 | ha13
  · rw [ha4] at e2
    change z%10+(4+(z+c)/10)%10=T at e2
    rw [Nat.mod_eq_of_lt (show 4+(z+c)/10<10 by omega)] at e2
    have low : z%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h14
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit,h14] at e2
      omega
    · simp [bit,h14] at e2
      have hz9 : z=9 := by omega
      have hc1 : c=1 := by
        rw [hz9] at bit
        omega
      exact ⟨ha4,hz9,hc1⟩
  · rw [ha13] at e2
    change (z+1)%10+(13+(z+c)/10)%10=T at e2
    have high : (13+(z+c)/10)%10≤4 := by
      have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
      rcases bits with bit | bit <;> simp [bit]
    have low : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h14
    omega

private theorem phase31_ten_third_bound (z c T : Nat)
    (hz : z≤14) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,z] [18,1,T] c=true) :
    T≤10 ∧ (T=10 → z=14 ∧ c=1) := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 0+(10+(z+c)/10)%10=1 at e1
  change (z+1)%10+(z+c)%10=T at e2
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  have outer : (z+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e1
    · exact bit
  by_cases hz9 : z=9
  · have hc1 : c=1 := by omega
    simp [hz9,hc1] at e2
    refine ⟨by omega,?_⟩
    intro h10
    omega
  · have large : 10≤z := by omega
    have low : (z+1)%10=z-9 := by omega
    have high : (z+c)%10=z+c-10 := by omega
    rw [low,high] at e2
    refine ⟨by omega,?_⟩
    intro h10
    exact ⟨by omega,by omega⟩

private theorem phase32_small_third_five_inverse (q c : Nat)
    (hq : q≤9) (hc : c≤1)
    (he : partialEdgeB 32 [18,1,q] [10,5] c=true) :
    q=4 := by
  have e1 := congrArg (fun P : List Nat => P.getD 1 0)
    (moving_output 32 _ _ _ (by decide) he)
  change q%10+(1+(q+c)/10)%10=5 at e1
  rw [Nat.mod_eq_of_lt (show q<10 by omega)] at e1
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

/-- Original caps force the actual32 third coefficient to be at most9.
Equality in the intermediate bound10 has the SAME30/31 dual-nine witness. -/
theorem caps_phase32_third_le_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+32) []).getD 2 0≤9 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 32 2≤9
  have h32one := Terminal32SecondOne.caps_phase32_second_eq_one width rows hc b hb
  change a 32 1=1 at h32one
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 30≤s) (hs1 : s≤32) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 ∧
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      leftLow (b+30) (cut (b+30))=1 ∧
      clock (b+30)=1 ∧ advance (b+30)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.1
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.2.2.1
  have p32two : (Q 32).take 2=[18,1] := by
    have hh := two_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 2=[a 32 0,a 32 1] at hh
    simpa only [head32,h32one] using hh
  have p32three : (Q 32).take 3=[18,1,a 32 2] := by
    have hh := three_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 3=[a 32 0,a 32 1,a 32 2] at hh
    simpa only [head32,h32one] using hh
  have p31two : (Q 31).take 2=[8,a 31 1] := by
    have hh := two_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 2=[a 31 0,a 31 1] at hh
    simpa only [head31] using hh
  have e31two := caps_window_partial_edge width rows hc b hb
    31 (by decide) 2 (by decide) hw2
  change partialEdgeB 31 ((Q 31).take 2) ((Q 32).take 2) (c 31 2)=true at e31two
  rw [p31two,p32two] at e31two
  have g31two := partial_bounds 31 _ _ _ e31two
  obtain ⟨h31ten,h31actual2⟩ := phase31_one_inverse (a 31 1) (c 31 2)
    (g31two.1 _ (by simp)) g31two.2 e31two
  have p31three : (Q 31).take 3=[8,10,a 31 2] := by
    have hh := three_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 3=[a 31 0,a 31 1,a 31 2] at hh
    simpa only [head31,h31ten] using hh
  have p30three : (Q 30).take 3=[15,a 30 1,a 30 2] := by
    have hh := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at hh
    simpa only [head30] using hh
  have e30three := caps_window_partial_edge width rows hc b hb
    30 (by decide) 3 (by decide) hw3
  change partialEdgeB 30 ((Q 30).take 3) ((Q 31).take 3) (c 30 3)=true at e30three
  rw [p30three,p31three] at e30three
  have g30three := partial_bounds 30 _ _ _ e30three
  have bound30 := phase30_ten_third_bound
    (a 30 1) (a 30 2) (c 30 3) (a 31 2)
    (g30three.1 _ (by simp)) (g30three.1 _ (by simp)) g30three.2 e30three
  have e31three := caps_window_partial_edge width rows hc b hb
    31 (by decide) 3 (by decide) hw3
  change partialEdgeB 31 ((Q 31).take 3) ((Q 32).take 3) (c 31 3)=true at e31three
  rw [p31three,p32three] at e31three
  have g31three := partial_bounds 31 _ _ _ e31three
  have bound31 := phase31_ten_third_bound
    (a 31 2) (c 31 3) (a 32 2) bound30.1 g31three.2 e31three
  apply Classical.byContradiction
  intro hlarge
  have h32ten : a 32 2=10 := by omega
  obtain ⟨h31fourteen,h31actual3⟩ := bound31.2 h32ten
  obtain ⟨h30four,h30nine,h30actual3⟩ := bound30.2 h31fourteen
  have lowzero : lowCarry (b+30) (Q 30) 3=0 := by
    change (norm ((Q 30).take 3) (leftLow (b+30) (cut (b+30)))).2=0
    rw [p30three,h30four,h30nine,ports.2.2.2.1] <;> rfl
  have actualEdge := caps_edge_at width rows hc (b+30) (by omega)
  have next : (b+30+1)%240=b+31 := by omega
  rw [next] at actualEdge
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+30) (b+31) (Q 30) (Q 31) 3 actualEdge
    ports.2.2.2.2.1 ports.2.2.2.2.2 (by decide) hw3
    h30nine lowzero h30actual3 h31actual3

/-- With actual33 second5, the SAME32 predecessor first-three prefix is fixed.
This composes the generic actual32 second and third bounds with one physical
moving32 depth3 projection; no A-family premise is added. -/
theorem caps_phase33_second_five_predecessor_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h33 : (rows.getD (b+33) []).getD 1 0=5) :
    (rows.getD (b+32) []).take 3=[18,1,4] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 33 1=5 at h33
  change (Q 32).take 3=[18,1,4]
  have h32one := Terminal32SecondOne.caps_phase32_second_eq_one width rows hc b hb
  have h32bound := caps_phase32_third_le_nine width rows hc b hb
  change a 32 1=1 at h32one
  change a 32 2≤9 at h32bound
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤33) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 32≤s) (hs1 : s≤33) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2
  have p32three : (Q 32).take 3=[18,1,a 32 2] := by
    have hh := three_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 3=[a 32 0,a 32 1,a 32 2] at hh
    simpa only [head32,h32one] using hh
  have p33two : (Q 33).take 2=[10,5] := by
    have hh := two_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 2=[a 33 0,a 33 1] at hh
    simpa only [head33,h33] using hh
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 3 (by decide) hw3
  change partialEdgeB 32 ((Q 32).take 3) ((Q 33).take 2) (c 32 3)=true at e32
  rw [p32three,p33two] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have hfour := phase32_small_third_five_inverse (a 32 2) (c 32 3)
    h32bound g32.2 e32
  simpa only [hfour] using p32three

#print axioms caps_phase32_third_le_nine
#print axioms caps_phase33_second_five_predecessor_three
end W20ScalarT240.Terminal32ThirdNineBound
