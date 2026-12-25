import P196.W20ScalarT240.Terminal32ThirdNineBound
import P196.W20ScalarT240.Terminal32SecondOne
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

/-! Original32 third4 forces its fourth coefficient to be at most15.
The SAME30/31/32 history bounds it by16; equality16 has an actual
stationary dual-nine witness at depth4. Consequently the original
moving32 predecessor of actual33[10,5,11] starts[18,1,4,7].
Seven structural helpers and phase31_one_inverse are exact80f313 copies;
four_prefix is an exact82d074 copy. The imported SecondOne and ThirdNine
sources are independently source-reviewed, canonical-pending.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal32FourFifteenBound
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem phase31_one_four_third_inverse (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,z] [18,1,4] c=true) :
    z=11 ∧ c=1 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 0+(10+(z+c)/10)%10=1 at e1
  change (z+1)%10+(z+c)%10=4 at e2
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  have outer : (z+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e1
    · exact bit
  have zne9 : z≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e2
  have large : 10≤z := by omega
  have low : (z+1)%10=z-9 := by omega
  have high : (z+c)%10=z+c-10 := by omega
  rw [low,high] at e2
  exact ⟨by omega,by omega⟩

private theorem phase30_ten_eleven_domains (a z k : Nat)
    (ha : a≤18) (hz : z≤18) (hk : k≤1)
    (e1 : (a+1)%10+(15+(a+(z+k)/10)/10)%10=10)
    (e2 : (z+(a+1)/10)%10+(a+(z+k)/10)%10=11) :
    (a=4 ∨ a=13) ∧ (z=7 ∨ z=16) := by
  have hj : (z+k)/10≤1 := by omega
  have hm : (a+(z+k)/10)/10≤1 := by omega
  have abits : (a+(z+k)/10)/10=0 ∨ (a+(z+k)/10)/10=1 := by omega
  have achoices : a=4 ∨ a=13 := by
    rcases abits with bit | bit <;> simp [bit] at e1 <;> omega
  have zbits : (z+k)/10=0 ∨ (z+k)/10=1 := by omega
  have zchoices : z=7 ∨ z=16 := by
    rcases achoices with ha4 | ha13
    · rw [ha4] at e2
      rcases zbits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [ha13] at e2
      rcases zbits with bit | bit <;> simp [bit] at e2 <;> omega
  exact ⟨achoices,zchoices⟩

private theorem phase30_eleven_fourth_bound (a z w c T : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z,w] [8,10,11,T] c=true) :
    T≤17 ∧ (T=17 → z=7 ∧ w=9 ∧ c=1) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (a+1)%10+(15+(a+(z+(w+c)/10)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+(w+c)/10)/10)%10=11 at e2
  change (w+(z+(a+1)/10)/10)%10+(z+(w+c)/10)%10=T at e3
  have hk : (w+c)/10≤1 := by omega
  have domains := phase30_ten_eleven_domains a z ((w+c)/10)
    ha hz hk e1 e2
  have haBit : (a+1)/10≤1 := by omega
  rcases domains.2 with hz7 | hz16
  · have lowz : (z+(a+1)/10)/10=0 := by omega
    rw [lowz,hz7] at e3
    change w%10+(7+(w+c)/10)%10=T at e3
    rw [Nat.mod_eq_of_lt (show 7+(w+c)/10<10 by omega)] at e3
    have low : w%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h17
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit,h17] at e3
      omega
    · simp [bit,h17] at e3
      have hw9 : w=9 := by omega
      have hc1 : c=1 := by
        rw [hw9] at bit
        omega
      exact ⟨hz7,hw9,hc1⟩
  · have lowz : (z+(a+1)/10)/10=1 := by omega
    rw [lowz,hz16] at e3
    change (w+1)%10+(16+(w+c)/10)%10=T at e3
    have high : (16+(w+c)/10)%10≤7 := by
      have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
      rcases bits with bit | bit <;> simp [bit]
    have low : (w+1)%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro h17
    omega

private theorem phase31_eleven_fourth_bound (w c T : Nat)
    (hw : w≤17) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,11,w] [18,1,4,T] c=true) :
    T≤16 ∧ (T=16 → w=17 ∧ c=1) := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 2+(11+(w+c)/10)%10=4 at e2
  change (w+1)%10+(w+c)%10=T at e3
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have outer : (w+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  by_cases hw9 : w=9
  · have hc1 : c=1 := by omega
    simp [hw9,hc1] at e3
    refine ⟨by omega,?_⟩
    intro h16
    omega
  · have large : 10≤w := by omega
    have low : (w+1)%10=w-9 := by omega
    have high : (w+c)%10=w+c-10 := by omega
    rw [low,high] at e3
    refine ⟨by omega,?_⟩
    intro h16
    exact ⟨by omega,by omega⟩

private theorem phase30_seven_nine_low_zero (a : Nat) (ha : a≤18) :
    (norm [15,a,7,9] 1).2=0 := by
  have hb : (a+1)/10≤1 := by omega
  have hz : (7+(a+1)/10)/10=0 := by omega
  change (9+(7+(a+1)/10)/10)/10=0
  rw [hz] <;> rfl

private theorem phase32_five_eleven_small_fourth_inverse (r c : Nat)
    (hr : r≤15) (hc : c≤1)
    (he : partialEdgeB 32 [18,1,4,r] [10,5,11] c=true) :
    r=7 := by
  have e2 := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 32 _ _ _ (by decide) he)
  change r%10+(4+(r+c)/10)%10=11 at e2
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e2 <;> omega

/-- When the actual32 third coefficient is4, its fourth is at most15.
The discarded equality16 has a SAME30/31 stationary dual-nine witness. -/
theorem caps_phase32_third_four_fourth_le_fifteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+32) []).getD 2 0=4) :
    (rows.getD (b+32) []).getD 3 0≤15 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 32 2=4 at hthird
  change a 32 3≤15
  have h32one := Terminal32SecondOne.caps_phase32_second_eq_one width rows hc b hb
  change a 32 1=1 at h32one
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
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
  have p32three : (Q 32).take 3=[18,1,4] := by
    have hh := three_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 3=[a 32 0,a 32 1,a 32 2] at hh
    simpa only [head32,h32one,hthird] using hh
  have p32four : (Q 32).take 4=[18,1,4,a 32 3] := by
    have hh := four_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 4=[a 32 0,a 32 1,a 32 2,a 32 3] at hh
    simpa only [head32,h32one,hthird] using hh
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
  have e31three := caps_window_partial_edge width rows hc b hb
    31 (by decide) 3 (by decide) hw3
  change partialEdgeB 31 ((Q 31).take 3) ((Q 32).take 3) (c 31 3)=true at e31three
  rw [p31three,p32three] at e31three
  have g31three := partial_bounds 31 _ _ _ e31three
  obtain ⟨h31eleven,h31actual3⟩ := phase31_one_four_third_inverse
    (a 31 2) (c 31 3) (g31three.1 _ (by simp)) g31three.2 e31three
  have p31four : (Q 31).take 4=[8,10,11,a 31 3] := by
    have hh := four_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 4=[a 31 0,a 31 1,a 31 2,a 31 3] at hh
    simpa only [head31,h31ten,h31eleven] using hh
  have p30four : (Q 30).take 4=[15,a 30 1,a 30 2,a 30 3] := by
    have hh := four_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 4=[a 30 0,a 30 1,a 30 2,a 30 3] at hh
    simpa only [head30] using hh
  have e30four := caps_window_partial_edge width rows hc b hb
    30 (by decide) 4 (by decide) hw4
  change partialEdgeB 30 ((Q 30).take 4) ((Q 31).take 4) (c 30 4)=true at e30four
  rw [p30four,p31four] at e30four
  have g30four := partial_bounds 30 _ _ _ e30four
  have h30a : a 30 1≤18 := g30four.1 _ (by simp)
  have bound30 := phase30_eleven_fourth_bound
    (a 30 1) (a 30 2) (a 30 3) (c 30 4) (a 31 3)
    h30a (g30four.1 _ (by simp)) (g30four.1 _ (by simp)) g30four.2 e30four
  have e31four := caps_window_partial_edge width rows hc b hb
    31 (by decide) 4 (by decide) hw4
  change partialEdgeB 31 ((Q 31).take 4) ((Q 32).take 4) (c 31 4)=true at e31four
  rw [p31four,p32four] at e31four
  have g31four := partial_bounds 31 _ _ _ e31four
  have bound31 := phase31_eleven_fourth_bound
    (a 31 3) (c 31 4) (a 32 3) bound30.1 g31four.2 e31four
  apply Classical.byContradiction
  intro hlarge
  have h32sixteen : a 32 3=16 := by omega
  obtain ⟨h31seventeen,h31actual4⟩ := bound31.2 h32sixteen
  obtain ⟨h30seven,h30nine,h30actual4⟩ := bound30.2 h31seventeen
  have lowzero : lowCarry (b+30) (Q 30) 4=0 := by
    change (norm ((Q 30).take 4) (leftLow (b+30) (cut (b+30)))).2=0
    rw [p30four,h30seven,h30nine,ports.2.2.2.1]
    exact phase30_seven_nine_low_zero (a 30 1) h30a
  have actualEdge := caps_edge_at width rows hc (b+30) (by omega)
  have next : (b+30+1)%240=b+31 := by omega
  rw [next] at actualEdge
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+30) (b+31) (Q 30) (Q 31) 4 actualEdge
    ports.2.2.2.2.1 ports.2.2.2.2.2 (by decide) hw4
    h30nine lowzero h30actual4 h31actual4

/-- Actual33 first-three prefix[10,5,11] has the fixed SAME32
four-cell predecessor[18,1,4,7]. No A-family premise is required. -/
theorem caps_phase33_five_eleven_predecessor_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h33 : (rows.getD (b+33) []).take 3=[10,5,11]) :
    (rows.getD (b+32) []).take 4=[18,1,4,7] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 33).take 3=[10,5,11] at h33
  change (Q 32).take 4=[18,1,4,7]
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen : (Q 32).length=width :=
    (caps_head_data width rows hc (b+32) (by omega)).source_length
  have hsecond : a 33 1=5 := by
    have hh := congrArg (fun P : List Nat => P.getD 1 0) h33
    change ((Q 33).take 3).getD 1 0=5 at hh
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 1<3)] at hh
    exact hh
  have p32three :=
    Terminal32ThirdNineBound.caps_phase33_second_five_predecessor_three
      width rows hc b hb hsecond
  change (Q 32).take 3=[18,1,4] at p32three
  have hthird : a 32 2=4 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) p32three
    change ((Q 32).take 3).getD 2 0=4 at hh
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<3)] at hh
    exact hh
  have hbound := caps_phase32_third_four_fourth_le_fifteen
    width rows hc b hb hthird
  change a 32 3≤15 at hbound
  have p32four : (Q 32).take 4=[18,1,4,a 32 3] := by
    rw [take_succ_getD (Q 32) 3 (by omega),p32three] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 4 (by decide) hw4
  change partialEdgeB 32 ((Q 32).take 4) ((Q 33).take 3) (c 32 4)=true at e32
  rw [p32four,h33] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have hseven := phase32_five_eleven_small_fourth_inverse
    (a 32 3) (c 32 4) hbound g32.2 e32
  simpa only [hseven] using p32four

#print axioms caps_phase32_third_four_fourth_le_fifteen
#print axioms caps_phase33_five_eleven_predecessor_four
end W20ScalarT240.Terminal32FourFifteenBound
