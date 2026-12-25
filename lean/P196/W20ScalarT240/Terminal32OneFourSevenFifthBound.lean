import P196.W20ScalarT240.Terminal32FourFifteenBound
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Original32[18,1,4,7] has fifth9 or at least11.
The SAME30/31 physical history bounds actual31 fifth below by5; its
actual zero high quotient gives the fifth32 domain, retaining9/c0.
Actual33[10,5,11,11] consequently fixes SAME32[18,1,4,7,13]
and SAME31[8,10,11,13,6] with actualH31(5)=0.
Ten copied structural/arithmetic declarations are exact137cd64 copies;
five_prefix is an exact82d074 copy. The imported FourFifteen source
is independently source-reviewed but canonical-pending.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal32OneFourSevenFifthBound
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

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

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem phase31_one_four_seven_fourth_inverse (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,11,w] [18,1,4,7] c=true) :
    w=13 ∧ c=0 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 2+(11+(w+c)/10)%10=4 at e2
  change (w+1)%10+(w+c)%10=7 at e3
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have outer : (w+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have wne9 : w≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e3
  have large : 10≤w := by omega
  have low : (w+1)%10=w-9 := by omega
  have high : (w+c)%10=w+c-10 := by omega
  rw [low,high] at e3
  exact ⟨by omega,by omega⟩

private theorem phase30_thirteen_fifth_lower (a z w v c T : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z,w,v] [8,10,11,13,T] c=true) :
    5≤T := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change (a+1)%10+(15+(a+(z+(w+(v+c)/10)/10)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+(w+(v+c)/10)/10)/10)%10=11 at e2
  change (w+(z+(a+1)/10)/10)%10+(z+(w+(v+c)/10)/10)%10=13 at e3
  change (v+(w+(z+(a+1)/10)/10)/10)%10+(w+(v+c)/10)%10=T at e4
  have hk : (v+c)/10≤1 := by omega
  have hj : (w+(v+c)/10)/10≤1 := by omega
  have domains := phase30_ten_eleven_domains a z ((w+(v+c)/10)/10)
    ha hz hj e1 e2
  have haBit : (a+1)/10≤1 := by omega
  have hzBit : (z+(a+1)/10)/10≤1 := by omega
  have jbits : (w+(v+c)/10)/10=0 ∨ (w+(v+c)/10)/10=1 := by omega
  have wchoices : w=6 ∨ w=15 := by
    rcases domains.2 with hz7 | hz16
    · have lowz : (z+(a+1)/10)/10=0 := by omega
      rw [lowz,hz7] at e3
      rcases jbits with bit | bit <;> simp [bit] at e3 <;> omega
    · have lowz : (z+(a+1)/10)/10=1 := by omega
      rw [lowz,hz16] at e3
      rcases jbits with bit | bit <;> simp [bit] at e3 <;> omega
  rcases wchoices with hw6 | hw15
  · have loww : (w+(z+(a+1)/10)/10)/10=0 := by omega
    rw [loww,hw6] at e4
    rw [Nat.mod_eq_of_lt (show 6+(v+c)/10<10 by omega)] at e4
    omega
  · have loww : (w+(z+(a+1)/10)/10)/10=1 := by omega
    rw [loww,hw15] at e4
    have high : 5≤(15+(v+c)/10)%10 := by
      have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
      rcases bits with bit | bit <;> simp [bit]
    omega

private theorem phase31_thirteen_fifth_domain (v c T : Nat)
    (hv : v≤18) (hlower : 5≤v) (hc : c≤1)
    (he : partialEdgeB 31 [8,10,11,13,v] [18,1,4,7,T] c=true) :
    (T=9 ∨ 11≤T) ∧ (T=13 → v=6 ∧ c=0) := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 4+(13+(v+c)/10)%10=7 at e3
  change (v+1)%10+(v+c)%10=T at e4
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  have outer : (v+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have small : v+c<10 := by omega
  by_cases hv9 : v=9
  · have hc0 : c=0 := by omega
    have hT9 : T=9 := by
      simp [hv9,hc0] at e4
      omega
    refine ⟨Or.inl hT9,?_⟩
    intro h13
    omega
  · have plus : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt plus,Nat.mod_eq_of_lt small] at e4
    refine ⟨Or.inr (by omega),?_⟩
    intro h13
    exact ⟨by omega,by omega⟩

private theorem phase32_five_eleven_eleven_fifth_choices (s c : Nat)
    (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,1,4,7,s] [10,5,11,11] c=true) :
    s=4 ∨ s=13 := by
  have e3 := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 32 _ _ _ (by decide) he)
  change s%10+(7+(s+c)/10)%10=11 at e3
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e3 <;> omega

private theorem one_four_seven_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h32 : (rows.getD (b+32) []).take 4=[18,1,4,7]) :
    (rows.getD (b+31) []).take 4=[8,10,11,13] ∧
    highCarry (b+31) (rows.getD (b+31) []) 4=0 ∧
    5≤(rows.getD (b+31) []).getD 4 0 ∧
    ((rows.getD (b+32) []).getD 4 0=9 ∨
      11≤(rows.getD (b+32) []).getD 4 0) ∧
    ((rows.getD (b+32) []).getD 4 0=13 →
      (rows.getD (b+31) []).getD 4 0=6 ∧
      highCarry (b+31) (rows.getD (b+31) []) 5=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 32).take 4=[18,1,4,7] at h32
  change (Q 31).take 4=[8,10,11,13] ∧ c 31 4=0 ∧
    5≤a 31 4 ∧ (a 32 4=9 ∨ 11≤a 32 4) ∧
    (a 32 4=13 → a 31 4=6 ∧ c 31 5=0)
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 30≤s) (hs1 : s≤31) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2
  have p32two : (Q 32).take 2=[18,1] := by
    have hh := congrArg (fun P : List Nat => P.take 2) h32
    simpa only [List.take_take] using hh
  have p32three : (Q 32).take 3=[18,1,4] := by
    have hh := congrArg (fun P : List Nat => P.take 3) h32
    simpa only [List.take_take] using hh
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
  have e31four := caps_window_partial_edge width rows hc b hb
    31 (by decide) 4 (by decide) hw4
  change partialEdgeB 31 ((Q 31).take 4) ((Q 32).take 4) (c 31 4)=true at e31four
  rw [p31four,h32] at e31four
  have g31four := partial_bounds 31 _ _ _ e31four
  obtain ⟨h31thirteen,h31actual4⟩ := phase31_one_four_seven_fourth_inverse
    (a 31 3) (c 31 4) (g31four.1 _ (by simp)) g31four.2 e31four
  have exact31four : (Q 31).take 4=[8,10,11,13] := by
    simpa only [h31thirteen] using p31four
  have p31five : (Q 31).take 5=[8,10,11,13,a 31 4] := by
    rw [take_succ_getD (Q 31) 4 (by have := hlen 31 (by decide); omega),
      exact31four] <;> rfl
  have p30five : (Q 30).take 5=[15,a 30 1,a 30 2,a 30 3,a 30 4] := by
    have hh := five_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 5=[a 30 0,a 30 1,a 30 2,a 30 3,a 30 4] at hh
    simpa only [head30] using hh
  have e30five := caps_window_partial_edge width rows hc b hb
    30 (by decide) 5 (by decide) hw5
  change partialEdgeB 30 ((Q 30).take 5) ((Q 31).take 5) (c 30 5)=true at e30five
  rw [p30five,p31five] at e30five
  have g30five := partial_bounds 30 _ _ _ e30five
  have lower := phase30_thirteen_fifth_lower
    (a 30 1) (a 30 2) (a 30 3) (a 30 4) (c 30 5) (a 31 4)
    (g30five.1 _ (by simp)) (g30five.1 _ (by simp))
    (g30five.1 _ (by simp)) (g30five.1 _ (by simp)) g30five.2 e30five
  have p32five : (Q 32).take 5=[18,1,4,7,a 32 4] := by
    rw [take_succ_getD (Q 32) 4 (by have := hlen 32 (by decide); omega),h32] <;> rfl
  have e31five := caps_window_partial_edge width rows hc b hb
    31 (by decide) 5 (by decide) hw5
  change partialEdgeB 31 ((Q 31).take 5) ((Q 32).take 5) (c 31 5)=true at e31five
  rw [p31five,p32five] at e31five
  have g31five := partial_bounds 31 _ _ _ e31five
  have fifth := phase31_thirteen_fifth_domain
    (a 31 4) (c 31 5) (a 32 4) (g31five.1 _ (by simp)) lower g31five.2 e31five
  exact ⟨exact31four,h31actual4,lower,fifth.1,fifth.2⟩

/-- The original32 prefix[18,1,4,7] retains the9 wrap and otherwise
has fifth at least11, by the SAME30/31 predecessor lower bound. -/
theorem caps_phase32_one_four_seven_fifth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h32 : (rows.getD (b+32) []).take 4=[18,1,4,7]) :
    (rows.getD (b+32) []).getD 4 0=9 ∨
      11≤(rows.getD (b+32) []).getD 4 0 := by
  obtain ⟨_,_,_,domain,_⟩ := one_four_seven_history width rows hc b hb h32
  exact domain

/-- Original33[10,5,11,11] fixes both actual32 and actual31 five-cell
predecessors, including the SAME actual31 depth5 inward carry. -/
theorem caps_phase33_five_eleven_eleven_predecessors_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h33 : (rows.getD (b+33) []).take 4=[10,5,11,11]) :
    (rows.getD (b+32) []).take 5=[18,1,4,7,13] ∧
    (rows.getD (b+31) []).take 5=[8,10,11,13,6] ∧
    highCarry (b+31) (rows.getD (b+31) []) 5=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 33).take 4=[10,5,11,11] at h33
  change (Q 32).take 5=[18,1,4,7,13] ∧
    (Q 31).take 5=[8,10,11,13,6] ∧ c 31 5=0
  have h33three : (Q 33).take 3=[10,5,11] := by
    have hh := congrArg (fun P : List Nat => P.take 3) h33
    simpa only [List.take_take] using hh
  have p32four := Terminal32FourFifteenBound.caps_phase33_five_eleven_predecessor_four
    width rows hc b hb h33three
  change (Q 32).take 4=[18,1,4,7] at p32four
  obtain ⟨p31four,h314,lower,domain,exact13⟩ :=
    one_four_seven_history width rows hc b hb p32four
  change (Q 31).take 4=[8,10,11,13] at p31four
  change a 32 4=9 ∨ 11≤a 32 4 at domain
  change a 32 4=13 → a 31 4=6 ∧ c 31 5=0 at exact13
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤32) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p32five : (Q 32).take 5=[18,1,4,7,a 32 4] := by
    rw [take_succ_getD (Q 32) 4 (by have := hlen 32 (by decide); omega),
      p32four] <;> rfl
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 5 (by decide) hw5
  change partialEdgeB 32 ((Q 32).take 5) ((Q 33).take 4) (c 32 5)=true at e32
  rw [p32five,h33] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have choices := phase32_five_eleven_eleven_fifth_choices
    (a 32 4) (c 32 5) (g32.1 _ (by simp)) g32.2 e32
  have h13 : a 32 4=13 := by omega
  obtain ⟨h31six,h315⟩ := exact13 h13
  have exact32 : (Q 32).take 5=[18,1,4,7,13] := by
    simpa only [h13] using p32five
  have exact31 : (Q 31).take 5=[8,10,11,13,6] := by
    change (Q 31).getD 4 0=6 at h31six
    rw [take_succ_getD (Q 31) 4 (by have := hlen 31 (by decide); omega),
      p31four,h31six] <;> rfl
  exact ⟨exact32,exact31,h315⟩

#print axioms caps_phase32_one_four_seven_fifth_domain
#print axioms caps_phase33_five_eleven_eleven_predecessors_five
end W20ScalarT240.Terminal32OneFourSevenFifthBound
