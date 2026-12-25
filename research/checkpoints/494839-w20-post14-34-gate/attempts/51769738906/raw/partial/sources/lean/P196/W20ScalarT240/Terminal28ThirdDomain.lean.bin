import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TenThirdBounds
import P196.W20ScalarT240.Terminal28ThirdLowerBound
import P196.W20ScalarT240.Terminal30ThirteenHistory
import P196.W20ScalarT240.Terminal31ThirdThirteenEarlier

/-!
Every original cap has third coefficient13 or18 at actual28, independently
at offsets0/80/160. The actual31 second10 and lower-third9 bound restrict
the SAME actual30 second to4 or13. The second4 branch forces actual29
second11, and the actual moving28 edge plus the existing third lower9
bound forces actual28 third13. The second13 branch uses the reviewed
actual30 third9/18 domain; third9 is incompatible with actual31 third>=9.
The remaining actual31 third13 case reuses its complete public earlier
history to obtain actual28 third18.

Nine private declarations are exact credited copies from6838c94ef88bc5ed195493fd01a42c41ddafa10e;
two_prefix is an exact copy fromc0d92e1372e284f33b25a69bbeee4362e1fc9c5d.
Four public research dependencies are explicitly pending compilation and
replay. The other imports are accepted physical foundations. No chosen
inlet, extra width premise, coefficient census or native action is used.
SOURCE ONLY: independent review, compilation and official replay pending.
-/
namespace W20ScalarT240.Terminal28ThirdDomain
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

private theorem digit_high_one (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hhigh : (x+c)/10=1) (hT : T≠0)
    (he : (x+1)%10+(x+c)%10=T) :
    10≤x ∧ T+19=2*x+c := by
  have xne9 : x≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    omega
  have large : 10≤x := by omega
  have low : (x+1)%10=x-9 := by omega
  have high : (x+c)%10=x+c-10 := by omega
  rw [low,high] at he
  exact ⟨large,by omega⟩

private theorem phase28_head_seventeen (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (e : (p+1)%10+(9+(p+k)/10)%10=17) :
    p=7 := by
  have hj : (p+k)/10≤1 := by omega
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase29_four_inverse (A B c T : Nat)
    (hA : A≤18) (hB : B≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,A,B] [15,4,T] c=true) :
    A=11 ∧ (B+c)/10=1 ∧ (B+1)%10+(B+c)%10=T := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(17+(A+(B+c)/10)/10)%10=15 at e0
  change (A+1)%10+(A+(B+c)/10)%10=4 at e1
  change (B+(A+1)/10)%10+(B+c)%10=T at e2
  have hj : (B+c)/10≤1 := by omega
  have hm : (A+(B+c)/10)/10≤1 := by omega
  have outer : (A+(B+c)/10)/10=1 := by
    have bits : (A+(B+c)/10)/10=0 ∨ (A+(B+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one A ((B+c)/10) 4 hA hj outer (by decide) e1
  have pair : A=11 ∧ (B+c)/10=1 := by omega
  rw [pair.1] at e2
  change (B+1)%10+(B+c)%10=T at e2
  exact ⟨pair.1,pair.2,e2⟩

private theorem phase30_ten_second_choices (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z] [8,10,T] c=true) :
    a=4 ∨ a=13 := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(15+(a+(z+c)/10)/10)%10=10 at e1
  have hk : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have bits : (a+(z+c)/10)/10=0 ∨
      (a+(z+c)/10)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase30_thirteen_large_target (z c T : Nat)
    (hz : z=9 ∨ z=18) (hc : c≤1) (hlower : 9≤T)
    (he : partialEdgeB 30 [15,13,z] [8,10,T] c=true) :
    T=13 := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (z+1)%10+(13+(z+c)/10)%10=T at e2
  rcases hz with hz9 | hz18
  · rw [hz9] at e2
    have bits : (9+c)/10=0 ∨ (9+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  · rw [hz18] at e2
    have carry : (18+c)/10=1 := by omega
    simpa [carry] using e2.symm

private theorem phase28_eleven_third_forced (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1) (hlower : 9≤q)
    (he : partialEdgeB 28 [9,p,q] [17,11] c=true) :
    q=13 := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (p+1)%10+(9+(p+(q+c)/10)/10)%10=17 at e0
  have hk : (q+c)/10≤1 := by omega
  have hp7 := phase28_head_seventeen p ((q+c)/10) hp hk e0
  rw [hp7] at e1
  change q%10+(7+(q+c)/10)%10=11 at e1
  have hsmall : 7+(q+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e1
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> rw [bit] at e1 <;> omega

/-- Original caps force third28 to be13 or18, with the SAME actual
28/29/30/31 history and independent base offsets0,80,160. -/
theorem caps_phase28_third_thirteen_or_eighteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+28) []).getD 2 0=13 ∨
    (rows.getD (b+28) []).getD 2 0=18 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 28 2=13 ∨ a 28 2=18
  have data31 := Terminal31TenThirdBounds.caps_phase31_second_ten_third_bounds
    width rows hc b hb
  change a 31 1=10 ∧ 9≤a 31 2 ∧ a 31 2≤13 at data31
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 28≤s) (hs1 : s≤31) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.1
  have head29 := (hhead 29 (by decide) (by decide)).trans ports.2.1
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.2.2.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.2.2
  have p28 : (Q 28).take 3=[9,a 28 1,a 28 2] := by
    have h := three_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 3=[a 28 0,a 28 1,a 28 2] at h
    simpa only [head28] using h
  have p29 : (Q 29).take 3=[17,a 29 1,a 29 2] := by
    have h := three_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 3=[a 29 0,a 29 1,a 29 2] at h
    simpa only [head29] using h
  have p30 : (Q 30).take 3=[15,a 30 1,a 30 2] := by
    have h := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at h
    simpa only [head30] using h
  have p31 : (Q 31).take 3=[8,10,a 31 2] := by
    have h := three_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 3=[a 31 0,a 31 1,a 31 2] at h
    simpa only [head31,data31.1] using h
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 3 (by decide) hw3
  change partialEdgeB 30 ((Q 30).take 3) ((Q 31).take 3) (c 30 3)=true at e30
  rw [p30,p31] at e30
  have g30 := partial_bounds 30 _ _ _ e30
  have choices := phase30_ten_second_choices (a 30 1) (a 30 2) (c 30 3) (a 31 2)
    (g30.1 _ (by simp)) (g30.1 _ (by simp)) g30.2 e30
  rcases choices with hsecond4 | hsecond13
  · have e29 := caps_window_partial_edge width rows hc b hb
      29 (by decide) 3 (by decide) hw3
    change partialEdgeB 29 ((Q 29).take 3) ((Q 30).take 3) (c 29 3)=true at e29
    rw [p29,p30,hsecond4] at e29
    have g29 := partial_bounds 29 _ _ _ e29
    have data29 := phase29_four_inverse (a 29 1) (a 29 2) (c 29 3) (a 30 2)
      (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2 e29
    have p29two : (Q 29).take 2=[17,11] := by
      have h := two_prefix (Q 29) (by have := hlen 29 (by decide); omega)
      change (Q 29).take 2=[a 29 0,a 29 1] at h
      simpa only [head29,data29.1] using h
    have e28 := caps_window_partial_edge width rows hc b hb
      28 (by decide) 3 (by decide) hw3
    change partialEdgeB 28 ((Q 28).take 3) ((Q 29).take 2) (c 28 3)=true at e28
    rw [p28,p29two] at e28
    have g28 := partial_bounds 28 _ _ _ e28
    have lower28 := Terminal28ThirdLowerBound.caps_phase28_third_ge_nine
      width rows hc b hb
    change 9≤a 28 2 at lower28
    have exact13 := phase28_eleven_third_forced (a 28 1) (a 28 2) (c 28 3)
      (g28.1 _ (by simp)) (g28.1 _ (by simp)) g28.2 lower28 e28
    exact Or.inl exact13
  · have domain30 := Terminal30ThirteenHistory.caps_phase30_second_thirteen_third_domain
      width rows hc b hb hsecond13
    change a 30 2=9 ∨ a 30 2=18 at domain30
    have edge13 : partialEdgeB 30 [15,13,a 30 2] [8,10,a 31 2] (c 30 3)=true := by
      simpa only [hsecond13] using e30
    have third31 := phase30_thirteen_large_target (a 30 2) (c 30 3) (a 31 2)
      domain30 g30.2 data31.2.1 edge13
    have history := Terminal31ThirdThirteenEarlier.caps_phase31_third_thirteen_earlier_history
      width rows hc b hb third31
    have history28 : (Q 28).take 4=[9,7,18,9] := history.2.2.2.1
    have p28four : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
      have h := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
      change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at h
      simpa only [head28] using h
    rw [p28four] at history28
    have third28 := congrArg (fun P : List Nat => P.getD 2 0) history28
    change a 28 2=18 at third28
    exact Or.inr third28

#print axioms caps_phase28_third_thirteen_or_eighteen
end W20ScalarT240.Terminal28ThirdDomain
