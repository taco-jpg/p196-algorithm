import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal24SecondThree
import P196.W20ScalarT240.Terminal20To22Profile

/-!
Original phase24 third18 bounds its fourth coordinate by13.
The same actual23 third is8 with actualH23(3)=1. The same actual22
second11 edge then bounds actual23 fourth by16; its stationary23
successor gives the required bound, retaining the9/c1 wrap.
Four structural helpers are copied exactly from sourcecc2d5cac;
getD_at/high_carry_step are copied exactly from source9911945c.
The pending original-row APIs are pinned to cc2d5cac and repaired7784d42b.
SOURCE ONLY: native compilation and official replay remain pending.
-/
namespace W20ScalarT240.Terminal24EighteenFourthBound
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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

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

private theorem phase23_third_eighteen_inverse (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (hzero : (z+c)/10=0)
    (he : (z+1)%10+(z+c)%10=18) :
    z=8 ∧ c=1 := by
  have hsmall : z+c<10 := by omega
  by_cases hz9 : z=9
  · have hc0 : c=0 := by omega
    simp [hz9,hc0] at he
  · have hz1 : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt hz1,Nat.mod_eq_of_lt hsmall] at he
    exact ⟨by omega,by omega⟩

private theorem phase22_eight_fourth_upper (q r c W : Nat)
    (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he3 : (q+1)%10+(11+(q+(r+c)/10)/10)%10=8)
    (he4 : (r+(q+1)/10)%10+(q+(r+c)/10)%10=W) :
    W≤16 := by
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have choices : q=6 ∨ q=15 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at he3 <;> omega
  have high : (q+(r+c)/10)%10≤7 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases choices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit]
  have low : (r+(q+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase23_eight_fourth_upper (w c V : Nat)
    (hw : w≤16) (hc : c≤1)
    (hone : (w+c)/10=1)
    (he : w%10+(w+c)%10=V) :
    V≤13 := by
  by_cases hw9 : w=9
  · have hc1 : c=1 := by omega
    simp [hw9,hc1] at he
    omega
  · have hw10 : 10≤w := by omega
    have low : w%10=w-10 := by omega
    have high : (w+c)%10=w+c-10 := by omega
    rw [low,high] at he
    omega

/-- The bound uses the original22/23/24 rows and their actual suffix carries. -/
theorem caps_phase24_third_eighteen_fourth_le_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+24) []).getD 2 0=18) :
    (rows.getD (b+24) []).getD 3 0≤13 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 24 2=18 at hthird
  change a 24 3≤13
  have profile23 := Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb
  have second23 : a 23 1=11 := profile23.1
  have carry23two : c 23 2=0 := profile23.2.1
  have second24 : a 24 1=3 := profile23.2.2.1
  have profile20 := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second22 : a 22 1=11 := profile20.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤24) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have triples (s : Nat) (hs : s≤24) :
      (Q s).take 3=[a s 0,a s 1,a s 2] :=
    three_prefix (Q s) (by have := hlen s hs; omega)
  have append (s : Nat) (hs : s≤24) (k : Nat) (hk : k<4) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 22≤s) (hs1 : s≤24) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+22)).getD (cut (b+22)%20) 0=18 ∧
      (leftRow (b+23)).getD (cut (b+23)%20) 0=16 ∧
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head22 := (hhead 22 (by decide) (by decide)).trans ports.1
  have head23 := (hhead 23 (by decide) (by decide)).trans ports.2.1
  have head24 := (hhead 24 (by decide) (by decide)).trans ports.2.2
  have p22three : (Q 22).take 3=[18,11,a 22 2] := by
    simpa only [head22,second22] using triples 22 (by decide)
  have p23three : (Q 23).take 3=[16,11,a 23 2] := by
    simpa only [head23,second23] using triples 23 (by decide)
  have p24three : (Q 24).take 3=[14,3,18] := by
    simpa only [head24,second24,hthird] using triples 24 (by decide)
  have edge23three := caps_window_partial_edge width rows hc b hb
    23 (by decide) 3 (by decide) hw3
  change partialEdgeB 23 ((Q 23).take 3) ((Q 24).take 3) (c 23 3)=true
    at edge23three
  rw [p23three,p24three] at edge23three
  have bounds23three := partial_bounds 23 _ _ _ edge23three
  have out23three := stationary_output 23 _ _ _ (by decide) edge23three
  have third23 := congrArg (fun P : List Nat => P.getD 2 0) out23three
  change (a 23 2+1)%10+(a 23 2+c 23 3)%10=18 at third23
  have step23two := high_carry_step (b+23) (Q 23) 2
    (by have := hlen 23 (by decide); omega)
  change c 23 2=(a 23 2+c 23 3)/10 at step23two
  have zero23 : (a 23 2+c 23 3)/10=0 := by omega
  have inverse23 := phase23_third_eighteen_inverse (a 23 2) (c 23 3)
    (bounds23three.1 _ (by simp)) bounds23three.2 zero23 third23
  have p22four : (Q 22).take 4=[18,11,a 22 2,a 22 3] := by
    rw [append 22 (by decide) 3 (by decide),p22three] <;> rfl
  have p23four : (Q 23).take 4=[16,11,8,a 23 3] := by
    rw [append 23 (by decide) 3 (by decide),p23three,inverse23.1] <;> rfl
  have p24four : (Q 24).take 4=[14,3,18,a 24 3] := by
    rw [append 24 (by decide) 3 (by decide),p24three] <;> rfl
  have edge22four := caps_window_partial_edge width rows hc b hb
    22 (by decide) 4 (by decide) hw4
  change partialEdgeB 22 ((Q 22).take 4) ((Q 23).take 4) (c 22 4)=true
    at edge22four
  rw [p22four,p23four] at edge22four
  have bounds22four := partial_bounds 22 _ _ _ edge22four
  have out22four := stationary_output 22 _ _ _ (by decide) edge22four
  have third22 := congrArg (fun P : List Nat => P.getD 2 0) out22four
  have fourth22 := congrArg (fun P : List Nat => P.getD 3 0) out22four
  change (a 22 2+1)%10+
    (11+(a 22 2+(a 22 3+c 22 4)/10)/10)%10=8 at third22
  change (a 22 3+(a 22 2+1)/10)%10+
    (a 22 2+(a 22 3+c 22 4)/10)%10=a 23 3 at fourth22
  have upper23 := phase22_eight_fourth_upper (a 22 2) (a 22 3) (c 22 4) (a 23 3)
    (bounds22four.1 _ (by simp)) (bounds22four.1 _ (by simp)) bounds22four.2
    third22 fourth22
  have edge23four := caps_window_partial_edge width rows hc b hb
    23 (by decide) 4 (by decide) hw4
  change partialEdgeB 23 ((Q 23).take 4) ((Q 24).take 4) (c 23 4)=true
    at edge23four
  rw [p23four,p24four] at edge23four
  have bounds23four := partial_bounds 23 _ _ _ edge23four
  have out23four := stationary_output 23 _ _ _ (by decide) edge23four
  have fourth23 := congrArg (fun P : List Nat => P.getD 3 0) out23four
  change (a 23 3)%10+(a 23 3+c 23 4)%10=a 24 3 at fourth23
  have step23three := high_carry_step (b+23) (Q 23) 3
    (by have := hlen 23 (by decide); omega)
  change c 23 3=(a 23 3+c 23 4)/10 at step23three
  have one23 : (a 23 3+c 23 4)/10=1 := by omega
  exact phase23_eight_fourth_upper (a 23 3) (c 23 4) (a 24 3)
    upper23 bounds23four.2 one23 fourth23

#print axioms caps_phase24_third_eighteen_fourth_le_thirteen

end W20ScalarT240.Terminal24EighteenFourthBound
