import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Tail

/-!
An original16--20 obstruction for actual20=[12,15,9,3,12,9,2].
The earlier16--19 core is copied and adapted from Terminal20SevenFourCut.
The new fourth3 branch retains the actual19 ninth crossing before narrowing
the SAME19/18/17 histories. Width8 follows internally from the surviving
original19 scalar tail. The last source16 seventh0 case leaves H16(7)
unspecified and yields an upper10; its seventh9 case retains H16(7)=1.
No new public width, carry, chosen predecessor or realization premise.
Proof-structure successor to original source914e7feb after its authenticated
1200.232259686-second timeout. Numeric joins and width side conditions now
use minimal private contexts; all original declaration types, scalar stages,
imports and resource options are unchanged. This successor is uncompiled.
-/
namespace W20ScalarT240.Terminal20ThreeTwelveNineTwoCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase19_second_fifteen (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (e1 : 6+(6+(a+c)/10)%10=12)
    (e2 : a%10+(a+c)%10=15) :
    a=7 ∧ c=1 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have qzero : (a+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e1
  have cbits : c=0 ∨ c=1 := by omega
  rcases cbits with rfl | rfl <;> omega

private theorem phase19_third_nine (z c : Nat)
    (hz : z≤18) (hc : c≤1) (hq : (z+c)/10=1)
    (he : z%10+(z+c)%10=9) :
    (z=9 ∨ z=14) ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase18_second_seven (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : a%10+(1+(a+c)/10)%10=7) :
    a=6 ∨ a=15 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase18_third_domains (a z c T : Nat)
    (ha : a=6 ∨ a=15) (hz : z≤18) (hc : c≤1)
    (hT : T=9 ∨ T=14)
    (he : (z+a/10)%10+(a+(z+c)/10)%10=T) :
    (T=9 ∧ (z=3 ∨ z=12)) ∨ (T=14 ∧ (z=8 ∨ z=17)) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hT with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase17_second_six_fifteen (a c A : Nat)
    (ha : a≤18) (hc : c≤1) (hA : A=6 ∨ A=15)
    (e1 : 1+(10+(a+c)/10)%10=1)
    (e2 : (a+1)%10+(a+c)%10=A) :
    (A=6 ∧ a=2 ∧ c=1) ∨ (A=15 ∧ a=7 ∧ c=0) := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have qzero : (a+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e1
  have cbits : c=0 ∨ c=1 := by omega
  rcases hA with rfl | rfl <;> rcases cbits with rfl | rfl <;> omega

private theorem phase17_high_third_lower (z c Z : Nat)
    (hz : z≤18) (hc : c≤1)
    (hZ : Z=3 ∨ Z=12 ∨ Z=8 ∨ Z=17)
    (hq : (z+c)/10=1) (he : z%10+(z+c)%10=Z) :
    11≤z := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase17_low_third_pairs (z c Z : Nat)
    (hz : z≤18) (hc : c≤1)
    (hZ : Z=3 ∨ Z=12 ∨ Z=8 ∨ Z=17)
    (hq : (z+c)/10=0) (he : z%10+(z+c)%10=Z) :
    (Z=3 ∧ z=1 ∧ c=1) ∨ (Z=12 ∧ z=6 ∧ c=0) ∨
    (Z=8 ∧ z=4 ∧ c=0) ∨ (Z=17 ∧ z=8 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase16_head_ten (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : (a+1)%10+(17+(a+c)/10)%10=10) :
    a=2 ∨ a=11 := by
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase16_second_two (a q c : Nat)
    (ha : a=2 ∨ a=11) (hq : q≤18) (hc : c≤1)
    (he : (q+(a+1)/10)%10+(a+(q+c)/10)%10=2) :
    q=0 ∨ (a=11 ∧ q=9 ∧ c=1) := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_two_third_upper (a q r c h T : Nat)
    (hr : r≤18) (hc : c≤1)
    (hd : q=0 ∨ (a=11 ∧ q=9 ∧ h=1))
    (hstep : h=(r+c)/10)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=T) :
    T≤10 := by
  have inner : (r+c)/10≤1 := by omega
  have rembound : (r+(q+(a+1)/10)/10)%10≤9 := by omega
  have small : (r+c)/10<10 := by omega
  rcases hd with zero | nine
  · rw [zero] at he rembound
    simp only [Nat.zero_add,Nat.mod_eq_of_lt small] at he
    omega
  · rcases nine with ⟨ha,hq,hh⟩
    have bit : (r+c)/10=1 := by omega
    rw [hq] at rembound
    simp only [hq,bit] at he
    simp at he
    omega

private theorem phase16_second_seven (a q c : Nat)
    (ha : a=2 ∨ a=11) (hq : q≤18) (hc : c≤1)
    (he : (q+(a+1)/10)%10+(a+(q+c)/10)%10=7) :
    q=5 ∨ q=14 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_seven_third_lower (a q r c T : Nat)
    (hq : q=5 ∨ q=14) (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=T) :
    4≤T := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_four_nine_witness (a q r c : Nat)
    (ha : a=2 ∨ a=11) (hq : q=5 ∨ q=14)
    (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=4) :
    q=14 ∧ r=9 ∧ c=0 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem getD_from_take (Q P : List Nat) (n : Nat)
    (h : Q.take n=P) (j : Nat) (hj : j<n) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase16_eight_fourth_domains (a q r c : Nat)
    (ha : a=2 ∨ a=11) (hq : q=5 ∨ q=14)
    (hr : r≤18) (hc : c≤1)
    (he : (r+(q+(a+1)/10)/10)%10+(q+(r+c)/10)%10=8) :
    r=3 ∨ r=12 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase19_fourth_three (z w c : Nat)
    (hz : z=9 ∨ z=14) (hw : w≤18) (hc : c≤1)
    (one : (w+c)/10=1)
    (he : (w+z/10)%10+(w+c)%10=3) :
    w=11 ∧ ((z=9 ∧ c=1) ∨ (z=14 ∧ c=0)) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hz with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase19_eleven_twelve_fifth (v c H : Nat)
    (hv : v≤18) (hc : c≤1) (hH : H≤1)
    (step : H=(v+c)/10)
    (he : (v+1)%10+(v+c)%10=12) :
    (H=1 ∧ v=15 ∧ c=1) ∨ (H=0 ∧ v=5 ∧ c=1) := by
  have hbits : H=0 ∨ H=1 := by omega
  have cbits : c=0 ∨ c=1 := by omega
  rcases hbits with rfl | rfl <;> rcases cbits with rfl | rfl <;> omega

private theorem phase19_fifteen_nine_sixth (u c : Nat)
    (hu : u≤18) (hc : c≤1) (one : (u+c)/10=1)
    (he : (u+1)%10+(u+c)%10=9) : u=14 ∧ c=0 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase19_five_nine_sixth (u c : Nat)
    (hu : u≤18) (hc : c≤1) (one : (u+c)/10=1)
    (he : u%10+(u+c)%10=9) : (u=9 ∨ u=14) ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase19_fourteen_zero_to_two (x c : Nat)
    (hx : x≤18) (hc : c≤1) (zero : (x+c)/10=0)
    (he : (x+1)%10+(x+c)%10=2) : x=0 ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase19_nine_high_to_two (x c : Nat)
    (hx : x≤18) (hc : c≤1) (one : (x+c)/10=1)
    (he : x%10+(x+c)%10=2) : x=11 ∧ c=0 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase19_fourteen_high_to_two (x c : Nat)
    (hx : x≤18) (hc : c≤1) (one : (x+c)/10=1)
    (he : (x+1)%10+(x+c)%10=2) : x=10 ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem carry_stable_below_nine (d L : Nat)
    (hd : d%10≤8) (hL : L≤1) : (d+L)/10=d/10 := by
  omega

private theorem phase18_twelve_to_eleven (r c : Nat)
    (hr : r≤18) (hc : c≤1)
    (he : (r+1)%10+(12+(r+c)/10)%10=11) : r=8 ∨ r=17 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase18_eight_seventeen_to_fifteen (r s c : Nat)
    (hr : r=8 ∨ r=17) (hs : s≤18) (hc : c≤1)
    (he : (s+(r+1)/10)%10+(r+(s+c)/10)%10=15) : s=7 ∨ s=16 := by
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_seven_sixteen_to_fourteen (s u c : Nat)
    (hs : s=7 ∨ s=16) (hu : u≤18) (hc : c≤1)
    (he : (u+s/10)%10+(s+(u+c)/10)%10=14) : u=7 ∨ u=16 := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem seven_sixteen_output_lower (r z c L U : Nat)
    (hr : r=7 ∨ r=16) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : 6≤U := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_seventeen_to_eleven (r c : Nat)
    (hr : r≤18) (hc : c≤1)
    (he : (r+1)%10+(17+(r+c)/10)%10=11) : r=3 ∨ r=12 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase18_three_twelve_to_five (r s c : Nat)
    (hr : r=3 ∨ r=12) (hs : s≤18) (hc : c≤1)
    (he : (s+(r+1)/10)%10+(r+(s+c)/10)%10=5) : s=2 ∨ s=11 := by
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem two_eleven_output_upper (r z c L U : Nat)
    (hr : r=2 ∨ r=11) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : U≤12 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_two_eleven_to_nine (s u c : Nat)
    (hs : s=2 ∨ s=11) (hu : u≤18) (hc : c≤1)
    (he : (u+s/10)%10+(s+(u+c)/10)%10=9) : u=7 ∨ u=16 := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_seven_sixteen_to_eleven (u x c : Nat)
    (hu : u=7 ∨ u=16) (hx : x≤18) (hc : c≤1)
    (he : (x+u/10)%10+(u+(x+c)/10)%10=11) : x=4 ∨ x=13 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase17_high_to_three_twelve (w c D : Nat)
    (hw : w≤18) (hc : c≤1) (hD : D=3 ∨ D=12)
    (one : (w+c)/10=1) (he : w%10+(w+c)%10=D) :
    (w=11 ∧ D=3 ∧ c=1) ∨ (w=16 ∧ D=12 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hD with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem three_twelve_output_upper (r z c L U : Nat)
    (hr : r=3 ∨ r=12) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : U≤13 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_three_twelve_to_eleven (r s c : Nat)
    (hr : r=3 ∨ r=12) (hs : s≤18) (hc : c≤1)
    (he : (s+r/10)%10+(r+(s+c)/10)%10=11) : s=8 ∨ s=17 := by
  have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase17_high_to_two_eleven (v c S : Nat)
    (hv : v≤18) (hc : c≤1) (hS : S=2 ∨ S=11)
    (one : (v+c)/10=1) (he : (v+1)%10+(v+c)%10=S) :
    (v=10 ∧ S=2 ∧ c=1) ∨ (v=15 ∧ S=11 ∧ c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hS with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase16_eight_seventeen_to_ten_fifteen (s u c V : Nat)
    (hs : s=8 ∨ s=17) (hu : u≤18) (hc : c≤1) (hV : V=10 ∨ V=15)
    (he : (u+s/10)%10+(s+(u+c)/10)%10=V) :
    (V=10 ∧ (u=2 ∨ u=11)) ∨ (V=15 ∧ (u=7 ∨ u=16)) := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases hV with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase17_high_to_seven_sixteen (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=7 ∨ F=16)
    (one : (u+c)/10=1) (he : (u+1)%10+(u+c)%10=F) :
    (u=13 ∧ F=7 ∧ c=0) ∨ (u=17 ∧ F=16 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase17_zero_to_seven_sixteen (u c F : Nat)
    (hu : u≤18) (hc : c≤1) (hF : F=7 ∨ F=16)
    (zero : (u+c)/10=0) (he : (u+1)%10+(u+c)%10=F) :
    (u=3 ∧ F=7 ∧ c=0) ∨ (u=7 ∧ F=16 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hF with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase17_high_to_four_thirteen (x c Z : Nat)
    (hx : x≤18) (hc : c≤1) (hZ : Z=4 ∨ Z=13)
    (one : (x+c)/10=1) (he : x%10+(x+c)%10=Z) :
    (x=12 ∧ Z=4 ∧ c=0) ∨ (x=16 ∧ Z=13 ∧ c=1) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase16_seven_sixteen_to_seven (u z c : Nat)
    (hu : u=7 ∨ u=16) (hz : z≤18) (hc : c≤1)
    (he : (z+u/10)%10+(u+(z+c)/10)%10=7) :
    z=0 ∨ (u=16 ∧ z=9 ∧ c=1) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase16_zero_nine_next_upper (z x C c L U : Nat)
    (hz : z=0 ∨ (z=9 ∧ C=1)) (hC : C≤1)
    (step : C=(x+c)/10)
    (he : (x+L)%10+(z+(x+c)/10)%10=U) : U≤10 := by
  have low : (x+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [←step] at he
  rcases hz with zero | nine
  · rw [zero] at he
    have bits : C=0 ∨ C=1 := by omega
    rcases bits with rfl | rfl <;> simp at he <;> omega
  · rcases nine with ⟨rfl,rfl⟩
    simp at he <;> omega

private theorem repair_room_from_width (width len n bound : Nat)
    (hw : bound≤width) (hlen : len=width) (hn : n<bound) : n<len := by
  rw [hlen]
  exact Nat.lt_of_lt_of_le hn hw

private theorem repair_pair_upper (x p q : Nat)
    (hx : x=p ∨ x=q) (hp : p≤18) (hq : q≤18) : x≤18 := by
  rcases hx with rfl | rfl
  · exact hp
  · exact hq

private theorem repair_carry_upper (x c : Nat)
    (hx : x≤18) (hc : c≤1) : (x+c)/10≤1 := by
  omega

private theorem repair_pair_remainder (x p q : Nat)
    (hx : x=p ∨ x=q) (hp : p%10≤8) (hq : q%10≤8) : x%10≤8 := by
  rcases hx with rfl | rfl
  · exact hp
  · exact hq

private theorem repair_fourth17_join (w c R : Nat)
    (h : (w=11 ∧ R=3 ∧ c=1) ∨ (w=16 ∧ R=12 ∧ c=0))
    (upper : w≤13) : w=11 ∧ c=1 ∧ R=3 := by
  rcases h with low | high <;> omega

private theorem repair_ten_fifteen_carry (v : Nat)
    (hv : v=10 ∨ v=15) : (v+1)/10=1 := by
  rcases hv with rfl | rfl <;> decide

private theorem repair_sixth_remainder (u V : Nat)
    (h : (V=10 ∧ (u=2 ∨ u=11)) ∨ (V=15 ∧ (u=7 ∨ u=16))) :
    u%10≤8 := by
  rcases h with ⟨_,rfl | rfl⟩ | ⟨_,rfl | rfl⟩ <;> decide

private theorem repair_sixth_ten (u V : Nat)
    (h : (V=10 ∧ (u=2 ∨ u=11)) ∨ (V=15 ∧ (u=7 ∨ u=16)))
    (hv : V=10) : u=2 ∨ u=11 := by
  rcases h with low | high
  · exact low.2
  · omega

private theorem repair_sixth_fifteen (u V : Nat)
    (h : (V=10 ∧ (u=2 ∨ u=11)) ∨ (V=15 ∧ (u=7 ∨ u=16)))
    (hv : V=15) : u=7 ∨ u=16 := by
  rcases h with low | high
  · omega
  · exact high.2

private theorem repair_high_sixth_false (u c F : Nat)
    (h : (u=13 ∧ F=7 ∧ c=0) ∨ (u=17 ∧ F=16 ∧ c=1))
    (upper : u≤12) : False := by
  rcases h with low | high <;> omega

private theorem repair_zero_sixth_join (u c F : Nat)
    (h : (u=3 ∧ F=7 ∧ c=0) ∨ (u=7 ∧ F=16 ∧ c=1))
    (lower : 6≤u) : u=7 ∧ c=1 := by
  rcases h with low | high <;> omega

private theorem repair_nine_fourteen_select (x : Nat)
    (hx : x=9 ∨ x=14) (upper : x≤12) : x=9 := by
  rcases hx with low | high <;> omega

private theorem repair_fifth19_join (T C v c : Nat)
    (fourth : (T=9 ∧ C=1) ∨ (T=14 ∧ C=0))
    (fifth : (C=1 ∧ v=15 ∧ c=1) ∨ (C=0 ∧ v=5 ∧ c=1)) :
    (T=9 ∧ v=15 ∧ c=1) ∨ (T=14 ∧ v=5 ∧ c=1) := by
  rcases fourth with low | high <;> rcases fifth with lowF | highF <;> omega

private theorem repair_block_phase_lt (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤20) : b+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_width_seven (width : Nat)
    (lower : 7≤width) (upper : ¬8≤width) : width=7 := by
  omega

private theorem caps_original16_to19_core
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h20 : (rows.getD (b+20) []).take 3=[12,15,9]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    (Q 16).take 3=[17,a 16 1,a 16 2] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧ c 19 3=1 ∧
    (((Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
        (Q 17).take 3=[10,7,6] ∧ c 17 3=0) ∨
     ((Q 19).take 3=[6,7,14] ∧ (Q 18).take 3=[1,15,17] ∧
        (Q 17).take 3=[10,7,8] ∧ c 17 3=1 ∧ (a 16 3=3 ∨ a 16 3=12))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 20).take 3=[12,15,9] at h20
  change (Q 16).take 3=[17,a 16 1,a 16 2] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧ c 19 3=1 ∧
    (((Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
        (Q 17).take 3=[10,7,6] ∧ c 17 3=0) ∨
     ((Q 19).take 3=[6,7,14] ∧ (Q 18).take 3=[1,15,17] ∧
        (Q 17).take 3=[10,7,8] ∧ c 17 3=1 ∧ (a 16 3=3 ∨ a 16 3=12)))
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 16≤s) (hs1 : s≤19) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have heads :
      (leftRow (b+16)).getD (cut (b+16)%20) 0=17 ∧
      (leftRow (b+17)).getD (cut (b+17)%20) 0=10 ∧
      (leftRow (b+18)).getD (cut (b+18)%20) 0=1 ∧
      (leftRow (b+19)).getD (cut (b+19)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head16 := (hhead 16 (by decide) (by decide)).trans heads.1
  have head17 := (hhead 17 (by decide) (by decide)).trans heads.2.1
  have head18 := (hhead 18 (by decide) (by decide)).trans heads.2.2.1
  have head19 := (hhead 19 (by decide) (by decide)).trans heads.2.2.2
  have p16three : (Q 16).take 3=[17,a 16 1,a 16 2] := by
    have hh := three_prefix (Q 16) (by have := hlen 16 (by decide); omega)
    change (Q 16).take 3=[a 16 0,a 16 1,a 16 2] at hh
    simpa only [head16] using hh
  have p16two : (Q 16).take 2=[17,a 16 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p16three
  have p16four : (Q 16).take 4=[17,a 16 1,a 16 2,a 16 3] := by
    rw [take_succ_getD (Q 16) 3
      (by have := hlen 16 (by decide); omega),p16three] <;> rfl
  have p17three : (Q 17).take 3=[10,a 17 1,a 17 2] := by
    have hh := three_prefix (Q 17) (by have := hlen 17 (by decide); omega)
    change (Q 17).take 3=[a 17 0,a 17 1,a 17 2] at hh
    simpa only [head17] using hh
  have p17two : (Q 17).take 2=[10,a 17 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p17three
  have p17one : (Q 17).take 1=[10] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 1) p17three
  have p18three : (Q 18).take 3=[1,a 18 1,a 18 2] := by
    have hh := three_prefix (Q 18) (by have := hlen 18 (by decide); omega)
    change (Q 18).take 3=[a 18 0,a 18 1,a 18 2] at hh
    simpa only [head18] using hh
  have p18two : (Q 18).take 2=[1,a 18 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p18three
  have p19three : (Q 19).take 3=[6,a 19 1,a 19 2] := by
    have hh := three_prefix (Q 19) (by have := hlen 19 (by decide); omega)
    change (Q 19).take 3=[a 19 0,a 19 1,a 19 2] at hh
    simpa only [head19] using hh
  have p19two : (Q 19).take 2=[6,a 19 1] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 2) p19three
  have p20two : (Q 20).take 2=[12,15] := by
    simpa only [List.take_take] using congrArg (List.take 2) h20
  have p20three : (Q 20).take 3=[12,15,9] := h20

  have e19two := caps_window_partial_edge width rows hc b hb
    19 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 19 ((Q 19).take 2) ((Q 20).take 2) (c 19 2)=true at e19two
  rw [p19two,p20two] at e19two
  have g19two := partial_bounds _ _ _ _ e19two
  have out19two := stationary_output 19 _ _ _ (by decide) e19two
  have head19eq := congrArg (fun P : List Nat => P.getD 0 0) out19two
  have second19eq := congrArg (fun P : List Nat => P.getD 1 0) out19two
  change 6+(6+(a 19 1+c 19 2)/10)%10=12 at head19eq
  change (a 19 1)%10+(a 19 1+c 19 2)%10=15 at second19eq
  have second19data := phase19_second_fifteen (a 19 1) (c 19 2)
    (g19two.1 _ (by simp)) g19two.2 head19eq second19eq
  have second19 : a 19 1=7 := second19data.1
  have high19two : c 19 2=1 := second19data.2
  have e19three := caps_window_partial_edge width rows hc b hb
    19 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 19 ((Q 19).take 3) ((Q 20).take 3) (c 19 3)=true at e19three
  rw [p19three,p20three,second19] at e19three
  have g19three := partial_bounds _ _ _ _ e19three
  have out19three := stationary_output 19 _ _ _ (by decide) e19three
  have third19eq := congrArg (fun P : List Nat => P.getD 2 0) out19three
  change (a 19 2)%10+(a 19 2+c 19 3)%10=9 at third19eq
  have step19two := high_carry_step (b+19) (Q 19) 2
    (by have := hlen 19 (by decide); omega)
  change c 19 2=(a 19 2+c 19 3)/10 at step19two
  have third19data := phase19_third_nine (a 19 2) (c 19 3)
    (g19three.1 _ (by simp)) g19three.2
    (step19two.symm.trans high19two) third19eq
  have e18two := caps_window_partial_edge width rows hc b hb
    18 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 18 ((Q 18).take 2) ((Q 19).take 2) (c 18 2)=true at e18two
  rw [p18two,p19two,second19] at e18two
  have g18two := partial_bounds _ _ _ _ e18two
  have out18two := stationary_output 18 _ _ _ (by decide) e18two
  have second18eq := congrArg (fun P : List Nat => P.getD 1 0) out18two
  change (a 18 1)%10+(1+(a 18 1+c 18 2)/10)%10=7 at second18eq
  have second18domain := phase18_second_seven (a 18 1) (c 18 2)
    (g18two.1 _ (by simp)) g18two.2 second18eq
  have e18three := caps_window_partial_edge width rows hc b hb
    18 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 18 ((Q 18).take 3) ((Q 19).take 3) (c 18 3)=true at e18three
  rw [p18three,p19three,second19] at e18three
  have g18three := partial_bounds _ _ _ _ e18three
  have out18three := stationary_output 18 _ _ _ (by decide) e18three
  have third18eq := congrArg (fun P : List Nat => P.getD 2 0) out18three
  change (a 18 2+(a 18 1)/10)%10+
    (a 18 1+(a 18 2+c 18 3)/10)%10=a 19 2 at third18eq
  have third18data := phase18_third_domains
    (a 18 1) (a 18 2) (c 18 3) (a 19 2)
    second18domain (g18three.1 _ (by simp)) g18three.2
    third19data.1 third18eq
  have third18domain : a 18 2=3 ∨ a 18 2=12 ∨ a 18 2=8 ∨ a 18 2=17 := by
    rcases third18data with ⟨ht,hs | hs⟩ | ⟨ht,hs | hs⟩ <;> omega

  have e17two := caps_window_partial_edge width rows hc b hb
    17 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 2) ((Q 18).take 2) (c 17 2)=true at e17two
  rw [p17two,p18two] at e17two
  have g17two := partial_bounds _ _ _ _ e17two
  have out17two := stationary_output 17 _ _ _ (by decide) e17two
  have head17eq := congrArg (fun P : List Nat => P.getD 0 0) out17two
  have second17eq := congrArg (fun P : List Nat => P.getD 1 0) out17two
  change 1+(10+(a 17 1+c 17 2)/10)%10=1 at head17eq
  change (a 17 1+1)%10+(a 17 1+c 17 2)%10=a 18 1 at second17eq
  have second17data := phase17_second_six_fifteen
    (a 17 1) (c 17 2) (a 18 1)
    (g17two.1 _ (by simp)) g17two.2 second18domain head17eq second17eq
  have second17low : (a 17 1+1)/10=0 := by
    rcases second17data with six | fifteen <;> omega
  have e17three := caps_window_partial_edge width rows hc b hb
    17 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 17 ((Q 17).take 3) ((Q 18).take 3) (c 17 3)=true at e17three
  rw [p17three,p18three] at e17three
  have g17three := partial_bounds _ _ _ _ e17three
  have out17three := stationary_output 17 _ _ _ (by decide) e17three
  have third17eq := congrArg (fun P : List Nat => P.getD 2 0) out17three
  change (a 17 2+(a 17 1+1)/10)%10+
    (a 17 2+c 17 3)%10=a 18 2 at third17eq
  simp only [second17low,Nat.add_zero] at third17eq
  have step17two := high_carry_step (b+17) (Q 17) 2
    (by have := hlen 17 (by decide); omega)
  change c 17 2=(a 17 2+c 17 3)/10 at step17two

  have e16two := caps_window_partial_edge width rows hc b hb
    16 (by decide) 2 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 2) ((Q 17).take 1) (c 16 2)=true at e16two
  rw [p16two,p17one] at e16two
  have g16two := partial_bounds _ _ _ _ e16two
  have out16two := moving_output 16 _ _ _ (by decide) e16two
  have first16eq := congrArg (fun P : List Nat => P.getD 0 0) out16two
  change (a 16 1+1)%10+(17+(a 16 1+c 16 2)/10)%10=10 at first16eq
  have second16domain := phase16_head_ten (a 16 1) (c 16 2)
    (g16two.1 _ (by simp)) g16two.2 first16eq
  have e16three := caps_window_partial_edge width rows hc b hb
    16 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 3) ((Q 17).take 2) (c 16 3)=true at e16three
  rw [p16three,p17two] at e16three
  have g16three := partial_bounds _ _ _ _ e16three
  have out16three := moving_output 16 _ _ _ (by decide) e16three
  have second16eq := congrArg (fun P : List Nat => P.getD 1 0) out16three
  change (a 16 2+(a 16 1+1)/10)%10+
    (a 16 1+(a 16 2+c 16 3)/10)%10=a 17 1 at second16eq
  have e16four := caps_window_partial_edge width rows hc b hb
    16 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 16 ((Q 16).take 4) ((Q 17).take 3) (c 16 4)=true at e16four
  rw [p16four,p17three] at e16four
  have g16four := partial_bounds _ _ _ _ e16four
  have out16four := moving_output 16 _ _ _ (by decide) e16four
  have third16eq := congrArg (fun P : List Nat => P.getD 2 0) out16four
  change (a 16 3+(a 16 2+(a 16 1+1)/10)/10)%10+
    (a 16 2+(a 16 3+c 16 4)/10)%10=a 17 2 at third16eq
  have step16three := high_carry_step (b+16) (Q 16) 3
    (by have := hlen 16 (by decide); omega)
  change c 16 3=(a 16 3+c 16 4)/10 at step16three

  have not_six : a 18 1≠6 := by
    intro six
    have second17two : a 17 1=2 := by
      rcases second17data with low | high <;> omega
    have high17two : c 17 2=1 := by
      rcases second17data with low | high <;> omega
    have lower := phase17_high_third_lower (a 17 2) (c 17 3) (a 18 2)
      (g17three.1 _ (by simp)) g17three.2 third18domain
      (step17two.symm.trans high17two) third17eq
    have eq := second16eq
    rw [second17two] at eq
    have qchoices := phase16_second_two (a 16 1) (a 16 2) (c 16 3)
      second16domain (g16three.1 _ (by simp)) g16three.2 eq
    have upper := phase16_two_third_upper
      (a 16 1) (a 16 2) (a 16 3) (c 16 4) (c 16 3) (a 17 2)
      (g16four.1 _ (by simp)) g16four.2 qchoices step16three third16eq
    omega
  have second18 : a 18 1=15 := by
    rcases second18domain with six | fifteen
    · exact False.elim (not_six six)
    · exact fifteen
  have second17 : a 17 1=7 := by
    rcases second17data with low | high <;> omega
  have high17two : c 17 2=0 := by
    rcases second17data with low | high <;> omega
  have lowthirds := phase17_low_third_pairs
    (a 17 2) (c 17 3) (a 18 2)
    (g17three.1 _ (by simp)) g17three.2 third18domain
    (step17two.symm.trans high17two) third17eq
  have eq16seven := second16eq
  rw [second17] at eq16seven
  have third16domain := phase16_second_seven (a 16 1) (a 16 2) (c 16 3)
    second16domain (g16three.1 _ (by simp)) g16three.2 eq16seven
  have lower17 := phase16_seven_third_lower
    (a 16 1) (a 16 2) (a 16 3) (c 16 4) (a 17 2)
    third16domain (g16four.1 _ (by simp)) g16four.2 third16eq

  have not_four : a 17 2≠4 := by
    intro four
    have targetzero : c 17 3=0 := by
      rcases lowthirds with one | two | three | fourcase <;> omega
    have eq := third16eq
    rw [four] at eq
    have witness := phase16_four_nine_witness
      (a 16 1) (a 16 2) (a 16 3) (c 16 4)
      second16domain third16domain (g16four.1 _ (by simp)) g16four.2 eq
    have ports : leftLow (b+16) (cut (b+16))=1 ∧
        clock (b+16)=1 ∧ advance (b+16)=1 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    have full : edgeB width (b+16) (Q 16) (Q 17)=true := by
      have hh := caps_edge width rows hc (b+16) (by omega)
      have hn : (b+16+1)%240=b+17 := by omega
      simpa only [hn] using hh
    have source_nine : (Q 16).getD (4-1) 0=9 := by
      change a 16 3=9
      exact witness.2.1
    have source_low : lowCarry (b+16) (Q 16) 4=1 := by
      change (norm ((Q 16).take 4) (leftLow (b+16) (cut (b+16)))).2=1
      rw [p16four,ports.1,witness.1,witness.2.1]
      rcases second16domain with two | eleven
      · rw [two] <;> rfl
      · rw [eleven] <;> rfl
    exact MovingNineTail.moving_nine_tail_impossible
      width (b+16) (b+17) (Q 16) (Q 17) 4 full
      ports.2.1 ports.2.2 (by decide) (by omega)
      source_nine source_low witness.2.2 targetzero
  have thirdhistories :
      (a 19 2=9 ∧ a 18 2=12 ∧ a 17 2=6 ∧ c 17 3=0) ∨
      (a 19 2=14 ∧ a 18 2=17 ∧ a 17 2=8 ∧ c 17 3=1) := by
    rcases third18data with ⟨ht,hs | hs⟩ | ⟨ht,hs | hs⟩ <;>
      rcases lowthirds with one | two | three | four <;> omega

  refine ⟨p16three,second16domain,third16domain,third19data.2,?_⟩
  rcases thirdhistories with low | high
  · refine Or.inl ⟨?_,?_,?_,low.2.2.2⟩
    · simpa only [second19,low.1] using p19three
    · simpa only [second18,low.2.1] using p18three
    · simpa only [second17,low.2.2.1] using p17three
  · have eq := third16eq
    rw [high.2.2.1] at eq
    have fourth16 := phase16_eight_fourth_domains
      (a 16 1) (a 16 2) (a 16 3) (c 16 4)
      second16domain third16domain (g16four.1 _ (by simp)) g16four.2 eq
    refine Or.inr ⟨?_,?_,?_,high.2.2.2,fourth16⟩
    · simpa only [second19,high.1] using p19three
    · simpa only [second18,high.2.1] using p18three
    · simpa only [second17,high.2.2.1] using p17three

private theorem caps_phase19_target_seven_profiles
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (T : Nat) (hT : T=9 ∨ T=14)
    (h19 : (rows.getD (b+19) []).take 3=[6,7,T])
    (h193 : highCarry (b+19) (rows.getD (b+19) []) 3=1)
    (h20 : (rows.getD (b+20) []).take 7=[12,15,9,3,12,9,2]) :
    (T=9 ∧ (rows.getD (b+19) []).take 7=[6,7,9,11,15,14,0]) ∨
    (T=14 ∧ (rows.getD (b+19) []).take 7=[6,7,14,11,5,9,11]) ∨
    (T=14 ∧ (rows.getD (b+19) []).take 7=[6,7,14,11,5,14,10]) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 19).take 3=[6,7,T] at h19
  change c 19 3=1 at h193
  change (Q 20).take 7=[12,15,9,3,12,9,2] at h20
  change (T=9 ∧ (Q 19).take 7=[6,7,9,11,15,14,0]) ∨
    (T=14 ∧ (Q 19).take 7=[6,7,14,11,5,9,11]) ∨
    (T=14 ∧ (Q 19).take 7=[6,7,14,11,5,14,10])
  have hlen (s : Nat) (hs : s≤20) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_block_phase_lt b s hb (Nat.le_trans hs (by decide)))).source_length
  have p20four : (Q 20).take 4=[12,15,9,3] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 4) h20
  have p20five : (Q 20).take 5=[12,15,9,3,12] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h20
  have p20six : (Q 20).take 6=[12,15,9,3,12,9] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) h20
  have p19four : (Q 19).take 4=[6,7,T,a 19 3] := by
    rw [take_succ_getD (Q 19) 3
      (repair_room_from_width width (Q 19).length 3 7 hw7 (hlen 19 (by decide)) (by decide)),h19] <;> rfl
  have e19four := caps_window_partial_edge width rows hc b hb
    19 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤7) hw7)
  change partialEdgeB 19 ((Q 19).take 4) ((Q 20).take 4) (c 19 4)=true at e19four
  rw [p19four,p20four] at e19four
  have g19four := partial_bounds _ _ _ _ e19four
  have out19four := stationary_output 19 _ _ _ (by decide) e19four
  have eq19four := congrArg (fun P : List Nat => P.getD 3 0) out19four
  change (a 19 3+T/10)%10+(a 19 3+c 19 4)%10=3 at eq19four
  have step19three := high_carry_step (b+19) (Q 19) 3
    (repair_room_from_width width (Q 19).length 3 7 hw7 (hlen 19 (by decide)) (by decide))
  change c 19 3=(a 19 3+c 19 4)/10 at step19three
  have fourth := phase19_fourth_three T (a 19 3) (c 19 4) hT
    (g19four.1 _ (by simp)) g19four.2
    (step19three.symm.trans h193) eq19four
  have fourth19 : a 19 3=11 := fourth.1
  have p19five : (Q 19).take 5=[6,7,T,11,a 19 4] := by
    rw [take_succ_getD (Q 19) 4
      (repair_room_from_width width (Q 19).length 4 7 hw7 (hlen 19 (by decide)) (by decide)),p19four,fourth19] <;> rfl
  have e19five := caps_window_partial_edge width rows hc b hb
    19 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤7) hw7)
  change partialEdgeB 19 ((Q 19).take 5) ((Q 20).take 5) (c 19 5)=true at e19five
  rw [p19five,p20five] at e19five
  have g19five := partial_bounds _ _ _ _ e19five
  have out19five := stationary_output 19 _ _ _ (by decide) e19five
  have eq19five := congrArg (fun P : List Nat => P.getD 4 0) out19five
  change (a 19 4+(11+T/10)/10)%10+(a 19 4+c 19 5)%10=12 at eq19five
  have lowfour : (11+T/10)/10=1 := by rcases hT with rfl | rfl <;> decide
  rw [lowfour] at eq19five
  have step19four := high_carry_step (b+19) (Q 19) 4
    (repair_room_from_width width (Q 19).length 4 7 hw7 (hlen 19 (by decide)) (by decide))
  change c 19 4=(a 19 4+c 19 5)/10 at step19four
  have fifth := phase19_eleven_twelve_fifth
    (a 19 4) (c 19 5) (c 19 4)
    (g19five.1 _ (by simp)) g19five.2 g19four.2 step19four eq19five
  have fifth19 : (T=9 ∧ a 19 4=15 ∧ c 19 5=1) ∨
      (T=14 ∧ a 19 4=5 ∧ c 19 5=1) :=
    repair_fifth19_join T (c 19 4) (a 19 4) (c 19 5) fourth.2 fifth
  have p19six : (Q 19).take 6=[6,7,T,11,a 19 4,a 19 5] := by
    rw [take_succ_getD (Q 19) 5
      (repair_room_from_width width (Q 19).length 5 7 hw7 (hlen 19 (by decide)) (by decide)),p19five] <;> rfl
  have e19six := caps_window_partial_edge width rows hc b hb
    19 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 19 ((Q 19).take 6) ((Q 20).take 6) (c 19 6)=true at e19six
  rw [p19six,p20six] at e19six
  have g19six := partial_bounds _ _ _ _ e19six
  have out19six := stationary_output 19 _ _ _ (by decide) e19six
  have eq19six := congrArg (fun P : List Nat => P.getD 5 0) out19six
  change (a 19 5+(a 19 4+(11+T/10)/10)/10)%10+
    (a 19 5+c 19 6)%10=9 at eq19six
  rw [lowfour] at eq19six
  have step19five := high_carry_step (b+19) (Q 19) 5
    (repair_room_from_width width (Q 19).length 5 7 hw7 (hlen 19 (by decide)) (by decide))
  change c 19 5=(a 19 5+c 19 6)/10 at step19five
  have p19seven : (Q 19).take 7=[6,7,T,11,a 19 4,a 19 5,a 19 6] := by
    rw [take_succ_getD (Q 19) 6
      (repair_room_from_width width (Q 19).length 6 7 hw7 (hlen 19 (by decide)) (by decide)),p19six] <;> rfl
  have e19seven := caps_window_partial_edge width rows hc b hb
    19 (by decide) 7 (by decide) hw7
  change partialEdgeB 19 ((Q 19).take 7) ((Q 20).take 7) (c 19 7)=true at e19seven
  rw [p19seven,h20] at e19seven
  have g19seven := partial_bounds _ _ _ _ e19seven
  have out19seven := stationary_output 19 _ _ _ (by decide) e19seven
  have eq19seven := congrArg (fun P : List Nat => P.getD 6 0) out19seven
  change (a 19 6+(a 19 5+(a 19 4+(11+T/10)/10)/10)/10)%10+
    (a 19 6+c 19 7)%10=2 at eq19seven
  rw [lowfour] at eq19seven
  have step19six := high_carry_step (b+19) (Q 19) 6
    (repair_room_from_width width (Q 19).length 6 7 hw7 (hlen 19 (by decide)) (by decide))
  change c 19 6=(a 19 6+c 19 7)/10 at step19six
  rcases fifth19 with low | high
  · have eq := eq19six
    rw [low.2.1] at eq
    have sixth := phase19_fifteen_nine_sixth (a 19 5) (c 19 6)
      (g19six.1 _ (by simp)) g19six.2
      (step19five.symm.trans low.2.2) (by simpa only using eq)
    have eq := eq19seven
    rw [low.2.1,sixth.1] at eq
    have seventh := phase19_fourteen_zero_to_two (a 19 6) (c 19 7)
      (g19seven.1 _ (by simp)) g19seven.2
      (step19six.symm.trans sixth.2) (by simpa only using eq)
    exact Or.inl ⟨low.1,by simpa only [low.1,low.2.1,sixth.1,seventh.1] using p19seven⟩
  · have eq := eq19six
    rw [high.2.1] at eq
    have sixth := phase19_five_nine_sixth (a 19 5) (c 19 6)
      (g19six.1 _ (by simp)) g19six.2
      (step19five.symm.trans high.2.2) (by simpa only using eq)
    rcases sixth.1 with nine | fourteen
    · have eq := eq19seven
      rw [high.2.1,nine] at eq
      have seventh := phase19_nine_high_to_two (a 19 6) (c 19 7)
        (g19seven.1 _ (by simp)) g19seven.2
        (step19six.symm.trans sixth.2) (by simpa only using eq)
      exact Or.inr (Or.inl ⟨high.1,
        by simpa only [high.1,high.2.1,nine,seventh.1] using p19seven⟩)
    · have eq := eq19seven
      rw [high.2.1,fourteen] at eq
      have seventh := phase19_fourteen_high_to_two (a 19 6) (c 19 7)
        (g19seven.1 _ (by simp)) g19seven.2
        (step19six.symm.trans sixth.2) (by simpa only using eq)
      exact Or.inr (Or.inr ⟨high.1,
        by simpa only [high.1,high.2.1,fourteen,seventh.1] using p19seven⟩)

private theorem caps_phase18_low_history_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (h18 : (rows.getD (b+18) []).take 3=[1,15,12])
    (h19 : (rows.getD (b+19) []).take 7=[6,7,9,11,15,14,0]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 18).take 3=[1,15,12] at h18
  change (Q 19).take 7=[6,7,9,11,15,14,0] at h19
  have hlen (s : Nat) (hs : s≤19) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_block_phase_lt b s hb (Nat.le_trans hs (by decide)))).source_length
  have p19four : (Q 19).take 4=[6,7,9,11] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 4) h19
  have p19five : (Q 19).take 5=[6,7,9,11,15] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h19
  have p19six : (Q 19).take 6=[6,7,9,11,15,14] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) h19
  have p18four : (Q 18).take 4=[1,15,12,a 18 3] := by
    rw [take_succ_getD (Q 18) 3
      (repair_room_from_width width (Q 18).length 3 7 hw7 (hlen 18 (by decide)) (by decide)),h18] <;> rfl
  have p18five : (Q 18).take 5=[1,15,12,a 18 3,a 18 4] := by
    rw [take_succ_getD (Q 18) 4
      (repair_room_from_width width (Q 18).length 4 7 hw7 (hlen 18 (by decide)) (by decide)),p18four] <;> rfl
  have p18six : (Q 18).take 6=[1,15,12,a 18 3,a 18 4,a 18 5] := by
    rw [take_succ_getD (Q 18) 5
      (repair_room_from_width width (Q 18).length 5 7 hw7 (hlen 18 (by decide)) (by decide)),p18five] <;> rfl
  have p18seven : (Q 18).take 7=[1,15,12,a 18 3,a 18 4,a 18 5,a 18 6] := by
    rw [take_succ_getD (Q 18) 6
      (repair_room_from_width width (Q 18).length 6 7 hw7 (hlen 18 (by decide)) (by decide)),p18six] <;> rfl
  have e18four := caps_window_partial_edge width rows hc b hb
    18 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 4) ((Q 19).take 4) (c 18 4)=true at e18four
  rw [p18four,p19four] at e18four
  have g18four := partial_bounds _ _ _ _ e18four
  have out18four := stationary_output 18 _ _ _ (by decide) e18four
  have eq18four := congrArg (fun P : List Nat => P.getD 3 0) out18four
  change (a 18 3+1)%10+(12+(a 18 3+c 18 4)/10)%10=11 at eq18four
  have fourth := phase18_twelve_to_eleven (a 18 3) (c 18 4)
    (g18four.1 _ (by simp)) g18four.2 eq18four
  have e18five := caps_window_partial_edge width rows hc b hb
    18 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 5) ((Q 19).take 5) (c 18 5)=true at e18five
  rw [p18five,p19five] at e18five
  have g18five := partial_bounds _ _ _ _ e18five
  have out18five := stationary_output 18 _ _ _ (by decide) e18five
  have eq18five := congrArg (fun P : List Nat => P.getD 4 0) out18five
  change (a 18 4+(a 18 3+1)/10)%10+
    (a 18 3+(a 18 4+c 18 5)/10)%10=15 at eq18five
  have fifth := phase18_eight_seventeen_to_fifteen
    (a 18 3) (a 18 4) (c 18 5)
    fourth (g18five.1 _ (by simp)) g18five.2 eq18five
  have e18six := caps_window_partial_edge width rows hc b hb
    18 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 6) ((Q 19).take 6) (c 18 6)=true at e18six
  rw [p18six,p19six] at e18six
  have g18six := partial_bounds _ _ _ _ e18six
  have out18six := stationary_output 18 _ _ _ (by decide) e18six
  have eq18six := congrArg (fun P : List Nat => P.getD 5 0) out18six
  change (a 18 5+(a 18 4+(a 18 3+1)/10)/10)%10+
    (a 18 4+(a 18 5+c 18 6)/10)%10=14 at eq18six
  have carryfour : (a 18 3+1)/10≤1 :=
    repair_carry_upper (a 18 3) 1
      (repair_pair_upper (a 18 3) 8 17 fourth (by decide) (by decide)) (by decide)
  have stablefive := carry_stable_below_nine (a 18 4) ((a 18 3+1)/10)
    (repair_pair_remainder (a 18 4) 7 16 fifth (by decide) (by decide)) carryfour
  rw [stablefive] at eq18six
  have sixth := phase18_seven_sixteen_to_fourteen
    (a 18 4) (a 18 5) (c 18 6)
    fifth (g18six.1 _ (by simp)) g18six.2 eq18six
  have e18seven := caps_window_partial_edge width rows hc b hb
    18 (by decide) 7 (by decide) hw7
  change partialEdgeB 18 ((Q 18).take 7) ((Q 19).take 7) (c 18 7)=true at e18seven
  rw [p18seven,h19] at e18seven
  have g18seven := partial_bounds _ _ _ _ e18seven
  have out18seven := stationary_output 18 _ _ _ (by decide) e18seven
  have eq18seven := congrArg (fun P : List Nat => P.getD 6 0) out18seven
  change (a 18 6+(a 18 5+(a 18 4+(a 18 3+1)/10)/10)/10)%10+
    (a 18 5+(a 18 6+c 18 7)/10)%10=0 at eq18seven
  have lower := seven_sixteen_output_lower
    (a 18 5) (a 18 6) (c 18 7)
    ((a 18 5+(a 18 4+(a 18 3+1)/10)/10)/10) 0
    sixth (g18seven.1 _ (by simp)) g18seven.2 eq18seven
  exact (by decide : ¬6≤0) lower

private theorem caps_phase18_high_history_domains
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (h18 : (rows.getD (b+18) []).take 3=[1,15,17])
    (h19 : (rows.getD (b+19) []).take 7=[6,7,14,11,5,9,11] ∨
      (rows.getD (b+19) []).take 7=[6,7,14,11,5,14,10]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    (Q 19).take 7=[6,7,14,11,5,9,11] ∧
    (Q 18).take 7=[1,15,17,a 18 3,a 18 4,a 18 5,a 18 6] ∧
    (a 18 3=3 ∨ a 18 3=12) ∧ (a 18 4=2 ∨ a 18 4=11) ∧
    (a 18 5=7 ∨ a 18 5=16) ∧ (a 18 6=4 ∨ a 18 6=13) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 18).take 3=[1,15,17] at h18
  change (Q 19).take 7=[6,7,14,11,5,9,11] ∨
    (Q 19).take 7=[6,7,14,11,5,14,10] at h19
  change (Q 19).take 7=[6,7,14,11,5,9,11] ∧
    (Q 18).take 7=[1,15,17,a 18 3,a 18 4,a 18 5,a 18 6] ∧
    (a 18 3=3 ∨ a 18 3=12) ∧ (a 18 4=2 ∨ a 18 4=11) ∧
    (a 18 5=7 ∨ a 18 5=16) ∧ (a 18 6=4 ∨ a 18 6=13)
  have hlen (s : Nat) (hs : s≤19) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_block_phase_lt b s hb (Nat.le_trans hs (by decide)))).source_length
  have p19four : (Q 19).take 4=[6,7,14,11] := by
    rcases h19 with h | h <;>
      simpa [List.take_take] using congrArg (fun P : List Nat => P.take 4) h
  have p19five : (Q 19).take 5=[6,7,14,11,5] := by
    rcases h19 with h | h <;>
      simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h
  have p19six : (Q 19).take 6=[6,7,14,11,5,a 19 5] := by
    rw [take_succ_getD (Q 19) 5
      (repair_room_from_width width (Q 19).length 5 7 hw7 (hlen 19 (by decide)) (by decide)),p19five] <;> rfl
  have sixth19 : a 19 5=9 ∨ a 19 5=14 := by
    rcases h19 with h | h
    · have v := getD_from_take (Q 19) _ 7 h 5 (by decide)
      change a 19 5=9 at v
      exact Or.inl v
    · have v := getD_from_take (Q 19) _ 7 h 5 (by decide)
      change a 19 5=14 at v
      exact Or.inr v
  have p18four : (Q 18).take 4=[1,15,17,a 18 3] := by
    rw [take_succ_getD (Q 18) 3
      (repair_room_from_width width (Q 18).length 3 7 hw7 (hlen 18 (by decide)) (by decide)),h18] <;> rfl
  have p18five : (Q 18).take 5=[1,15,17,a 18 3,a 18 4] := by
    rw [take_succ_getD (Q 18) 4
      (repair_room_from_width width (Q 18).length 4 7 hw7 (hlen 18 (by decide)) (by decide)),p18four] <;> rfl
  have p18six : (Q 18).take 6=[1,15,17,a 18 3,a 18 4,a 18 5] := by
    rw [take_succ_getD (Q 18) 5
      (repair_room_from_width width (Q 18).length 5 7 hw7 (hlen 18 (by decide)) (by decide)),p18five] <;> rfl
  have p18seven : (Q 18).take 7=[1,15,17,a 18 3,a 18 4,a 18 5,a 18 6] := by
    rw [take_succ_getD (Q 18) 6
      (repair_room_from_width width (Q 18).length 6 7 hw7 (hlen 18 (by decide)) (by decide)),p18six] <;> rfl
  have e18four := caps_window_partial_edge width rows hc b hb
    18 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 4) ((Q 19).take 4) (c 18 4)=true at e18four
  rw [p18four,p19four] at e18four
  have g18four := partial_bounds _ _ _ _ e18four
  have out18four := stationary_output 18 _ _ _ (by decide) e18four
  have eq18four := congrArg (fun P : List Nat => P.getD 3 0) out18four
  change (a 18 3+1)%10+(17+(a 18 3+c 18 4)/10)%10=11 at eq18four
  have fourth := phase18_seventeen_to_eleven (a 18 3) (c 18 4)
    (g18four.1 _ (by simp)) g18four.2 eq18four
  have e18five := caps_window_partial_edge width rows hc b hb
    18 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 5) ((Q 19).take 5) (c 18 5)=true at e18five
  rw [p18five,p19five] at e18five
  have g18five := partial_bounds _ _ _ _ e18five
  have out18five := stationary_output 18 _ _ _ (by decide) e18five
  have eq18five := congrArg (fun P : List Nat => P.getD 4 0) out18five
  change (a 18 4+(a 18 3+1)/10)%10+
    (a 18 3+(a 18 4+c 18 5)/10)%10=5 at eq18five
  have fifth := phase18_three_twelve_to_five
    (a 18 3) (a 18 4) (c 18 5)
    fourth (g18five.1 _ (by simp)) g18five.2 eq18five
  have e18six := caps_window_partial_edge width rows hc b hb
    18 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤7) hw7)
  change partialEdgeB 18 ((Q 18).take 6) ((Q 19).take 6) (c 18 6)=true at e18six
  rw [p18six,p19six] at e18six
  have g18six := partial_bounds _ _ _ _ e18six
  have out18six := stationary_output 18 _ _ _ (by decide) e18six
  have eq18six := congrArg (fun P : List Nat => P.getD 5 0) out18six
  change (a 18 5+(a 18 4+(a 18 3+1)/10)/10)%10+
    (a 18 4+(a 18 5+c 18 6)/10)%10=a 19 5 at eq18six
  have upper := two_eleven_output_upper
    (a 18 4) (a 18 5) (c 18 6) ((a 18 4+(a 18 3+1)/10)/10) (a 19 5)
    fifth (g18six.1 _ (by simp)) g18six.2 eq18six
  have sixth19nine : a 19 5=9 :=
    repair_nine_fourteen_select (a 19 5) sixth19 upper
  have p19seven : (Q 19).take 7=[6,7,14,11,5,9,11] := by
    rcases h19 with h | h
    · exact h
    · have v := getD_from_take (Q 19) _ 7 h 5 (by decide)
      change a 19 5=14 at v
      exact False.elim ((by decide : (9:Nat)≠14) (sixth19nine.symm.trans v))
  have carryfour : (a 18 3+1)/10≤1 :=
    repair_carry_upper (a 18 3) 1
      (repair_pair_upper (a 18 3) 3 12 fourth (by decide) (by decide)) (by decide)
  have stablefive := carry_stable_below_nine (a 18 4) ((a 18 3+1)/10)
    (repair_pair_remainder (a 18 4) 2 11 fifth (by decide) (by decide)) carryfour
  rw [stablefive,sixth19nine] at eq18six
  have sixth := phase18_two_eleven_to_nine
    (a 18 4) (a 18 5) (c 18 6)
    fifth (g18six.1 _ (by simp)) g18six.2 eq18six
  have e18seven := caps_window_partial_edge width rows hc b hb
    18 (by decide) 7 (by decide) hw7
  change partialEdgeB 18 ((Q 18).take 7) ((Q 19).take 7) (c 18 7)=true at e18seven
  rw [p18seven,p19seven] at e18seven
  have g18seven := partial_bounds _ _ _ _ e18seven
  have out18seven := stationary_output 18 _ _ _ (by decide) e18seven
  have eq18seven := congrArg (fun P : List Nat => P.getD 6 0) out18seven
  change (a 18 6+(a 18 5+(a 18 4+(a 18 3+1)/10)/10)/10)%10+
    (a 18 5+(a 18 6+c 18 7)/10)%10=11 at eq18seven
  have carryfive : (a 18 4)/10≤1 := by
    simpa only [Nat.add_zero] using
      (repair_carry_upper (a 18 4) 0
        (repair_pair_upper (a 18 4) 2 11 fifth (by decide) (by decide)) (by decide))
  have stablesix := carry_stable_below_nine (a 18 5) ((a 18 4)/10)
    (repair_pair_remainder (a 18 5) 7 16 sixth (by decide) (by decide)) carryfive
  rw [stablefive,stablesix] at eq18seven
  have seventh := phase18_seven_sixteen_to_eleven
    (a 18 5) (a 18 6) (c 18 7)
    sixth (g18seven.1 _ (by simp)) g18seven.2 eq18seven
  exact ⟨p19seven,p18seven,fourth,fifth,sixth,seventh⟩

private theorem caps_phase16_high_history_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (h16 : (rows.getD (b+16) []).take 3=
      [17,(rows.getD (b+16) []).getD 1 0,(rows.getD (b+16) []).getD 2 0])
    (h161 : (rows.getD (b+16) []).getD 1 0=2 ∨
      (rows.getD (b+16) []).getD 1 0=11)
    (h162 : (rows.getD (b+16) []).getD 2 0=5 ∨
      (rows.getD (b+16) []).getD 2 0=14)
    (h163 : (rows.getD (b+16) []).getD 3 0=3 ∨
      (rows.getD (b+16) []).getD 3 0=12)
    (h17 : (rows.getD (b+17) []).take 3=[10,7,8])
    (h173 : highCarry (b+17) (rows.getD (b+17) []) 3=1)
    (R S F Z : Nat) (hR : R=3 ∨ R=12) (hS : S=2 ∨ S=11)
    (hF : F=7 ∨ F=16) (hZ : Z=4 ∨ Z=13)
    (h18 : (rows.getD (b+18) []).take 7=[1,15,17,R,S,F,Z]) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 16).take 3=[17,a 16 1,a 16 2] at h16
  change a 16 1=2 ∨ a 16 1=11 at h161
  change a 16 2=5 ∨ a 16 2=14 at h162
  change a 16 3=3 ∨ a 16 3=12 at h163
  change (Q 17).take 3=[10,7,8] at h17
  change c 17 3=1 at h173
  change (Q 18).take 7=[1,15,17,R,S,F,Z] at h18
  have hlen (s : Nat) (hs : s≤18) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_block_phase_lt b s hb (Nat.le_trans hs (by decide)))).source_length
  have p18four : (Q 18).take 4=[1,15,17,R] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 4) h18
  have p18five : (Q 18).take 5=[1,15,17,R,S] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h18
  have p18six : (Q 18).take 6=[1,15,17,R,S,F] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) h18
  have p16four : (Q 16).take 4=[17,a 16 1,a 16 2,a 16 3] := by
    rw [take_succ_getD (Q 16) 3
      (repair_room_from_width width (Q 16).length 3 8 hw8 (hlen 16 (by decide)) (by decide)),h16] <;> rfl
  have p16five : (Q 16).take 5=[17,a 16 1,a 16 2,a 16 3,a 16 4] := by
    rw [take_succ_getD (Q 16) 4
      (repair_room_from_width width (Q 16).length 4 8 hw8 (hlen 16 (by decide)) (by decide)),p16four] <;> rfl
  have p16six : (Q 16).take 6=[17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5] := by
    rw [take_succ_getD (Q 16) 5
      (repair_room_from_width width (Q 16).length 5 8 hw8 (hlen 16 (by decide)) (by decide)),p16five] <;> rfl
  have p16seven : (Q 16).take 7=
      [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6] := by
    rw [take_succ_getD (Q 16) 6
      (repair_room_from_width width (Q 16).length 6 8 hw8 (hlen 16 (by decide)) (by decide)),p16six] <;> rfl
  have p16eight : (Q 16).take 8=
      [17,a 16 1,a 16 2,a 16 3,a 16 4,a 16 5,a 16 6,a 16 7] := by
    rw [take_succ_getD (Q 16) 7
      (repair_room_from_width width (Q 16).length 7 8 hw8 (hlen 16 (by decide)) (by decide)),p16seven] <;> rfl
  have p17four : (Q 17).take 4=[10,7,8,a 17 3] := by
    rw [take_succ_getD (Q 17) 3
      (repair_room_from_width width (Q 17).length 3 8 hw8 (hlen 17 (by decide)) (by decide)),h17] <;> rfl
  have e17four := caps_window_partial_edge width rows hc b hb
    17 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤8) hw8)
  change partialEdgeB 17 ((Q 17).take 4) ((Q 18).take 4) (c 17 4)=true at e17four
  rw [p17four,p18four] at e17four
  have g17four := partial_bounds _ _ _ _ e17four
  have out17four := stationary_output 17 _ _ _ (by decide) e17four
  have eq17four := congrArg (fun P : List Nat => P.getD 3 0) out17four
  change (a 17 3)%10+(a 17 3+c 17 4)%10=R at eq17four
  have step17three := high_carry_step (b+17) (Q 17) 3
    (repair_room_from_width width (Q 17).length 3 8 hw8 (hlen 17 (by decide)) (by decide))
  change c 17 3=(a 17 3+c 17 4)/10 at step17three
  have fourth17 := phase17_high_to_three_twelve (a 17 3) (c 17 4) R
    (g17four.1 _ (by simp)) g17four.2 hR
    (step17three.symm.trans h173) eq17four

  have e16five := caps_window_partial_edge width rows hc b hb
    16 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤8) hw8)
  change partialEdgeB 16 ((Q 16).take 5) ((Q 17).take 4) (c 16 5)=true at e16five
  rw [p16five,p17four] at e16five
  have g16five := partial_bounds _ _ _ _ e16five
  have out16five := moving_output 16 _ _ _ (by decide) e16five
  have eq16five := congrArg (fun P : List Nat => P.getD 3 0) out16five
  change (a 16 4+(a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10)%10+
    (a 16 3+(a 16 4+c 16 5)/10)%10=a 17 3 at eq16five
  have carrytwo : (a 16 1+1)/10≤1 :=
    repair_carry_upper (a 16 1) 1
      (repair_pair_upper (a 16 1) 2 11 h161 (by decide) (by decide)) (by decide)
  have carrythree : (a 16 2+(a 16 1+1)/10)/10≤1 :=
    repair_carry_upper (a 16 2) ((a 16 1+1)/10)
      (repair_pair_upper (a 16 2) 5 14 h162 (by decide) (by decide)) carrytwo
  have stablefour := carry_stable_below_nine
    (a 16 3) ((a 16 2+(a 16 1+1)/10)/10)
    (repair_pair_remainder (a 16 3) 3 12 h163 (by decide) (by decide)) carrythree
  rw [stablefour] at eq16five
  have upperfour := three_twelve_output_upper
    (a 16 3) (a 16 4) (c 16 5) ((a 16 3)/10) (a 17 3)
    h163 (g16five.1 _ (by simp)) g16five.2 eq16five
  have fourth17fixed : a 17 3=11 ∧ c 17 4=1 ∧ R=3 :=
    repair_fourth17_join (a 17 3) (c 17 4) R fourth17 upperfour
  have fifth16 := phase16_three_twelve_to_eleven
    (a 16 3) (a 16 4) (c 16 5) h163
    (g16five.1 _ (by simp)) g16five.2
    (by simpa only [fourth17fixed.1] using eq16five)

  have p17five : (Q 17).take 5=[10,7,8,11,a 17 4] := by
    rw [take_succ_getD (Q 17) 4
      (repair_room_from_width width (Q 17).length 4 8 hw8 (hlen 17 (by decide)) (by decide)),p17four,fourth17fixed.1] <;> rfl
  have p17six : (Q 17).take 6=[10,7,8,11,a 17 4,a 17 5] := by
    rw [take_succ_getD (Q 17) 5
      (repair_room_from_width width (Q 17).length 5 8 hw8 (hlen 17 (by decide)) (by decide)),p17five] <;> rfl
  have p17seven : (Q 17).take 7=[10,7,8,11,a 17 4,a 17 5,a 17 6] := by
    rw [take_succ_getD (Q 17) 6
      (repair_room_from_width width (Q 17).length 6 8 hw8 (hlen 17 (by decide)) (by decide)),p17six] <;> rfl
  have e17five := caps_window_partial_edge width rows hc b hb
    17 (by decide) 5 (by decide) (Nat.le_trans (by decide : 5≤8) hw8)
  change partialEdgeB 17 ((Q 17).take 5) ((Q 18).take 5) (c 17 5)=true at e17five
  rw [p17five,p18five] at e17five
  have g17five := partial_bounds _ _ _ _ e17five
  have out17five := stationary_output 17 _ _ _ (by decide) e17five
  have eq17five := congrArg (fun P : List Nat => P.getD 4 0) out17five
  change (a 17 4+1)%10+(a 17 4+c 17 5)%10=S at eq17five
  have step17four := high_carry_step (b+17) (Q 17) 4
    (repair_room_from_width width (Q 17).length 4 8 hw8 (hlen 17 (by decide)) (by decide))
  change c 17 4=(a 17 4+c 17 5)/10 at step17four
  have fifth17 := phase17_high_to_two_eleven (a 17 4) (c 17 5) S
    (g17five.1 _ (by simp)) g17five.2 hS
    (step17four.symm.trans fourth17fixed.2.1) eq17five
  have fifth17domain : a 17 4=10 ∨ a 17 4=15 :=
    fifth17.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have low17five : (a 17 4+1)/10=1 :=
    repair_ten_fifteen_carry (a 17 4) fifth17domain

  have e16six := caps_window_partial_edge width rows hc b hb
    16 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤8) hw8)
  change partialEdgeB 16 ((Q 16).take 6) ((Q 17).take 5) (c 16 6)=true at e16six
  rw [p16six,p17five] at e16six
  have g16six := partial_bounds _ _ _ _ e16six
  have out16six := moving_output 16 _ _ _ (by decide) e16six
  have eq16six := congrArg (fun P : List Nat => P.getD 4 0) out16six
  change (a 16 5+(a 16 4+(a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10)/10)%10+
    (a 16 4+(a 16 5+c 16 6)/10)%10=a 17 4 at eq16six
  have carryfour : (a 16 3)/10≤1 := by
    simpa only [Nat.add_zero] using
      (repair_carry_upper (a 16 3) 0
        (repair_pair_upper (a 16 3) 3 12 h163 (by decide) (by decide)) (by decide))
  have stablefive := carry_stable_below_nine (a 16 4) ((a 16 3)/10)
    (repair_pair_remainder (a 16 4) 8 17 fifth16 (by decide) (by decide)) carryfour
  rw [stablefour,stablefive] at eq16six
  have sixth16 := phase16_eight_seventeen_to_ten_fifteen
    (a 16 4) (a 16 5) (c 16 6) (a 17 4)
    fifth16 (g16six.1 _ (by simp)) g16six.2 fifth17domain eq16six
  have sixth16mod : (a 16 5)%10≤8 :=
    repair_sixth_remainder (a 16 5) (a 17 4) sixth16
  have e16seven := caps_window_partial_edge width rows hc b hb
    16 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤8) hw8)
  change partialEdgeB 16 ((Q 16).take 7) ((Q 17).take 6) (c 16 7)=true at e16seven
  rw [p16seven,p17six] at e16seven
  have g16seven := partial_bounds _ _ _ _ e16seven
  have out16seven := moving_output 16 _ _ _ (by decide) e16seven
  have eq16seven := congrArg (fun P : List Nat => P.getD 5 0) out16seven
  change
    (a 16 6+(a 16 5+(a 16 4+(a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10)/10)/10)%10+
    (a 16 5+(a 16 6+c 16 7)/10)%10=a 17 5 at eq16seven
  have carryfive : (a 16 4)/10≤1 := by
    simpa only [Nat.add_zero] using
      (repair_carry_upper (a 16 4) 0
        (repair_pair_upper (a 16 4) 8 17 fifth16 (by decide) (by decide)) (by decide))
  have stablesix := carry_stable_below_nine (a 16 5) ((a 16 4)/10)
    sixth16mod carryfive
  rw [stablefour,stablefive,stablesix] at eq16seven
  have e17six := caps_window_partial_edge width rows hc b hb
    17 (by decide) 6 (by decide) (Nat.le_trans (by decide : 6≤8) hw8)
  change partialEdgeB 17 ((Q 17).take 6) ((Q 18).take 6) (c 17 6)=true at e17six
  rw [p17six,p18six] at e17six
  have g17six := partial_bounds _ _ _ _ e17six
  have out17six := stationary_output 17 _ _ _ (by decide) e17six
  have eq17six := congrArg (fun P : List Nat => P.getD 5 0) out17six
  change (a 17 5+(a 17 4+1)/10)%10+
    (a 17 5+c 17 6)%10=F at eq17six
  rw [low17five] at eq17six
  have step17five := high_carry_step (b+17) (Q 17) 5
    (repair_room_from_width width (Q 17).length 5 8 hw8 (hlen 17 (by decide)) (by decide))
  change c 17 5=(a 17 5+c 17 6)/10 at step17five
  have fifth17fixed : a 17 4=15 ∧ c 17 5=0 := by
    rcases fifth17 with low | high
    · have domain : a 16 5=2 ∨ a 16 5=11 :=
        repair_sixth_ten (a 16 5) (a 17 4) sixth16 low.1
      have upper := two_eleven_output_upper
        (a 16 5) (a 16 6) (c 16 7) ((a 16 5)/10) (a 17 5)
        domain (g16seven.1 _ (by simp)) g16seven.2 eq16seven
      have inverse := phase17_high_to_seven_sixteen
        (a 17 5) (c 17 6) F (g17six.1 _ (by simp)) g17six.2 hF
        (step17five.symm.trans low.2.2) eq17six
      exact False.elim (repair_high_sixth_false (a 17 5) (c 17 6) F inverse upper)
    · exact ⟨high.1,high.2.2⟩
  have sixth16high : a 16 5=7 ∨ a 16 5=16 :=
    repair_sixth_fifteen (a 16 5) (a 17 4) sixth16 fifth17fixed.1
  have sixth17 := phase17_zero_to_seven_sixteen
    (a 17 5) (c 17 6) F (g17six.1 _ (by simp)) g17six.2 hF
    (step17five.symm.trans fifth17fixed.2) eq17six
  have lowersix := seven_sixteen_output_lower
    (a 16 5) (a 16 6) (c 16 7) ((a 16 5)/10) (a 17 5)
    sixth16high (g16seven.1 _ (by simp)) g16seven.2 eq16seven
  have sixth17fixed : a 17 5=7 ∧ c 17 6=1 :=
    repair_zero_sixth_join (a 17 5) (c 17 6) F sixth17 lowersix

  have e17seven := caps_window_partial_edge width rows hc b hb
    17 (by decide) 7 (by decide) (Nat.le_trans (by decide : 7≤8) hw8)
  change partialEdgeB 17 ((Q 17).take 7) ((Q 18).take 7) (c 17 7)=true at e17seven
  rw [p17seven,h18] at e17seven
  have g17seven := partial_bounds _ _ _ _ e17seven
  have out17seven := stationary_output 17 _ _ _ (by decide) e17seven
  have eq17seven := congrArg (fun P : List Nat => P.getD 6 0) out17seven
  change (a 17 6+(a 17 5+(a 17 4+1)/10)/10)%10+
    (a 17 6+c 17 7)%10=Z at eq17seven
  have low17six : (a 17 5+(a 17 4+1)/10)/10=0 := by
    rw [low17five,sixth17fixed.1] <;> rfl
  simp only [low17six,Nat.add_zero] at eq17seven
  have step17six := high_carry_step (b+17) (Q 17) 6
    (repair_room_from_width width (Q 17).length 6 8 hw8 (hlen 17 (by decide)) (by decide))
  change c 17 6=(a 17 6+c 17 7)/10 at step17six
  have seventh17 := phase17_high_to_four_thirteen
    (a 17 6) (c 17 7) Z (g17seven.1 _ (by simp)) g17seven.2 hZ
    (step17six.symm.trans sixth17fixed.2) eq17seven
  have lowerseven : 12≤a 17 6 := by
    rcases seventh17 with small | large
    · simpa only [small.1] using (by decide : 12≤12)
    · simpa only [large.1] using (by decide : 12≤16)
  have witness := phase16_seven_sixteen_to_seven
    (a 16 5) (a 16 6) (c 16 7)
    sixth16high (g16seven.1 _ (by simp)) g16seven.2
    (by simpa only [sixth17fixed.1] using eq16seven)
  have witness_domain : a 16 6=0 ∨ (a 16 6=9 ∧ c 16 7=1) := by
    rcases witness with zero | nine
    · exact Or.inl zero
    · exact Or.inr nine.2
  have e16eight := caps_window_partial_edge width rows hc b hb
    16 (by decide) 8 (by decide) hw8
  change partialEdgeB 16 ((Q 16).take 8) ((Q 17).take 7) (c 16 8)=true at e16eight
  rw [p16eight,p17seven] at e16eight
  have g16eight := partial_bounds _ _ _ _ e16eight
  have out16eight := moving_output 16 _ _ _ (by decide) e16eight
  have eq16eight := congrArg (fun P : List Nat => P.getD 6 0) out16eight
  change
    (a 16 7+(a 16 6+(a 16 5+(a 16 4+
      (a 16 3+(a 16 2+(a 16 1+1)/10)/10)/10)/10)/10)/10)%10+
    (a 16 6+(a 16 7+c 16 8)/10)%10=a 17 6 at eq16eight
  rw [stablefour,stablefive,stablesix] at eq16eight
  have step16seven := high_carry_step (b+16) (Q 16) 7
    (repair_room_from_width width (Q 16).length 7 8 hw8 (hlen 16 (by decide)) (by decide))
  change c 16 7=(a 16 7+c 16 8)/10 at step16seven
  have upperseven := phase16_zero_nine_next_upper
    (a 16 6) (a 16 7) (c 16 7) (c 16 8)
    ((a 16 6+(a 16 5)/10)/10) (a 17 6)
    witness_domain g16seven.2 step16seven eq16eight
  exact (by decide : ¬12≤10) (Nat.le_trans lowerseven upperseven)

theorem caps_phase20_prefix_ne_three_twelve_nine_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+20) []).take 7≠[12,15,9,3,12,9,2] := by
  intro h20
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 20).take 7=[12,15,9,3,12,9,2] at h20
  have len20 : (Q 20).length=width :=
    (caps_head_data width rows hc (b+20) (repair_block_phase_lt b 20 hb (by decide))).source_length
  have hw7 : 7≤width := by
    have count := congrArg List.length h20
    simp only [List.length_take,List.length_cons,List.length_nil] at count
    omega
  have h20three : (Q 20).take 3=[12,15,9] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 3) h20
  have earlier := caps_original16_to19_core width rows hc b hb h20three
  change (Q 16).take 3=[17,a 16 1,a 16 2] ∧
    (a 16 1=2 ∨ a 16 1=11) ∧ (a 16 2=5 ∨ a 16 2=14) ∧ c 19 3=1 ∧
    (((Q 19).take 3=[6,7,9] ∧ (Q 18).take 3=[1,15,12] ∧
        (Q 17).take 3=[10,7,6] ∧ c 17 3=0) ∨
     ((Q 19).take 3=[6,7,14] ∧ (Q 18).take 3=[1,15,17] ∧
        (Q 17).take 3=[10,7,8] ∧ c 17 3=1 ∧ (a 16 3=3 ∨ a 16 3=12))) at earlier
  rcases earlier with ⟨p16,second16,third16,high19,low | high⟩
  · have histories := caps_phase19_target_seven_profiles
      width rows hc b hb hw7 9 (Or.inl rfl) low.1 high19 h20
    rcases histories with ⟨ht,h⟩ | ⟨ht,h⟩ | ⟨ht,h⟩
    · exact caps_phase18_low_history_impossible
        width rows hc b hb hw7 low.2.1 h
    · cases ht
    · cases ht
  · have histories := caps_phase19_target_seven_profiles
      width rows hc b hb hw7 14 (Or.inr rfl) high.1 high19 h20
    have selected :
        (Q 19).take 7=[6,7,14,11,5,9,11] ∨
        (Q 19).take 7=[6,7,14,11,5,14,10] := by
      rcases histories with ⟨ht,h⟩ | ⟨ht,h⟩ | ⟨ht,h⟩
      · cases ht
      · exact Or.inl h
      · exact Or.inr h
    have source18 := caps_phase18_high_history_domains
      width rows hc b hb hw7 high.2.1 selected
    change (Q 19).take 7=[6,7,14,11,5,9,11] ∧
      (Q 18).take 7=[1,15,17,a 18 3,a 18 4,a 18 5,a 18 6] ∧
      (a 18 3=3 ∨ a 18 3=12) ∧ (a 18 4=2 ∨ a 18 4=11) ∧
      (a 18 5=7 ∨ a 18 5=16) ∧ (a 18 6=4 ∨ a 18 6=13) at source18
    have seventh19 := getD_from_take (Q 19) _ 7 source18.1 6 (by decide)
    change a 19 6=11 at seventh19
    have hw8 : 8≤width := by
      by_cases wide : 8≤width
      · exact wide
      · have exactwidth : width=7 := repair_width_seven width hw7 wide
        have tail := caps_scalar_tail width rows hc (b+19) (repair_block_phase_lt b 19 hb (by decide))
        rw [exactwidth] at tail
        change a 19 6=scalar (b+19) at tail
        have different : scalar (b+19)≠11 := by
          rcases hb with rfl | rfl | rfl <;> decide +kernel
        exact False.elim (different (tail.symm.trans seventh19))
    exact caps_phase16_high_history_impossible
      width rows hc b hb hw8 p16 second16 third16 high.2.2.2.2
      high.2.2.1 high.2.2.2.1
      (a 18 3) (a 18 4) (a 18 5) (a 18 6)
      source18.2.2.1 source18.2.2.2.1
      source18.2.2.2.2.1 source18.2.2.2.2.2 source18.2.1

#print axioms caps_phase20_prefix_ne_three_twelve_nine_two
end W20ScalarT240.Terminal20ThreeTwelveNineTwoCut
