import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve

/-!
Original26 second5, supplied by the exact source-reviewed phase25 core,
raises the third coefficient of the SAME original27 row to at least5.
The separate original27 depth3 edge then gives original28 third9 or
at least11. In particular original28 third10 is impossible; the valid
coefficient9 wrap is retained.

The four private structural helpers are exact credited source-text
copies from c04b9e4186824574f7ebc7e273e4579923cd5171. The phase25 core
is an explicit pending public dependency, not an accepted result.
All other imports are accepted physical foundations. No extra width,
chosen suffix inlet, clock27 tail obstruction, census or native
verification is introduced. Compilation and official replay pending.
-/
namespace W20ScalarT240.Terminal27ThirdFiveBound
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

private theorem phase26_five_third_lower (z c T : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 26 [17,5,z] [14,13,T] c=true) :
    5≤T := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change z%10+(5+(z+c)/10)%10=T at e2
  have hk : (z+c)/10≤1 := by omega
  have hsmall : 5+(z+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e2
  omega

private theorem phase27_thirteen_third_gap (z c T : Nat)
    (hz : z≤18) (hc : c≤1) (hlower : 5≤z)
    (he : partialEdgeB 27 [14,13,z] [9,7,T] c=true) :
    T=9 ∨ 11≤T := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 4+(13+(z+c)/10)%10=7 at e1
  change (z+1)%10+(z+c)%10=T at e2
  have hk : (z+c)/10≤1 := by omega
  have hzero : (z+c)/10=0 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e1
  have hsmall : z+c<10 := by omega
  by_cases hz9 : z=9
  · have hc0 : c=0 := by omega
    left
    simpa [hz9,hc0] using e2.symm
  · have hplus : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt hplus,Nat.mod_eq_of_lt hsmall] at e2
    right
    omega

/-- The SAME original26/27 history gives third27 at least5 and excludes
third28=10, independently at offsets0,80,160. The value9 remains valid
in the local final coordinate calculation. -/
theorem caps_phase27_third_ge_five_and_phase28_third_ne_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    5≤(rows.getD (b+27) []).getD 2 0 ∧
    (rows.getD (b+28) []).getD 2 0≠10 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 5≤a 27 2 ∧ a 28 2≠10
  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds
    width rows hc b hb
  change a 25 1=12 ∧ c 25 2=1 ∧ a 26 1=5 ∧
    a 27 1=13 ∧ c 27 2=0 ∧ a 28 1=7 at seconds
  have second26 : a 26 1=5 := seconds.2.2.1
  have second27 : a 27 1=13 := seconds.2.2.2.1
  have second28 : a 28 1=7 := seconds.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head26 : a 26 0=17 := earlier.1
  have head27 : a 27 0=14 := earlier.2
  have port28 : (leftRow (b+28)).getD (cut (b+28)%20) 0=9 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 : a 28 0=9 :=
    (caps_head_bulk_except45 width rows hc (b+28) (by omega) (by omega)).trans port28
  have p26 : (Q 26).take 3=[17,5,a 26 2] := by
    have h := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at h
    simpa only [head26,second26] using h
  have p27 : (Q 27).take 3=[14,13,a 27 2] := by
    have h := three_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 3=[a 27 0,a 27 1,a 27 2] at h
    simpa only [head27,second27] using h
  have p28 : (Q 28).take 3=[9,7,a 28 2] := by
    have h := three_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 3=[a 28 0,a 28 1,a 28 2] at h
    simpa only [head28,second28] using h
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 3 (by decide) hw3
  change partialEdgeB 26 ((Q 26).take 3) ((Q 27).take 3) (c 26 3)=true at e26
  rw [p26,p27] at e26
  have g26 := partial_bounds 26 _ _ _ e26
  have lower27 := phase26_five_third_lower (a 26 2) (c 26 3) (a 27 2)
    (g26.1 _ (by simp)) g26.2 e26
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27
  rw [p27,p28] at e27
  have g27 := partial_bounds 27 _ _ _ e27
  have gap28 := phase27_thirteen_third_gap (a 27 2) (c 27 3) (a 28 2)
    (g27.1 _ (by simp)) g27.2 lower27 e27
  refine ⟨lower27,?_⟩
  rcases gap28 with h9 | hlarge <;> omega

#print axioms caps_phase27_third_ge_five_and_phase28_third_ne_ten
end W20ScalarT240.Terminal27ThirdFiveBound
