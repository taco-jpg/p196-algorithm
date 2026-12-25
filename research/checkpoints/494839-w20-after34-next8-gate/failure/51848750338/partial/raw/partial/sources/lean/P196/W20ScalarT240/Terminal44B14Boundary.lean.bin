import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.ExceptionalPrefix
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-!
The original44 boundary excludes the old head4 control prefix, while a
different head9 history survives all nine complete edges124 through132.
All actual-cap projections retain their own original row and suffix carry.
The literal control supplies complete width23 words. No240-row cap witness,
native query, row-period identification or P196 decision is asserted.

The private moving-output projection follows the existing
ExceptionalPrefix/Terminal48B14Back proof pattern without changing it.
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal44B14Boundary
open ExceptionalPrefix JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (k : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z k = true) :
    (partialRaw t Q k).drop 1 = Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem coordinates44 (a b c d k : Nat) (dst : List Nat)
    (he : partialEdgeB 44 [3,a,b,c,d] dst k = true) :
    dst.getD 0 0 = a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 ∧
    dst.getD 1 0 = (b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 ∧
    dst.getD 2 0 = (c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 ∧
    dst.getD 3 0 = (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  have hout := moving_output 44 [3,a,b,c,d] dst k (by decide) he
  rw [←hout]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A true moving44 source with head3 cannot emit [4,7,13,1].
The first three output coordinates force the next output to be at least6. -/
theorem phase44_four_seven_thirteen_bound (a b c d k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (he : partialEdgeB 44 [3,a,b,c,d] [4,7,13,z] k = true) :
    (a=1 ∨ a=10) ∧ (b=6 ∨ b=15) ∧ (c=7 ∨ c=16) ∧ 6≤z := by
  have h4 : (d+k)/10≤1 := by omega
  have h3 : (c+(d+k)/10)/10≤1 := by omega
  have h2 : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(c+(d+k)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e0,e1,e2,e3⟩ := coordinates44 a b c d k [4,7,13,z] he
  change 4=a%10+(3+(a+(b+(c+(d+k)/10)/10)/10)/10)%10 at e0
  change 7=(b+a/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10 at e1
  change 13=(c+(b+a/10)/10)%10+(b+(c+(d+k)/10)/10)%10 at e2
  change z=(d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 at e3
  have ha' : a=1 ∨ a=10 := by
    rw [Nat.mod_eq_of_lt
      (show 3+(a+(b+(c+(d+k)/10)/10)/10)/10<10 by omega)] at e0
    have hnonnegative : 0≤(a+(b+(c+(d+k)/10)/10)/10)/10 := Nat.zero_le _
    have hinner_nonnegative : 0≤(b+(c+(d+k)/10)/10)/10 := Nat.zero_le _
    have bits : (a+(b+(c+(d+k)/10)/10)/10)/10=0 ∨
        (a+(b+(c+(d+k)/10)/10)/10)/10=1 := by omega
    rcases bits with hz | ho
    · rw [hz] at e0
      have ha10 : a<10 := by omega
      rw [Nat.mod_eq_of_lt ha10] at e0
      exact Or.inl (by omega)
    · rw [ho] at e0
      have ha10 : 10≤a := by
        by_cases hsmall : a<10
        · rw [Nat.mod_eq_of_lt hsmall] at e0
          omega
        · omega
      have hquot : a/10=1 := by omega
      have hrem : a%10+10=a := by omega
      exact Or.inr (by omega)
  have hb' : b=6 ∨ b=15 := by
    have bits : (b+(c+(d+k)/10)/10)/10=0 ∨
        (b+(c+(d+k)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;>
      rcases bits with hbit | hbit <;> simp [hbit] at e1 <;> omega
  have hc' : c=7 ∨ c=16 := by
    have bits : (c+(d+k)/10)/10=0 ∨ (c+(d+k)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases bits with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hhigh : 6≤(c+(d+k)/10)%10 := by
    rcases hc' with rfl | rfl <;> omega
  exact ⟨ha',hb',hc',by omega⟩

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n < Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (k : Nat)
    (he : partialEdgeB t Q Z k = true) :
    (∀ x∈Q,x≤18) ∧ k≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

/-- Original caps at all three independent laps exclude the old head4
literal. The actual44 head, fifth cell and omitted-suffix carry are retained. -/
theorem caps_phase45_four_seven_thirteen_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+45) []).take 4 ≠ [4,7,13,1] := by
  intro hbad
  let Q := rows.getD (b+44) []
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+44) (by omega)).source_length
  have hp := five_prefix Q (by omega)
  have hhead := caps_head_bulk_except45 width rows hc (b+44) (by omega) (by omega)
  have hport : (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at hhead
  rw [hport] at hhead
  change Q.getD 0 0=3 at hhead
  have he := PrefixWindow45.caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) hw5
  change partialEdgeB 44 (Q.take 5) ((rows.getD (b+45) []).take 4)
    (highCarry (b+44) Q 5)=true at he
  rw [hp,hhead,hbad] at he
  have hg := partial_bounds 44 _ _ _ he
  have h := phase44_four_seven_thirteen_bound
    (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0) (Q.getD 4 0)
    (highCarry (b+44) Q 5) 1
    (hg.1 _ (by simp)) (hg.1 _ (by simp))
    (hg.1 _ (by simp)) (hg.1 _ (by simp)) hg.2 he
  omega

def row44 : List Nat := [3,6,1,2,0,1,2,7,3] ++ List.replicate 14 2
def row45 : List Nat := [9,7,3,2,1,3,9,10,5] ++ List.replicate 14 4
def row46 : List Nat := [9,15,6,4,2,7,9,0,11] ++ List.replicate 14 8
def row47 : List Nat := [13,5,12,10,6,9,16,9,2,10] ++ List.replicate 13 16
def row48 : List Nat := [7,12,5,1,14,9,12,9,6,1] ++ List.replicate 13 14
def row49 : List Nat := [10,8,6,6,5,3,2,16,7,6] ++ List.replicate 13 10
def row50 : List Nat := [0,17,12,12,10,6,5,12,15,13,1] ++ List.replicate 12 2
def row51 : List Nat := [6,8,11,6,4,7,11,8,9,10,5,3] ++ List.replicate 11 4
def row52 : List Nat := [13,17,2,13,8,15,2,18,9,0,11,6] ++ List.replicate 11 8
def row53 : List Nat := [12,10,6,12,14,8,11,8,10,2,8,14] ++ List.replicate 11 16

/-- The alternative head9 survives the genuine earlier44 edge and the full
later window, with the same retained B14 wrap and Y8 temporal history. -/
theorem head_nine_nine_edge_control :
    edgeB 23 124 row44 row45 = true ∧
    edgeB 23 125 row45 row46 = true ∧
    edgeB 23 126 row46 row47 = true ∧
    edgeB 23 127 row47 row48 = true ∧
    edgeB 23 128 row48 row49 = true ∧
    edgeB 23 129 row49 row50 = true ∧
    edgeB 23 130 row50 row51 = true ∧
    edgeB 23 131 row51 row52 = true ∧
    edgeB 23 132 row52 row53 = true ∧
    row45.take 4 = [9,7,3,2] ∧
    row46.take 6 = [9,15,6,4,2,7] ∧
    lowCarry 127 row47 6 = 0 ∧ highCarry 127 row47 6 = 1 ∧
    row48.take 6 = [7,12,5,1,14,9] ∧
    lowCarry 128 row48 6 = 1 ∧ highCarry 128 row48 6 = 1 ∧
    row49.getD 4 0 = 5 ∧ highCarry 129 row49 5 = 0 ∧
    row50.getD 4 0 = 10 ∧
    row51.getD 4 0 = 4 ∧ highCarry 131 row51 5 = 0 ∧
    row52.take 5 = [13,17,2,13,8] ∧ highCarry 132 row52 5 = 1 ∧
    row53.take 4 = [12,10,6,12] ∧ highCarry 133 row53 4 = 1 := by
  decide +kernel

#print axioms phase44_four_seven_thirteen_bound
#print axioms caps_phase45_four_seven_thirteen_one_excluded
#print axioms head_nine_nine_edge_control
end W20ScalarT240.Terminal44B14Boundary
