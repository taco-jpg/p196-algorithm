import P196.UniformCapLeftTailDynamics.RootEightClosingFifth
import P196.UniformCapLeftTailDynamics.Phase226NinePrefix

/-! A fifth coefficient eight would impose incompatible ports on one
actual226-to227 prefix. The accepted nonneutral-cell inverse and
shifted-prefix carry theorem are reused without a new finite census. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fourth_thirteen_source (v n a c : Nat)
    (hv : v=3 ∨ v=12) (hn : n≤18) (ha : a≤1) (hc : c≤1)
    (hout : 13=(v+(n+a)/10)%10+(n+(v+c)/10)%10) :
    v=3 ∧ n=9 ∧ a=1 := by
  have hb : (n+a)/10≤1 := by omega
  rcases hv with rfl|rfl
  · have hc0 : (3+c)/10=0 := by omega
    have hm : (3+(n+a)/10)%10=3+(n+a)/10 := by omega
    rw [hc0,hm,Nat.add_zero] at hout
    have hn9 : n=9 := by
      by_cases hnlt : n<10
      · have hrem : n%10=n := Nat.mod_eq_of_lt hnlt
        rw [hrem] at hout
        omega
      · have hquo : n/10=1 := by omega
        have hrem : n%10≤8 := by omega
        omega
    subst n
    exact ⟨rfl,rfl,by omega⟩
  · have hc1 : (12+c)/10=1 := by omega
    have hm : (12+(n+a)/10)%10=2+(n+a)/10 := by omega
    have hmod : (n+1)%10<10 := Nat.mod_lt _ (by decide)
    rw [hc1,hm] at hout
    omega

/-- The actual closing prefix cannot have both the inlet required by
root fifth8 and the output port forced by the previous physical edge. -/
theorem returning_left_root_eight_fifth_ne_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≠8 := by
  intro hEight
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨A,B,hA,hrow0,hrow1⟩ := hshape.2
  have hw226 : 5≤(Q 226).length := by
    rw [returning_left_constant_width 0 Q h 226 (by decide)]
    exact hwidth
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [hrow0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have hs0 := split_five (Q 0) hwidth
  rw [hEight,hv0,hw0,hz0,hx0] at hs0
  have hd := returning_left_root_eight_closing_data Q h P0 hroot
  have hs227 := split_four (Q 227) (by omega)
  rw [hd.1,hd.2.1,hd.2.2.1] at hs227
  have hin := hd.2.2.2
  change exitCarry (prefix3 (Q 227)) 1=1 at hin
  have he := prefix3_exit (Q 227) (by omega) 1
  rw [hin] at he
  have hin' : (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)/10=1 :=
    he.symm
  have h227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  rw [hs227,hs0] at h227
  have hR : ∀ y∈prefix4 (Q 227), y≤18 := by
    intro y hy
    exact h227.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hm : tail3 (Q 227)≤18 := h227.1 _ (by simp)
  have ha : exitCarry (prefix4 (Q 227)) 1≤1 :=
    exit_bound _ 1 (by decide) hR
  have hraw := phase227_eight_fifth_output
    (prefix4 (Q 227)) (prefix5 (Q 0)) (tail3 (Q 227)) 8 hin'
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227)
  have hsum : (tail3 (Q 227)+1)%10+
      (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)%10=8 := by
    rw [Nat.add_comm]
    exact hraw.symm
  have hi := nonnine_cell_unique (tail3 (Q 227)) 13 1
    (exitCarry (prefix4 (Q 227)) 1) 1 hm (by decide) (by decide) ha (by decide)
    (by simpa using hin') (by simpa using hsum) (by rw [hsum]; decide)
  have hm13 : tail3 (Q 227)=13 := hi.1
  have hportOne : exitCarry (prefix4 (Q 227)) 1=1 := hi.2
  let n := tail4 (Q 226)
  let v := tail3 (Q 226)
  let w := tail2 (Q 226)
  let z := tail1 (Q 226)
  let x := tail0 (Q 226)
  let a := exitCarry (prefix5 (Q 226)) (tableFrame 74).lowIn
  let c := (w+(z+(x+1)/10)/10)/10
  have hf := returning_four_tail 0 Q h hwidth 226 (by decide)
  change FourTailStep true false 14 n v w z x a
    (tail3 (Q 227)) (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hf
  have hnB : n≤18 := hf.1
  have haB : a≤1 := hf.2.1
  have htwo := hf.2.2.2.1.2.2.2.1
  have hzB : z≤18 := htwo.2.1
  have hxB : x≤18 := htwo.2.2.1
  have hwB : w≤18 := htwo.2.2.2.1
  have hlist : ∀ y∈[x,z,w], y≤18 := by
    intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact hxB
    · exact hzB
    · exact hwB
  have hcB : c≤1 := by
    have hec := exit_bound [x,z,w] 1 (by decide) hlist
    simpa only [c,exitCarry] using hec
  have hfour : tail3 (Q 227)=(v+(n+a)/10)%10+(n+(v+c)/10)%10 :=
    hf.2.2.2.2
  rw [hm13] at hfour
  have hpre := returning_left_root_eight_preclosing_data Q h P0 hroot
  have hcase := fourth_thirteen_source v n a c hpre.2.2.2.1 hnB haB hcB hfour
  have hv3 : tail3 (Q 226)=3 := hcase.1
  have hn9 : tail4 (Q 226)=9 := hcase.2.1
  have hsourceOne : exitCarry (prefix5 (Q 226)) 0=1 := hcase.2.2
  have hs226 := split_five (Q 226) hw226
  rw [hn9,hv3] at hs226
  rw [hm13] at hs227
  have h226 := h 226 (by decide)
  change Accept (leftFrame (tableFrame 74) 1 5 10)
    (Q 226++[14,14]) (Q 227++[10,10]) at h226
  rw [hs226,hs227] at h226
  have hzero := phase226_nine_zero_target_port
    (prefix5 (Q 226)) (prefix4 (Q 227))
    (tail2 (Q 226)) (tail1 (Q 226)) (tail0 (Q 226))
    hsourceOne hR
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h226)
  exact Nat.zero_ne_one (hzero.symm.trans hportOne)

theorem returning_left_root_eight_fifth_le_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≤7 := by
  have hb := returning_left_root_eight_fifth_le_eight Q h P0 hroot
  have hn := returning_left_root_eight_fifth_ne_eight Q h P0 hroot
  omega

#print axioms returning_left_root_eight_fifth_ne_eight
#print axioms returning_left_root_eight_fifth_le_seven
end UniformCapLeftTailDynamics
