import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Complete phase38 prefix ending in8 forces both reverse tail ports high.
The terminal8 and the entire remaining word are retained.
Source only; native compilation is pending. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ScanState := Nat × Nat × Nat
def stepStates (states : List ScanState) (y : Nat) : List ScanState :=
  states.flatMap fun st =>
    (List.range 19).flatMap fun a =>
      ([0,1] : List Nat).flatMap fun c =>
        if (a+c)/10=st.2.1 ∧ (a+st.1)%10+st.2.2=y then
          [((a+st.1)/10,c,(a+c)%10)]
        else []
def walkStates : List ScanState → List Nat → List ScanState
  | states, [] => states
  | states, y::ys => walkStates (stepStates states y) ys

private theorem bit_mem (c : Nat) (hc : c≤1) :
    c∈([0,1] : List Nat) := by
  have hh : c=0 ∨ c=1 := by omega
  rcases hh with rfl|rfl <;> decide

/-- State membership retains the actual reflected carry of the same word. -/
theorem complete_scan_states_cover
    (G : List Nat) (i p : Nat) (states : List ScanState) (ys Z : List Nat)
    (hG : bounded G) (hi : i≤1) (hlen : ys.length≤G.length)
    (hstate : (i,exitCarry G.reverse 0,p)∈states)
    (hmap : paddedScan G i 0 p 8=ys++Z) :
    ∃ (R : List Nat) (j q : Nat),
      bounded R ∧ j≤1 ∧ Z=paddedScan R j 0 q 8 ∧
      (j,exitCarry R.reverse 0,q)∈walkStates states ys := by
  induction ys generalizing G i p states Z with
  | nil =>
    refine ⟨G,i,p,hG,hi,?_,?_⟩
    · simpa only [List.nil_append] using hmap.symm
    · simpa only [walkStates] using hstate
  | cons y ys ih =>
    cases G with
    | nil =>
      simp only [List.length_nil,List.length_cons] at hlen
      omega
    | cons a A =>
      have ha : a≤18 := hG a List.mem_cons_self
      have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
      let c := exitCarry A.reverse 0
      have hc : c≤1 := exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hport : (a+c)/10=exitCarry (a::A).reverse 0 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hcut := hmap
      rw [padded_scan_cons,List.cons_append] at hcut
      have hhead : (a+i)%10+p=y := (List.cons.inj hcut).1
      have htail : paddedScan A ((a+i)/10) 0 ((a+c)%10) 8=ys++Z :=
        (List.cons.inj hcut).2
      have hnext : ((a+i)/10,c,(a+c)%10)∈stepStates states y := by
        unfold stepStates
        apply List.mem_flatMap.mpr
        refine ⟨(i,exitCarry (a::A).reverse 0,p),hstate,?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨a,List.mem_range.mpr (by omega),?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨c,bit_mem c hc,?_⟩
        change ((a+i)/10,c,(a+c)%10)∈
          (if (a+c)/10=exitCarry (a::A).reverse 0 ∧ (a+i)%10+p=y then
            [((a+i)/10,c,(a+c)%10)] else [])
        rw [if_pos ⟨hport,hhead⟩]
        exact List.mem_cons_self
      have hi' : (a+i)/10≤1 := by omega
      have hlen' : ys.length≤A.length := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨R,j,q,hR,hj,hZ,hmem⟩ :=
        ih (G := A) (i := (a+i)/10) (p := (a+c)%10)
          (states := stepStates states y) (Z := Z)
          hA hi' hlen' hnext htail
      exact ⟨R,j,q,hR,hj,hZ,hmem⟩

private theorem zero_port_nine_cell (a c t : Nat)
    (ha : a≤18) (hc : c≤1)
    (hinput : (a+c)/10=0)
    (houtput : ((a+1)%10+9+t)/10=0) :
    a=9 ∧ c=0 ∧ t=0 := by
  have hin : a+c<10 := by omega
  have hout : (a+1)%10+9+t<10 := by omega
  have ha9 : a≤9 := by omega
  have ht : t=0 := by omega
  have hm : (a+1)%10=0 := by omega
  have haeq : a=9 := by
    by_cases hsmall : a+1<10
    · have hrem : (a+1)%10=a+1 := Nat.mod_eq_of_lt hsmall
      omega
    · omega
  have hc0 : c=0 := by omega
  exact ⟨haeq,hc0,ht⟩

/-- Zero output carry would force another leading9 and the identical
residual state. The empty input terminates at18, with reverse-one carry1. -/
theorem padded_nine_reverse_seed_nonzero
    (G : List Nat) (seed : Nat) (hG : bounded G) (hreverse : exitCarry G.reverse 0=0) :
    exitCarry (paddedScan G 1 0 9 8).reverse seed≠0 := by
  revert hG hreverse
  induction G with
  | nil =>
    intro hG hreverse
    change (18+seed)/10≠0
    omega
  | cons a A ih =>
    intro hG hreverse hzero
    have ha : a≤18 := hG a List.mem_cons_self
    have hA : bounded A := fun x hx => hG x (List.mem_cons_of_mem a hx)
    let c := exitCarry A.reverse 0
    have hc : c≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hinput : (a+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hreverse
    have houtput :
        ((a+1)%10+9+
          exitCarry (paddedScan A ((a+1)/10) 0 ((a+c)%10) 8).reverse seed)/10=0 := by
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,c]
        using hzero
    have selected := zero_port_nine_cell a c
      (exitCarry (paddedScan A ((a+1)/10) 0 ((a+c)%10) 8).reverse seed)
      ha hc hinput houtput
    have ha9 : a=9 := selected.1
    have hc0 : c=0 := selected.2.1
    have hAr : exitCarry A.reverse 0=0 := hc0
    apply ih hA hAr
    have htailZero := selected.2.2
    simpa only [ha9,hc0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using htailZero

theorem padded_nine_reverse_nonzero
    (G : List Nat) (hG : bounded G) (hreverse : exitCarry G.reverse 0=0) :
    exitCarry (paddedScan G 1 0 9 8).reverse 1≠0 :=
  padded_nine_reverse_seed_nonzero G 1 hG hreverse

private theorem seven_head_state_certificate :
    (walkStates ([(1,0,7),(1,1,8)] : List ScanState)
      [11,6,11,13,10,14,8]).all
        (fun st => decide (st=(1,0,9)))=true := by
  decide

theorem complete_phase38_eight_tail_seed_nonzero
    (G F : List Nat) (seed : Nat) (hG : bounded G) (hlen : 7≤G.length)
    (hfull : paddedScan G 1 0 (7+exitCarry G.reverse 0) 8
      =[11,6,11,13,10,14,8]++F) :
    exitCarry F.reverse seed≠0 := by
  have hr : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hstart : (1,exitCarry G.reverse 0,7+exitCarry G.reverse 0)
      ∈([(1,0,7),(1,1,8)] : List ScanState) := by
    have hc : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    rcases hc with h0|h1
    · rw [h0]; decide
    · rw [h1]; decide
  obtain ⟨R,j,q,hR,hj,hF,hstate⟩ :=
    complete_scan_states_cover G 1 (7+exitCarry G.reverse 0)
      [(1,0,7),(1,1,8)] [11,6,11,13,10,14,8] F
      hG (by decide) hlen hstart hfull
  have hforced : (j,exitCarry R.reverse 0,q)=(1,0,9) :=
    of_decide_eq_true (List.all_eq_true.mp seven_head_state_certificate
      (j,exitCarry R.reverse 0,q) hstate)
  have hj1 : j=1 := congrArg (fun st : ScanState => st.1) hforced
  have hr0 : exitCarry R.reverse 0=0 :=
    congrArg (fun st : ScanState => st.2.1) hforced
  have hq9 : q=9 := congrArg (fun st : ScanState => st.2.2) hforced
  intro hzero
  rw [hF,hj1,hq9] at hzero
  exact padded_nine_reverse_seed_nonzero R seed hR hr0 hzero

theorem complete_phase38_eight_tail_nonzero
    (G F : List Nat) (hG : bounded G) (hlen : 7≤G.length)
    (hfull : paddedScan G 1 0 (7+exitCarry G.reverse 0) 8
      =[11,6,11,13,10,14,8]++F) :
    exitCarry F.reverse 1≠0 :=
  complete_phase38_eight_tail_seed_nonzero G F 1 hG hlen hfull

/-- The complete same phase38 word of the late-fourteen b8 branch. -/
theorem aligned_phase38_eight_high_tail
    (T F : List Nat)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hF : bounded F) (hlen : 7≤T.length)
    (hfull : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
      1 0 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
          =[11,6,11,13,10,14,8]++F) :
    exitCarry F.reverse 1=1 := by
  have hlenG : 7≤(N152CarrySeparation.NeutralRunInverse.aligned T 0 0).length := by
    simpa only [aligned_length] using hlen
  have hn := complete_phase38_eight_tail_nonzero
    (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) F hG hlenG hfull
  have hb : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  omega

/-- Both actual reverse inlets of the complete same F are forced high. -/
theorem aligned_phase38_eight_both_ports
    (T F : List Nat)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hF : bounded F) (hlen : 7≤T.length)
    (hfull : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 0)
      1 0 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
          =[11,6,11,13,10,14,8]++F) :
    exitCarry F.reverse 0=1 ∧ exitCarry F.reverse 1=1 := by
  have hlenG : 7≤(N152CarrySeparation.NeutralRunInverse.aligned T 0 0).length := by
    simpa only [aligned_length] using hlen
  have hn := complete_phase38_eight_tail_seed_nonzero
    (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) F 0 hG hlenG hfull
  have hb : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  exact ⟨by omega, aligned_phase38_eight_high_tail T F hG hF hlen hfull⟩

#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.complete_scan_states_cover
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.padded_nine_reverse_nonzero
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.complete_phase38_eight_tail_nonzero
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.aligned_phase38_eight_high_tail
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.padded_nine_reverse_seed_nonzero
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.complete_phase38_eight_tail_seed_nonzero
#print axioms UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail.aligned_phase38_eight_both_ports
end UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail
