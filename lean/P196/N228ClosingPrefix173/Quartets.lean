import P196.N228ClosingPrefix173.Core
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228ClosingPrefix173
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000

private def sourceThird (i : Fin 2) : Nat := if i.val=0 then 4 else 13

private theorem next_bounds_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ k : Fin 2,
      let c := sourceThird i
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+k.val)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+k.val)/10)%10
      (u=10 → 5≤v) ∧ (u=12 → 7≤v) ∧ (u=13 → 8≤v) ∧ (u=14 → v≤9) := by
  decide +kernel

private theorem last_two_formula (a b c d e k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(d+(e+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The actual shared phase74 word gives four coupled fourth/fifth bounds.
The suffix carry belongs to the same fifth source coefficient in both outputs. -/
theorem phase74_prefix6811_next_bounds (P T : List Nat) (u v : Nat)
    (h : Accept closingEven P (6::8::11::u::v::T)) :
    (u=10 → 5≤v) ∧ (u=12 → 7≤v) ∧ (u=13 → 8≤v) ∧ (u=14 → v≤9) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P (u::v::T) h
  cases A with
  | nil =>
    have hlen := accepted_length closingEven [a,b,c] (6::8::11::u::v::T) (by decide) h
    simp at hlen
  | cons d D =>
    cases D with
    | nil =>
      have hlen := accepted_length closingEven [a,b,c,d] (6::8::11::u::v::T) (by decide) h
      simp at hlen
    | cons e E =>
      have ha : a≤18 := h.1 a (by simp)
      have hb : b≤18 := h.1 b (by simp)
      have hd : d≤18 := h.1 d (by simp)
      have he : e≤18 := h.1 e (by simp)
      have hk : exitCarry E.reverse 1≤1 := exit_bound _ 1 (by decide)
        (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
      have hab : (b+a/10)/10≤1 := by omega
      have hlow : (c+(b+a/10)/10)/10=c/10 := by
        rcases hc with hc|hc <;> omega
      have hp := take_window_prefix closingEven [a,b,c,d,e] E
      have hw := h.2.2.1
      change frameWindow closingEven ([a,b,c,d,e]++E) =
        []++(6::8::11::u::v::T)++[2] at hw
      rw [hw] at hp
      have hp' : prefixFrame closingEven [a,b,c,d,e] (exitCarry E.reverse 1) =
          [6,8,11,u,v] := by simpa [closingEven] using hp.symm
      have hf := last_two_formula a b c d e (exitCarry E.reverse 1)
      rw [hp',hlow] at hf
      change [u,v] =
        [(d+c/10)%10+(c+(d+(e+exitCarry E.reverse 1)/10)/10)%10,
         (e+(d+c/10)/10)%10+(d+(e+exitCarry E.reverse 1)/10)%10] at hf
      simp only [List.cons.injEq] at hf
      rw [hf.1,hf.2.1]
      rcases hc with rfl|rfl
      · exact next_bounds_checked ⟨0,by decide⟩ ⟨d,by omega⟩
          ⟨e,by omega⟩ ⟨exitCarry E.reverse 1,by omega⟩
      · exact next_bounds_checked ⟨1,by decide⟩ ⟨d,by omega⟩
          ⟨e,by omega⟩ ⟨exitCarry E.reverse 1,by omega⟩

private theorem third_ports_checked :
    ∀ d : Fin 15, ∀ h : Fin 2, (d.val+h.val)/10=1 →
      let z := (d.val+1)%10+(d.val+h.val)%10
      (z=1 → d.val=10 ∧ h.val=0) ∧
      (z=5 → d.val=12 ∧ h.val=0) ∧
      (z=7 → d.val=13 ∧ h.val=0) ∧
      (z=10 → d.val=14 ∧ h.val=1) := by
  decide +kernel

private theorem fourth_ports_checked :
    ∀ e : Fin 19, ∀ h : Fin 2,
      let w := (e.val+1)%10+(e.val+h.val)%10
      ((e.val+h.val)/10=0 → 5≤e.val → w=9 ∨ 11≤w) ∧
      ((e.val+h.val)/10=0 → 7≤e.val →
        w=9 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18) ∧
      ((e.val+h.val)/10=0 → 8≤e.val → w=9 ∨ w=17 ∨ w=18) ∧
      ((e.val+h.val)/10=1 → e.val≤9 → w=0) := by
  decide +kernel

/-- Five physical target cells keep the fourth output away from the border.
Every suffix carry is from the same shared source word. -/
theorem literal_closing_prefix173_quartets (P Z T : List Nat) (z w x : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::z::w::x::T)) :
    (z=1 → w=9 ∨ 11≤w) ∧
    (z=5 → w=9 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18) ∧
    (z=7 → w=9 ∨ w=17 ∨ w=18) ∧ (z=10 → w=0) := by
  obtain ⟨A,rfl,b,g,hwindow⟩ := phase75_exact_cut Z (17::3::z::w::x::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at hwindow
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun y hy => b y (by simp [hy])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at hwindow
    simp only [List.cons_append,List.cons.injEq] at hwindow
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 3::z::w::x::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hwindow.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun y hy => bA y (by simp [hy])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=11 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      have wT : z::w::x::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp [exitCarry] at hgC
      | cons d D =>
        have bd : d≤14 := phase74_prefix6811_fourth_bound P D d h74
        have bD : bounded D := fun y hy => bC y (by simp [hy])
        have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
        rw [aligned_cons] at wT
        simp only [List.cons_append,List.cons.injEq] at wT
        have hports := third_ports_checked ⟨d,by omega⟩
          ⟨exitCarry D.reverse 0,by omega⟩ hgC
        dsimp only at hports
        simp only [←wT.1] at hports
        have wD : w::x::T=NeutralRunInverse.aligned D ((d+1)/10) 0++
            [4+exitCarry D ((d+1)/10)] := by
          simpa only [exitCarry] using wT.2
        cases D with
        | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
        | cons e E =>
          have be : e≤18 := bD e (by simp)
          have bE : bounded E := fun y hy => bD y (by simp [hy])
          have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
          have hbounds := phase74_prefix6811_next_bounds P E d e h74
          simp only [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hports
          rw [aligned_cons] at wD
          simp only [List.cons_append,List.cons.injEq] at wD
          have hw := wD.1
          refine ⟨?_,?_,?_,?_⟩
          · intro hz
            obtain ⟨hd,hcarry⟩ := hports.1 hz
            subst d
            simp only [Nat.reduceAdd,Nat.reduceDiv] at hw
            rw [hw]
            exact (fourth_ports_checked ⟨e,by omega⟩
              ⟨exitCarry E.reverse 0,by omega⟩).1 hcarry (hbounds.1 rfl)
          · intro hz
            obtain ⟨hd,hcarry⟩ := hports.2.1 hz
            subst d
            simp only [Nat.reduceAdd,Nat.reduceDiv] at hw
            rw [hw]
            exact (fourth_ports_checked ⟨e,by omega⟩
              ⟨exitCarry E.reverse 0,by omega⟩).2.1 hcarry (hbounds.2.1 rfl)
          · intro hz
            obtain ⟨hd,hcarry⟩ := hports.2.2.1 hz
            subst d
            simp only [Nat.reduceAdd,Nat.reduceDiv] at hw
            rw [hw]
            exact (fourth_ports_checked ⟨e,by omega⟩
              ⟨exitCarry E.reverse 0,by omega⟩).2.2.1 hcarry (hbounds.2.2.1 rfl)
          · intro hz
            obtain ⟨hd,hcarry⟩ := hports.2.2.2 hz
            subst d
            simp only [Nat.reduceAdd,Nat.reduceDiv] at hw
            rw [hw]
            exact (fourth_ports_checked ⟨e,by omega⟩
              ⟨exitCarry E.reverse 0,by omega⟩).2.2.2 hcarry (hbounds.2.2.2 rfl)

/-- Each independently indexed root keeps its actual incoming closing edges.
The width premise supplies the necessary fifth physical target cell. -/
theorem first228_prefix173_quartets_width_five (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z w : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,z,w]++T)
    (hwidth : 5≤(Q (76*k.val)).length) :
    (z=1 → w=9 ∨ 11≤w) ∧
    (z=5 → w=9 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18) ∧
    (z=7 → w=9 ∨ w=17 ∨ w=18) ∧ (z=10 → w=0) := by
  cases T with
  | nil => simp [hroot] at hwidth
  | cons x X =>
    have hl := (literal_first228_iff_original Q).mpr h
    let s : Nat := (76*k.val+226)%228
    have hs : s<228 := Nat.mod_lt _ (by decide)
    have hs1 : s+1<228 := by dsimp [s]; omega
    have hm : s%76=74 := by dsimp [s]; omega
    have hm1 : (s+1)%76=75 := by dsimp [s]; omega
    have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
    have he0 := hl s hs
    have he1 := hl (s+1) hs1
    have h74 : Accept closingEven (Q s) (Q (s+1)) := by
      simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
    have h75 : Accept closingOdd (Q (s+1)) (17::3::z::w::x::X) := by
      have ha : s+1+1=s+2 := by omega
      simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
    exact literal_closing_prefix173_quartets (Q s) (Q (s+1)) X z w x h74 h75

/-- The four-cell odd edge really places five at the border. The displayed
even candidate fails its physical right border, so this is not a two-edge
chain and gives no original228 witness. -/
theorem width_four_odd_boundary_control :
    Accept closingOdd [6,8,11,12] [17,3,5,5] ∧
    ¬ Accept closingEven [1,7,4,17] [6,8,11,12] := by
  constructor
  · apply (accept75 _ _).mpr
    simp [bounded,exitCarry,window,digits]
  · intro h
    have hw := h.2.2.1
    simp [frameWindow,closingEven,exitCarry,window,digits] at hw

#print axioms phase74_prefix6811_next_bounds
#print axioms literal_closing_prefix173_quartets
#print axioms first228_prefix173_quartets_width_five
#print axioms width_four_odd_boundary_control
end N228ClosingPrefix173
