import P196.UniformCapLeftTailDynamics.AlternativeClosingWitness
import P196.UniformCapLeftTailDynamics.Phase0ThirdTail

/-! Necessary compatibility of the actual uniform-six LEFT closing/opening
edges with root suffix[6,6,2] and variable next third coefficient q.
The preceding closing prefix P and root prefix T are distinct actual words;
their normalization exits are never replaced by independent free bits.
The complete middle cap, both physical guards, and the true227-to0 edge
remain in the premises. This relation is necessary, not sufficient.
The earlier q=6 files are unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase227_window_eq (S Z : List Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2) S Z) :
    window S 1 1 [1] [] [1] = [13]++Z := by
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTL : (tableFrame 75).targetLeft=[13] := rfl
  have hTR : (tableFrame 75).targetRight=[] := rfl
  simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,List.length_nil,
    List.replicate_succ,List.replicate_zero,ite_self,List.append_nil]
    using h.2.2.1

/-- The actual root triple[6,6,2] fixes the last two closing source cells
and the carry leaving its third cell. The earlier prefix is arbitrary. -/
theorem phase227_closing_last_two (P Z : List Nat) (w z x : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,z,x,10,10]) (Z++[6,6,2,2,2])) :
    z=12 ∧ x=12 ∧ (w+exitCarry P 1)/10=1 := by
  have hp : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hwB : w≤18 := h.1 w (by simp)
  have hzB : z≤18 := h.1 z (by simp)
  have hxB : x≤18 := h.1 x (by simp)
  let a := exitCarry P 1
  let b := (w+a)/10
  let c := (z+b)/10
  let e := (x+c)/10
  have ha : a≤1 := exit_bound P 1 (by decide) hp
  have hb : b≤1 := by dsimp [b]; omega
  have hc : c≤1 := by dsimp [c]; omega
  have he : e≤1 := by dsimp [e]; omega
  have hreset : (10+e)/10=1 := by omega
  have hlo : (digits (P++[w,z,x,10,10]) 1).reverse =
      1::((10+e)%10)::((x+c)%10)::((z+b)%10)::((w+a)%10)::
        (digits P 1).reverse := by
    rw [digits_append]
    change (digits P 1 ++ [(w+a)%10,(z+b)%10,(x+c)%10,
      (10+e)%10,(10+(10+e)/10)%10]).reverse = _
    rw [hreset]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_nil]
  have hhi : digits (P++[w,z,x,10,10]).reverse 1 =
      1::1::((x+1)%10)::((z+(x+1)/10)%10)::
        ((w+(z+(x+1)/10)/10)%10)::
        digits P.reverse ((w+(z+(x+1)/10)/10)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hwin := phase227_window_eq _ _ h
  have hh := congrArg (fun A : List Nat => A.reverse.take 5) hwin
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  have hlast : (10+e)%10+1=2 := hh.2.2.1
  have hxout : (x+c)%10+(x+1)%10=6 := hh.2.2.2.1
  have hzout : (z+b)%10+(z+(x+1)/10)%10=6 := hh.2.2.2.2.1
  have he1 : e=1 := by omega
  have hxc : x=12 ∧ c=1 :=
    nonnine_cell_unique x 12 1 c 1
      hxB (by decide) (by decide) hc (by decide)
      (by omega) (by omega) (by omega)
  have hhx : (x+1)/10=1 := by rw [hxc.1]
  rw [hhx] at hzout
  have hzb : z=12 ∧ b=1 :=
    nonnine_cell_unique z 12 1 b 1
      hzB (by decide) (by decide) hb (by decide)
      (by omega) (by omega) (by omega)
  exact ⟨hzb.1,hxc.1,hzb.2⟩

/-- Width three is already impossible on the closing edge, independently
of the next third coefficient. Its physical target head is13, whereas the
forced closing source tail makes the actual first output even. -/
theorem phase227_closing_width_three_rejected (w z x : Nat) :
    ¬ Accept (leftFrame (tableFrame 75) 1 1 2)
      [w,z,x,10,10] [6,6,2,2,2] := by
  intro h
  obtain ⟨hz,hx,_⟩ := phase227_closing_last_two [] [] w z x (by
    simpa only [List.nil_append] using h)
  subst z
  subst x
  have hwin := phase227_window_eq _ _ h
  have hh := congrArg (fun W : List Nat => W.headD 0) hwin
  change (w+1)%10+(w+1)%10=13 at hh
  omega

/-- The fourth root coefficient and both actual prefix exits belong to the
same accepted closing source. The affine identity retains the low carry. -/
theorem phase227_closing_fourth_value (P T : List Nat) (w v : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,12,12,10,10]) (T++[v,6,6,2,2,2])) :
    (w+exitCarry P 1)/10=1 ∧
    v=(w+exitCarry P 1)%10+(w+1)%10 ∧
    v+19=2*w+exitCarry P 1 ∧
    exitCarry P.reverse 1=0 := by
  have hc := (phase227_closing_last_two P (T++[v]) w 12 12 (by
    simpa only [List.append_assoc,List.singleton_append] using h)).2.2
  have hp : bounded P := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hw : w≤18 := h.1 w (by simp)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hw9 : 9≤w := by omega
  have hreset : (w+1)/10=1 := by omega
  have htail : digits [w,12,12,10,10] (exitCarry P 1) =
      [(w+exitCarry P 1)%10,3,3,1,1] := by
    simp only [digits,hc]
  have hlo : (digits (P++[w,12,12,10,10]) 1).reverse =
      1::1::3::3::((w+exitCarry P 1)%10)::(digits P 1).reverse := by
    rw [digits_append,htail]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_nil]
  have hhi : digits (P++[w,12,12,10,10]).reverse 1 =
      1::1::3::3::((w+1)%10)::digits P.reverse 1 := by
    rw [List.reverse_append,digits_append]
    change [1,1,3,3,(w+1)%10] ++ digits P.reverse ((w+1)/10) = _
    rw [hreset]
    rfl
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hwin := phase227_window_eq _ _ h
  have hh := congrArg (fun A : List Nat => A.reverse.take 6) hwin
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  have hv : v=(w+exitCarry P 1)%10+(w+1)%10 := hh.2.2.2.2.2.1.symm
  have hlinear : v+19=2*w+exitCarry P 1 := by omega
  have hrev : exitCarry (P++[w,12,12,10,10]).reverse 1 =
      exitCarry P.reverse 1 := by
    rw [List.reverse_append,exit_append]
    change exitCarry P.reverse ((w+1)/10)=exitCarry P.reverse 1
    rw [hreset]
  have hfalse : (tableFrame 75).prefix1=false := rfl
  have hg := h.2.1
  change (if exitCarry (P++[w,12,12,10,10]).reverse 1=0 then
    (tableFrame 75).prefix0 else (tableFrame 75).prefix1)=true at hg
  rw [hrev] at hg
  have hhigh : exitCarry P.reverse 1=0 := by
    by_cases hz : exitCarry P.reverse 1=0
    · exact hz
    · rw [if_neg hz,hfalse] at hg
      cases hg
  exact ⟨hc,hv,hlinear,hhigh⟩

/-- Reuse the exact third-target extraction with the actual root fourth
coefficient and actual earlier-prefix exit. No target-third value is fixed. -/
theorem phase0_third_value (T R : List Nat) (v q : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (T++[v,6,6,2,2,2]) (R++[q,12,8,4,4])) :
    q=6+(v+exitCarry T (tableFrame 0).lowIn)/10+v%10 ∧
    6≤q ∧ q≤16 := by
  have hf : Shape (tableFrame 0) := table_shape 0 (by decide)
  have hv : v≤18 := h.1 v (by simp)
  have ht : bounded T := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hb := exit_bound T (tableFrame 0).lowIn hf.lowIn ht
  have hr : ∀ a, a≤1 → (2+a)/10=0 := by
    intro a ha
    omega
  have hs := N76UniformLeftTemporal.accepted_left_third_tail
    (tableFrame 0) true false T R 2 0 2 v 6 6 2 q 12 8
    hf (by decide) hr (by decide)
    (by decide +kernel) (by decide +kernel) h
  change q=(6+(v+exitCarry T (tableFrame 0).lowIn)/10)%10+v%10 at hs
  have hk : (v+exitCarry T (tableFrame 0).lowIn)/10≤1 := by omega
  have hsmall : 6+(v+exitCarry T (tableFrame 0).lowIn)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at hs
  have hm : v%10<10 := Nat.mod_lt _ (by decide)
  exact ⟨hs,by omega,by omega⟩

/-- The six branch reuses the established physical fourth-zero endpoint;
the converse only specializes the new exact opening equation. -/
theorem phase0_third_six_iff (T R : List Nat) (v q : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (T++[v,6,6,2,2,2]) (R++[q,12,8,4,4])) :
    q=6 ↔ v=0 := by
  constructor
  · intro hq
    subst q
    exact phase0_fourth_zero T R v h
  · intro hv
    have hs := (phase0_third_value T R v q h).1
    have ht : bounded T := by
      intro y hy
      exact h.1 y (List.mem_append_left _ hy)
    have hb := exit_bound T (tableFrame 0).lowIn
      (table_shape 0 (by decide)).lowIn ht
    rw [hv] at hs
    omega

/-- A necessary relation with two actual prefixes. This definition
contains no existentially free carry or claim of physical sufficiency. -/
def ClosingOpeningNecessity (P T : List Nat) (w v q : Nat) : Prop :=
  w≤18 ∧ v≤18 ∧ exitCarry P 1≤1 ∧
  exitCarry T (tableFrame 0).lowIn≤1 ∧
  (w+exitCarry P 1)/10=1 ∧
  v=(w+exitCarry P 1)%10+(w+1)%10 ∧
  v+19=2*w+exitCarry P 1 ∧
  exitCarry P.reverse 1=0 ∧
  q=6+(v+exitCarry T (tableFrame 0).lowIn)/10+v%10 ∧
  6≤q ∧ q≤16 ∧ (q=6 ↔ v=0)

private theorem general_suffix_three_of_length (L : List Nat) (h : 3≤L.length) :
    ∃ P w z x, L=P++[w,z,x] := by
  have hr : 3≤L.reverse.length := by simpa only [List.length_reverse] using h
  cases he : L.reverse with
  | nil => simp [he] at hr
  | cons x xs =>
    cases xs with
    | nil => simp [he] at hr
    | cons z zs =>
      cases zs with
      | nil => simp [he] at hr
      | cons w ws =>
        refine ⟨ws.reverse,w,z,x,?_⟩
        have hh := congrArg List.reverse he
        simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
          List.singleton_append,List.cons_append,List.nil_append] using hh

/-- Two complete accepted steps supply the same root fourth coefficient,
actual closing and root prefixes, and their necessary compatibility.
The width-three case is rejected on the closing edge; no fourth-cell
width premise is added. Widths below three cannot contain the root suffix. -/
theorem closing_opening_compatibility (L P0 R : List Nat) (q : Nat)
    (h227 : leftCapStep 227 0 L (P0++[6,6,2]))
    (h0 : leftCapStep 0 0 (P0++[6,6,2]) (R++[q,12,8])) :
    ∃ P T w v, L=P++[w,12,12] ∧ P0=T++[v] ∧ P≠[] ∧
      ClosingOpeningNecessity P T w v q := by
  have hwidth := left_cap_step_width 227 0 L (P0++[6,6,2]) h227
  have hL : 3≤L.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hwidth
    omega
  obtain ⟨P,w,z,x,hsource⟩ := general_suffix_three_of_length L hL
  have h227A : Accept (leftFrame (tableFrame 75) 1 1 2)
      (L++[10,10]) (P0++[6,6,2,2,2]) := by
    change Accept (leftFrame (tableFrame 75) 1 1 2)
      (L++[10,10]) ((P0++[6,6,2])++[2,2]) at h227
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227
  have h0A : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P0++[6,6,2,2,2]) (R++[q,12,8,4,4]) := by
    change Accept (leftFrame (tableFrame 0) 0 2 4)
      ((P0++[6,6,2])++[2,2]) ((R++[q,12,8])++[4,4]) at h0
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have h227Tail : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,z,x,10,10]) (P0++[6,6,2,2,2]) := by
    rw [hsource] at h227A
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227A
  obtain ⟨hz,hx,_⟩ := phase227_closing_last_two P P0 w z x h227Tail
  subst z
  subst x
  have hPlen : P.length=P0.length := by
    rw [hsource] at hwidth
    simp only [List.length_append,List.length_cons,List.length_nil] at hwidth
    omega
  have hn : P0≠[] := by
    intro hnil
    have hPnil : P=[] := List.length_eq_zero_iff.mp (by
      simpa only [hnil,List.length_nil] using hPlen)
    have hh := h227Tail
    rw [hPnil,hnil] at hh
    simp only [List.nil_append] at hh
    exact phase227_closing_width_three_rejected w 12 12 hh
  have hPne : P≠[] := by
    intro hnil
    exact hn (List.length_eq_zero_iff.mp (by
      simpa only [hnil,List.length_nil] using hPlen.symm))
  let T := P0.dropLast
  let v := P0.getLastD 0
  have hconcat := List.dropLast_concat_getLast hn
  have hroot : P0=T++[v] := by
    simpa only [T,v,List.getLastD_eq_getLast?,List.getLast?_eq_getLast hn,
      Option.getD_some] using hconcat.symm
  have h227B : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,12,12,10,10]) (T++[v,6,6,2,2,2]) := by
    rw [hroot] at h227Tail
    simpa only [List.append_assoc,List.singleton_append] using h227Tail
  have h0B : Accept (leftFrame (tableFrame 0) 0 2 4)
      (T++[v,6,6,2,2,2]) (R++[q,12,8,4,4]) := by
    rw [hroot] at h0A
    simpa only [List.append_assoc,List.singleton_append] using h0A
  obtain ⟨hc,hvout,hlinear,hhigh⟩ := phase227_closing_fourth_value P T w v h227B
  obtain ⟨hq,hqlo,hqhi⟩ := phase0_third_value T R v q h0B
  have hq6 := phase0_third_six_iff T R v q h0B
  have hw : w≤18 := h227B.1 w (by simp)
  have hv : v≤18 := h0B.1 v (by simp)
  have hp : bounded P := by
    intro y hy
    exact h227B.1 y (List.mem_append_left _ hy)
  have ht : bounded T := by
    intro y hy
    exact h0B.1 y (List.mem_append_left _ hy)
  have ha := exit_bound P 1 (by decide) hp
  have hb := exit_bound T (tableFrame 0).lowIn
    (table_shape 0 (by decide)).lowIn ht
  refine ⟨P,T,w,v,hsource,hroot,hPne,?_⟩
  unfold ClosingOpeningNecessity
  exact ⟨hw,hv,ha,hb,hc,hvout,hlinear,hhigh,hq,hqlo,hqhi,hq6⟩

/-- The returning-cap wrapper retains the genuine closing edge and the
same independently indexed root/opening rows. No76-periodic cap is assumed. -/
theorem returning_left_closing_opening_compatibility
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 P1 : List Nat) (q : Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=P1++[q,12,8]) :
    ∃ P T w v, Q 227=P++[w,12,12] ∧ Q 0=T++[v,6,6,2] ∧ P≠[] ∧
      ClosingOpeningNecessity P T w v q := by
  have h227 := h 227 (by decide)
  have h0 := h 0 (by decide)
  change leftCapStep 227 0 (Q 227) (Q 0) at h227
  change leftCapStep 0 0 (Q 0) (Q 1) at h0
  rw [hs0] at h227
  rw [hs0,hs1] at h0
  obtain ⟨P,T,w,v,hsource,hroot,hP,hrel⟩ :=
    closing_opening_compatibility (Q 227) P0 P1 q h227 h0
  refine ⟨P,T,w,v,hsource,?_,hP,hrel⟩
  rw [hs0,hroot]
  simp only [List.append_assoc,List.singleton_append]

#print axioms phase227_closing_last_two
#print axioms phase227_closing_width_three_rejected
#print axioms phase227_closing_fourth_value
#print axioms phase0_third_value
#print axioms phase0_third_six_iff
#print axioms closing_opening_compatibility
#print axioms returning_left_closing_opening_compatibility
end UniformCapLeftTailDynamics

