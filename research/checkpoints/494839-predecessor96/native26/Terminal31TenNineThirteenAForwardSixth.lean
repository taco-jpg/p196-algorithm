import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal31TenNineThirteenAEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlier

/-!
Three necessary forward sixth histories for original A.
Actual26 fifth3/12 excludes the apparent actual27 sixth0 branch.
The source26 sixth9/carry1 crossing remains when fifth26 is12.
Original physical tails rule out width6; width>=7 is a conclusion.
Source only; native compilation and canonical replay pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenAForwardSixth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem repair_index (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤31) :
    b+s<239 ∧ b+s<240 ∧ (b+s)%80≠45 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem repair_length_six (Q : List Nat) (width : Nat)
    (hlen : Q.length=width) (hw6 : 6≤width) : 6≤Q.length := by
  simpa only [hlen] using hw6

private theorem repair_width_six (width : Nat)
    (hw6 : 6≤width) (hnot : ¬7≤width) : width=6 := by
  omega

private theorem repair_tail27_false (z t : Nat)
    (hz : z=3 ∨ z=5 ∨ z=7)
    (ht : t=10 ∨ t=4 ∨ t=16) (he : z=t) : False := by
  omega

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

private theorem getD_from_take_five (Q P : List Nat)
    (h : Q.take 5=P) (j : Nat) (hj : j<5) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase26_A_low_carry (z u v : Nat)
    (hz : z=1 ∨ z=10) (hu : u=3 ∨ u=12) (hv : v=3 ∨ v=12) :
    (v+(u+z/10)/10)/10=v/10 := by
  rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl <;> decide +kernel

private theorem phase28_A_sixth_inverse (z c F : Nat)
    (hz : z≤18) (hc : c≤1) (hF : F=4 ∨ F=9)
    (he : (z+1)%10+(12+(z+c)/10)%10=F) :
    (z=1 ∧ F=4) ∨ (z=6 ∧ F=9) ∨
    (z=10 ∧ F=4) ∨ (z=15 ∧ F=9) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hF with four | nine <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase27_A_sixth_inverse (w d z F : Nat)
    (hw : w≤18) (hd : d≤1) (hz : (w+d)/10=0)
    (he : w%10+(w+d)%10=z)
    (hp : (z=1 ∧ F=4) ∨ (z=6 ∧ F=9) ∨
      (z=10 ∧ F=4) ∨ (z=15 ∧ F=9)) :
    (w=0 ∧ d=1 ∧ z=1 ∧ F=4) ∨
    (w=3 ∧ d=0 ∧ z=6 ∧ F=9) ∨
    (w=5 ∧ d=0 ∧ z=10 ∧ F=4) ∨
    (w=7 ∧ d=1 ∧ z=15 ∧ F=9) := by
  have total : w+d<10 := by omega
  have small : w<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
  rcases hp with first | second | third | fourth <;> omega

private theorem phase26_A_forward_sixth (v r c w d z e F : Nat)
    (hv : v=3 ∨ v=12) (hr : r≤18) (hc : c≤1)
    (hw : w≤18) (hd : d≤1) (hz : z≤18) (he : e≤1)
    (hF : F=4 ∨ F=9) (hzero : (w+d)/10=0)
    (e26 : (r+v/10)%10+(v+(r+c)/10)%10=w)
    (e27 : w%10+(w+d)%10=z)
    (e28 : (z+1)%10+(12+(z+e)/10)%10=F) :
    (((r=0 ∨ (v=12 ∧ r=9 ∧ c=1)) ∧
       w=3 ∧ d=0 ∧ z=6 ∧ F=9) ∨
     ((r=2 ∨ r=11) ∧ w=5 ∧ d=0 ∧ z=10 ∧ F=4) ∨
     ((r=4 ∨ r=13) ∧ w=7 ∧ d=1 ∧ z=15 ∧ F=9)) := by
  have zp := phase28_A_sixth_inverse z e F hz he hF e28
  have wp := phase27_A_sixth_inverse w d z F hw hd hzero e27 zp
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hv with rfl | rfl <;>
    rcases wp with first | second | third | fourth <;>
    rcases bits with bit | bit <;> simp [bit] at e26 <;> omega

private theorem caps_A_forward_core
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (Z U V : Nat) (hZ : Z=1 ∨ Z=10)
    (hU : U=3 ∨ U=12) (hV : V=3 ∨ V=12)
    (h26 : (rows.getD (b+26) []).take 5=[17,5,Z,U,V]) :
    7≤width ∧
    (((((rows.getD (b+26) []).getD 5 0=0) ∨
        (V=12 ∧ (rows.getD (b+26) []).getD 5 0=9 ∧
          highCarry (b+26) (rows.getD (b+26) []) 6=1)) ∧
       (rows.getD (b+27) []).getD 5 0=3 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
       (rows.getD (b+28) []).getD 5 0=6 ∧
       (rows.getD (b+29) []).getD 4 0=9) ∨
     (((rows.getD (b+26) []).getD 5 0=2 ∨
         (rows.getD (b+26) []).getD 5 0=11) ∧
       (rows.getD (b+27) []).getD 5 0=5 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
       (rows.getD (b+28) []).getD 5 0=10 ∧
       (rows.getD (b+29) []).getD 4 0=4) ∨
     (((rows.getD (b+26) []).getD 5 0=4 ∨
         (rows.getD (b+26) []).getD 5 0=13) ∧
       (rows.getD (b+27) []).getD 5 0=7 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=1 ∧
       (rows.getD (b+28) []).getD 5 0=15 ∧
       (rows.getD (b+29) []).getD 4 0=9)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change (Q 26).take 5=[17,5,Z,U,V] at h26
  have early := Terminal31TenNineThirteenEarlyFifthHistory.caps_phase31_ten_nine_thirteen_early_fifth_history
    width rows hc b hb h31
  have paired : (Q 28).take 5=[9,7,13,8,12] ∧ c 27 5=0 := by
    rcases early with first | second | third
    · exact ⟨first.1,first.2.2.2.2⟩
    · have bad : [14,13,6,8,11]=[14,13,6,4,6] :=
        second.2.2.1.symm.trans h27
      simp at bad
    · have bad : [14,13,6,8,16]=[14,13,6,4,6] :=
        third.2.2.1.symm.trans h27
      simp at bad
  have earlier := Terminal31TenNineThirteenEarlier.caps_phase31_ten_nine_thirteen_earlier_history
    width rows hc b hb h31
  have fifth29 : a 29 4=4 ∨ a 29 4=9 := by
    rcases earlier.2.2.1 with low | high
    · exact Or.inl (getD_from_take_five _ _ low 4 (by decide))
    · exact Or.inr (getD_from_take_five _ _ high 4 (by decide))
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤29) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (repair_index b s hb (Nat.le_trans hs (by decide))).2.1).source_length
  have p26six : (Q 26).take 6=[17,5,Z,U,V,a 26 5] := by
    rw [take_succ_getD (Q 26) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 26) width (hlen 26 (by decide)) hw6)),h26] <;> rfl
  have p27six : (Q 27).take 6=[14,13,6,4,6,a 27 5] := by
    rw [take_succ_getD (Q 27) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 27) width (hlen 27 (by decide)) hw6)),h27] <;> rfl
  have p28six : (Q 28).take 6=[9,7,13,8,12,a 28 5] := by
    rw [take_succ_getD (Q 28) 5
      (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 28) width (hlen 28 (by decide)) hw6)),paired.1] <;> rfl
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 6 (by decide) hw6
  change partialEdgeB 26 ((Q 26).take 6) ((Q 27).take 6) (c 26 6)=true at e26
  rw [p26six,p27six] at e26
  have g26 := partial_bounds _ _ _ _ e26
  have o26 := stationary_output 26 _ _ _ (by decide) e26
  have last26 := congrArg (fun P : List Nat => P.getD 5 0) o26
  change (a 26 5+(V+(U+Z/10)/10)/10)%10+
    (V+(a 26 5+c 26 6)/10)%10=a 27 5 at last26
  rw [phase26_A_low_carry Z U V hZ hU hV] at last26
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 6 (by decide) hw6
  change partialEdgeB 27 ((Q 27).take 6) ((Q 28).take 6) (c 27 6)=true at e27
  rw [p27six,p28six] at e27
  have g27 := partial_bounds _ _ _ _ e27
  have o27 := stationary_output 27 _ _ _ (by decide) e27
  have last27 := congrArg (fun P : List Nat => P.getD 5 0) o27
  change (a 27 5)%10+(a 27 5+c 27 6)%10=a 28 5 at last27
  have step275 := high_carry_step (b+27) (Q 27) 5
    (Nat.lt_of_lt_of_le (by decide)
      (repair_length_six (Q 27) width (hlen 27 (by decide)) hw6))
  change c 27 5=(a 27 5+c 27 6)/10 at step275
  have zero27 : (a 27 5+c 27 6)/10=0 := step275.symm.trans paired.2
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 6 (by decide) hw6
  change partialEdgeB 28 ((Q 28).take 6) ((Q 29).take 5) (c 28 6)=true at e28
  rw [p28six] at e28
  have g28 := partial_bounds _ _ _ _ e28
  have o28 := moving_output 28 _ _ _ (by decide) e28
  have last28 := congrArg (fun P : List Nat => P.getD 4 0) o28
  change (a 28 5+1)%10+(12+(a 28 5+c 28 6)/10)%10=
    ((Q 29).take 5).getD 4 0 at last28
  have equation28 : (a 28 5+1)%10+(12+(a 28 5+c 28 6)/10)%10=a 29 4 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 4<5)] using last28
  have alternatives := phase26_A_forward_sixth
    V (a 26 5) (c 26 6) (a 27 5) (c 27 6) (a 28 5) (c 28 6) (a 29 4)
    hV (g26.1 _ (by simp)) g26.2
    (g27.1 _ (by simp)) g27.2 (g28.1 _ (by simp)) g28.2
    fifth29 zero27 last26 last27 equation28
  have domain27 : a 27 5=3 ∨ a 27 5=5 ∨ a 27 5=7 := by
    rcases alternatives with first | second | third
    · exact Or.inl first.2.1
    · exact Or.inr (Or.inl second.2.1)
    · exact Or.inr (Or.inr third.2.1)
  have width7 : 7≤width := by
    by_cases enough : 7≤width
    · exact enough
    · have wsix : width=6 := repair_width_six width hw6 enough
      have tail := caps_scalar_tail width rows hc (b+27)
        (repair_index b 27 hb (by decide)).2.1
      change tailDigit width (Q 27)=scalar (b+27) at tail
      rw [wsix] at tail
      change a 27 5=scalar (b+27) at tail
      have values : scalar (b+27)=10 ∨ scalar (b+27)=4 ∨ scalar (b+27)=16 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      exact False.elim
        (repair_tail27_false (a 27 5) (scalar (b+27)) domain27 values tail)
  exact ⟨width7,alternatives⟩

/-- Original A has three paired forward sixth histories and width at least7.
The source26 sixth9/carry1 crossing is retained with actual26 fifth12. -/
theorem caps_phase31_ten_nine_thirteen_A_forward_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6]) :
    7≤width ∧
    (((((rows.getD (b+26) []).getD 5 0=0) ∨
        ((rows.getD (b+26) []).getD 4 0=12 ∧ (rows.getD (b+26) []).getD 5 0=9 ∧
          highCarry (b+26) (rows.getD (b+26) []) 6=1)) ∧
       (rows.getD (b+27) []).getD 5 0=3 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
       (rows.getD (b+28) []).getD 5 0=6 ∧
       (rows.getD (b+29) []).getD 4 0=9) ∨
     (((rows.getD (b+26) []).getD 5 0=2 ∨
         (rows.getD (b+26) []).getD 5 0=11) ∧
       (rows.getD (b+27) []).getD 5 0=5 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
       (rows.getD (b+28) []).getD 5 0=10 ∧
       (rows.getD (b+29) []).getD 4 0=4) ∨
     (((rows.getD (b+26) []).getD 5 0=4 ∨
         (rows.getD (b+26) []).getD 5 0=13) ∧
       (rows.getD (b+27) []).getD 5 0=7 ∧
       highCarry (b+27) (rows.getD (b+27) []) 6=1 ∧
       (rows.getD (b+28) []).getD 5 0=15 ∧
       (rows.getD (b+29) []).getD 4 0=9)) := by
  have history := Terminal31TenNineThirteenAEarlier.caps_phase31_ten_nine_thirteen_A_earlier_five
    width rows hc b hb h31 h27
  have p26choices :
      (rows.getD (b+26) []).take 5=[17,5,1,3,3] ∨
      (rows.getD (b+26) []).take 5=[17,5,1,3,12] ∨
      (rows.getD (b+26) []).take 5=[17,5,1,12,3] ∨
      (rows.getD (b+26) []).take 5=[17,5,10,3,12] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at history
    rcases history with first | second | third | fourth
    · exact Or.inl (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
        R.2.2.2.2.1) first)
    · exact Or.inr (Or.inl (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
        R.2.2.2.2.1) second))
    · exact Or.inr (Or.inr (Or.inl (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
        R.2.2.2.2.1) third)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (fun R : List Nat × Nat × Nat × Nat × List Nat × Nat × Nat =>
        R.2.2.2.2.1) fourth)))
  rcases p26choices with first | second | third | fourth
  · have fifth : (rows.getD (b+26) []).getD 4 0=3 :=
      getD_from_take_five _ _ first 4 (by decide)
    simpa only [fifth] using caps_A_forward_core width rows hc b hb h31 h27
      1 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) first
  · have fifth : (rows.getD (b+26) []).getD 4 0=12 :=
      getD_from_take_five _ _ second 4 (by decide)
    simpa only [fifth] using caps_A_forward_core width rows hc b hb h31 h27
      1 3 12 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) second
  · have fifth : (rows.getD (b+26) []).getD 4 0=3 :=
      getD_from_take_five _ _ third 4 (by decide)
    simpa only [fifth] using caps_A_forward_core width rows hc b hb h31 h27
      1 12 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) third
  · have fifth : (rows.getD (b+26) []).getD 4 0=12 :=
      getD_from_take_five _ _ fourth 4 (by decide)
    simpa only [fifth] using caps_A_forward_core width rows hc b hb h31 h27
      10 3 12 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) fourth

#print axioms caps_phase31_ten_nine_thirteen_A_forward_sixth
end W20ScalarT240.Terminal31TenNineThirteenAForwardSixth
