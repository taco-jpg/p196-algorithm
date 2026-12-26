import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Pins

/-! The finite one-tail relation is a necessary condition for actual returned
left caps. Every existential carry is supplied by the actual prefix; the
shifted stationary digit is supplied by the actual high normalization or,
at width one, by the selected physical pad. -/
namespace UniformCapLeftTailDomains
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- `H` records a shifted high window; `m` records a target-left crop. -/
def Step (H m : Bool) (u x y : Nat) : Prop :=
  ∃ a : Fin 2,
    let c := u/10
    let d := (u+c)%10
    let e := (x+a.val)/10
    if H then
      if m then y=(u+e)%10+(x+c)%10
      else (u+e)%10+(x+c)%10=2*d ∧
        ∃ q : Fin 10, y=(x+a.val)%10+q.val
    else
      if m then y=(u+e)%10+d
      else e=c ∧ y=(x+a.val)%10+(x+c)%10

def phaseStep (r t x y : Nat) : Prop :=
  Step (decide ((tableFrame (t%76)).highLeft0.length=1))
       (decide ((tableFrame (t%76)).targetLeft.length=1))
       (uniformValue t r) x y

private theorem split_last (Q : List Nat) (h : Q ≠ []) :
    Q=Q.dropLast++[Q.getLastD 0] := by
  have he := List.dropLast_concat_getLast h
  simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast h,
    Option.getD_some] using he.symm

/-- The state bound comes from the original acceptance predicate. -/
theorem returning_left_last_bound (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228) :
    (Q t).getLastD 0 ≤ 18 := by
  have he := h t ht
  simp only [leftCapStep,Nat.mod_eq_of_lt ht] at he
  have hs := split_last (Q t) (returning_left_ne_nil r Q h t ht)
  have hm : (Q t).getLastD 0 ∈ (Q t).dropLast++[(Q t).getLastD 0] := by simp
  rw [← hs] at hm
  exact he.1 _ (List.mem_append_left _ hm)

/-- This checks the physical pad in both actual selector branches. -/
private theorem table_pad_bounds : ∀ i : Fin 76,
    (∀ p∈(tableFrame i.val).highLeft0,p≤9) ∧
    (∀ p∈(tableFrame i.val).highLeft1,p≤9) := by
  decide +kernel

private theorem shifted_collar_of_residue (u x a : Nat)
    (hu : N76UniformCapGluing.LeftTail.Six u) (hx : x≤18) (ha : a≤1)
    (hr : x%9=u%9) :
    (u+(x+a)/10)%10+(x+u/10)%10=2*((u+u/10)%10) := by
  have checked : ∀ u : Fin 19, ∀ x : Fin 19, ∀ a : Fin 2,
      N76UniformCapGluing.LeftTail.Six u.val → x.val%9=u.val%9 →
      (u.val+(x.val+a.val)/10)%10+(x.val+u.val/10)%10=
        2*((u.val+u.val/10)%10) := by
    unfold N76UniformCapGluing.LeftTail.Six
    decide +kernel
  have hub : u<19 := by
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact checked ⟨u,hub⟩ ⟨x,by omega⟩ ⟨a,by omega⟩ hu hr

/-- Each edge of an actual 228-row returned cap satisfies the finite
one-tail relation, including the wrap from row 227 to row zero. -/
theorem returning_left_phase_step (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228) :
    phaseStep r t ((Q t).getLastD 0)
      ((Q ((t+1)%228)).getLastD 0) := by
  let s := (t+1)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  let F := tableFrame (t%76)
  let f := leftFrame F (uniformCarry t r) (uniformDigit t r) (uniformValue (t+1) r)
  let P := (Q t).dropLast
  let Z := (Q s).dropLast
  let x := (Q t).getLastD 0
  let y := (Q s).getLastD 0
  have hP : Q t=P++[x] := split_last _ (returning_left_ne_nil r Q h t ht)
  have hZ : Q s=Z++[y] := split_last _ (returning_left_ne_nil r Q h s hs)
  have hf : Shape F := table_shape _ (Nat.mod_lt _ (by decide))
  have hl : f.lowIn≤1 := hf.lowIn
  have hc : uniformCarry t r≤1 := by
    rw [uniform_carry,value_eq]
    have hb := six_bound r t
    omega
  have hr : ∀ b, b≤1 → (uniformValue t r+b)/10=uniformCarry t r := by
    intro b hb
    simpa only [value_eq,carry_eq] using six_reset r t b hb
  have hd : (uniformValue t r+uniformCarry t r)%10=uniformDigit t r := by
    rw [uniform_carry,uniform_digit]
  have hb := h t ht
  simp only [leftCapStep,Nat.mod_eq_of_lt ht] at hb
  have he : Accept f (P++[x,uniformValue t r,uniformValue t r])
      (Z++[y,uniformDigit t r+uniformDigit t r,
        uniformDigit t r+uniformDigit t r]) := by
    rw [hP,hZ] at hb
    simpa only [f,F,List.append_assoc,List.singleton_append,uniform_next] using hb
  have he' : Accept f (P++[x,uniformValue t r,uniformValue t r])
      (Q s++List.replicate 2 (2*((uniformValue t r+uniformValue t r/10)%10))) := by
    rw [hZ]
    simpa only [uniform_digit,Nat.two_mul,List.replicate_succ,List.replicate_zero,
      List.append_assoc,List.singleton_append] using he
  have hx : x≤18 := he.1 x (by simp)
  have hp : ∀ z∈P,z≤18 := by
    intro z hz
    exact he.1 z (List.mem_append_left _ hz)
  let a := exitCarry P f.lowIn
  have ha : a≤1 := exit_bound P f.lowIn hl hp
  obtain ⟨hp0,hp1⟩ := table_pad_bounds ⟨t%76,Nat.mod_lt _ (by decide)⟩
  change Step (decide (F.highLeft0.length=1))
    (decide (F.targetLeft.length=1)) (uniformValue t r) x y
  unfold Step
  refine ⟨⟨a,by omega⟩,?_⟩
  dsimp only
  by_cases hH : F.highLeft0.length=1
  · have hH1 : F.highLeft1.length=1 := hf.highLeft.trans hH
    have hR : F.highRight0.length=0 := by have hh := hf.highSum; omega
    have fR0 : f.highRight0=[] := by simp only [f,leftFrame,hR,List.replicate_zero]
    have fR1 : f.highRight1=[] := by simp only [f,leftFrame,hR,List.replicate_zero]
    by_cases hM : F.targetLeft.length=1
    · have hTR : F.targetRight.length=0 := by have hh := hf.targetSum; omega
      have heq := shifted_moving_accept_tail f P Z (uniformValue t r) x
        (uniformCarry t r) (uniformDigit t r) y hl hc hr hd rfl rfl rfl
        hH hH1 fR0 fR1 hM
        (by simp only [f,leftFrame,hTR,List.replicate_zero]) he
      simpa [hH,hM,uniform_carry,uniform_digit,a] using heq
    · have hTL : F.targetLeft=[] := List.length_eq_zero_iff.mp (by
        have hh := hf.targetSum
        omega)
      have hTR : F.targetRight.length=1 := by
        have hh := hf.targetSum
        simp only [hTL,List.length_nil,Nat.zero_add] at hh
        exact hh
      have hmod := N76UniformCapGluing.LeftTail.shifted_accept_tail f P (Q s)
        (uniformValue t r) x (uniform_six t r) hl (uniform_carry t r)
        (by simp only [f,leftFrame,uniform_digit])
        (by simp only [f,leftFrame,uniform_digit]) hH hH1 fR0 fR1 hTL
        (by simp only [f,leftFrame,hTR,uniform_next,uniform_digit,Nat.two_mul,
          List.replicate_succ,List.replicate_zero]) he'
      have hcollar := shifted_collar_of_residue (uniformValue t r) x a
        (uniform_six t r) hx ha hmod.1
      obtain ⟨q,hq,heq⟩ := shifted_stationary_accept_tail_bounded f P Z
        (uniformValue t r) x (uniformCarry t r) (uniformDigit t r) y
        hl hc hr hd rfl rfl rfl hH hH1 hp0 hp1 fR0 fR1 hTL
        (by simp only [f,leftFrame,hTR,uniform_next,List.replicate_succ,
          List.replicate_zero]) he
      have hq' : ∃ q : Fin 10, y=(x+a)%10+q.val :=
        ⟨⟨q,by omega⟩,heq⟩
      simpa [hH,hM] using And.intro hcollar hq'
  · have hH0 : F.highLeft0=[] := List.length_eq_zero_iff.mp (by
      have hh := hf.highSum
      omega)
    have hH1 : F.highLeft1=[] := List.length_eq_zero_iff.mp (by
      have hh := hf.highLeft
      simpa only [hH0,List.length_nil] using hh)
    have hR : F.highRight0.length=1 := by
      have hh := hf.highSum
      simpa only [hH0,List.length_nil,Nat.zero_add] using hh
    have fR0 : f.highRight0=[uniformDigit t r] := by
      simp only [f,leftFrame,hR,List.replicate_succ,List.replicate_zero]
    have fR1 : f.highRight1=[uniformDigit t r] := by
      simp only [f,leftFrame,hR,List.replicate_succ,List.replicate_zero]
    by_cases hM : F.targetLeft.length=1
    · have hTR : F.targetRight.length=0 := by have hh := hf.targetSum; omega
      have heq := unshifted_moving_accept_tail f P Z (uniformValue t r) x
        (uniformCarry t r) (uniformDigit t r) y hl hc hr hd rfl rfl rfl
        hH0 hH1 fR0 fR1 hM
        (by simp only [f,leftFrame,hTR,List.replicate_zero]) he
      simpa [hH,hM,uniform_carry,uniform_digit,a] using heq
    · have hTL : F.targetLeft=[] := List.length_eq_zero_iff.mp (by
        have hh := hf.targetSum
        omega)
      have hTR : F.targetRight.length=1 := by
        have hh := hf.targetSum
        simpa only [hTL,List.length_nil,Nat.zero_add] using hh
      have hcarry := N76UniformCapGluing.LeftTail.unshifted_accept_tail f P (Q s)
        (uniformValue t r) x (uniform_six t r) hl (uniform_carry t r)
        (by simp only [f,leftFrame,uniform_digit])
        (by simp only [f,leftFrame,uniform_digit]) hH0 hH1
        (by simpa only [uniform_digit] using fR0)
        (by simpa only [uniform_digit] using fR1) hTL
        (by simp only [f,leftFrame,hTR,uniform_next,uniform_digit,Nat.two_mul,
          List.replicate_succ,List.replicate_zero]) he'
      have heq := unshifted_stationary_accept_tail f P Z (uniformValue t r) x
        (uniformCarry t r) (uniformDigit t r) y hl hc hr hd rfl rfl rfl
        hH0 hH1 fR0 fR1 hTL
        (by simp only [f,leftFrame,hTR,uniform_next,List.replicate_succ,
          List.replicate_zero]) he
      simpa [hH,hM,uniform_carry,uniform_digit,a] using And.intro hcarry heq

#print axioms returning_left_last_bound
#print axioms returning_left_phase_step
end UniformCapLeftTailDomains
