import P196.Direct196Overflow.AZeroLowGThirdNine
import P196.Direct196Overflow.AZeroNineBalance

/-!
The R row is retained in the ThirdNine continuation. On the same
first column it forces Pinput3 and Rbalance2. On the same second
column the surviving P balance2 therefore correlates P.low0 with
Rbalance0, or P.low1 with Rbalance9. This is a necessary profile,
not an exclusion of the surviving branch.
-/
namespace Direct196Overflow.AZeroLowGThirdNineRoot
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

/-- The balance and low-carry choice belong to the same R/P tuple. -/
def RootCoupled (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (((s 1).low = 0 ∧
      (s 0).delay.toNat+(s 0).low = (s 0).high) ∨
   ((s 1).low = 1 ∧
      (s 0).delay.toNat+(s 0).low = 9+(s 0).high))

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem next_low_bounded (s t : State) (q : Nat)
    (ht : Transition s q t) (hl : s.low ≤ 1) : t.low ≤ 1 := by
  have hq := ht.1
  have he := next_low s t q ht
  omega

private theorem growing_balance
    (s t : State) (q B y : Nat)
    (ht : Transition s q t) (he : emit s q t.high = y)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hbalance : s.delay.toNat+s.low = B+s.high)
    (hBy : B ≤ y) (hyB : y ≤ B+9) :
    t.low = s.high ∧ t.delay.toNat+t.low+B = y+t.high := by
  have hem : (q+s.low)%10+s.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  obtain ⟨hlow,hnext⟩ := bounded_output_balance
    q t.high s.low s.high s.delay.toNat B y
    ht.1 ht.2.2.1 hl ht.2.2.2.1 hbalance hem hBy hyB
  have htl := next_low s t q ht
  have htd := next_delay s t q ht hg
  refine ⟨htl.trans hlow,?_⟩
  rw [htd,htl]
  exact hnext

private theorem balance_three_input (q b : Nat)
    (_hq : q ≤ 11) (_hb : b ≤ 1)
    (_he : (q+b)%10+q/10 = 3+b) : q = 3 := by
  have qsplit := Nat.mod_add_div q 10
  have sumsplit := Nat.mod_add_div (q+b) 10
  have quotient : q/10 = 0 ∨ q/10 = 1 := by omega
  rcases quotient with zero | one
  · omega
  · omega

private theorem balance_two_inputs (q b : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1)
    (_he : (q+b)%10+q/10 = 2+b) : q = 2 ∨ q = 11 := by
  have qsplit := Nat.mod_add_div q 10
  have qrem : q%10 < 10 := Nat.mod_lt q (by decide : 0 < 10)
  have sumsplit := Nat.mod_add_div (q+b) 10
  have quotient : q/10 = 0 ∨ q/10 = 1 := by omega
  rcases quotient with zero | one
  · apply Or.inl
    omega
  · apply Or.inr
    omega

private theorem first_root_correlation
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : ThirdPorts s) (hf : FirstNinePorts t) :
    (t 1).low = 0 ∧ (t 0).overflow = 1 ∧
      (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = 2+(t 0).high := by
  rcases hp with ⟨hrhi,_hphi,_hHhi,hr,hp,_hrest⟩
  rcases hf with ⟨_hfhi,_hflo,_hfH,_hfg,hfb,_hfrest⟩
  have hR := ht 0 (by decide)
  have hP := ht 1 (by decide)
  have hRout : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hr.1,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hrem := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  have hrd := hr.2.2.2
  have hinput : a 1 ≤ 11 := by omega
  have hpl := next_low (s 1) (t 1) (a 1) hP
  have hpd := next_delay (s 1) (t 1) (a 1) hP hp.1
  have hpscalar : (a 1+(t 1).high)%10+a 1/10 = 3+(t 1).high := by
    simpa only [hpd,hpl,hp.2.1,Nat.add_zero] using hfb
  have hap : a 1 = 3 :=
    balance_three_input (a 1) (t 1).high hinput hP.2.2.1 hpscalar
  have hpl0 : (t 1).low = 0 := by
    simpa only [hp.2.1,hap,Nat.reduceAdd,Nat.reduceDiv] using hpl
  have hrl : (s 0).low ≤ 1 := by
    have hrzero := hr.2.1
    omega
  have hrb : (s 0).delay.toNat+(s 0).low = 1+(s 0).high := by
    simpa only [hr.2.1,Nat.add_zero] using hr.2.2.2
  have hre : emit (s 0) (a 0) (t 0).high = 3 :=
    (he 0 (by decide)).trans hap
  obtain ⟨hnextlow,hnextbalance⟩ :=
    growing_balance (s 0) (t 0) (a 0) 1 3 hR hre hr.1 hrl hrb
      (by decide) (by decide)
  exact ⟨hpl0,(next_overflow (s 0) (t 0) (a 0) hR).trans hr.1,
    by omega,hR.2.2.1,by omega⟩

private theorem second_root_correlation
    (s t : Nat → State) (a : Nat → Nat)
    (hR : Transition (s 0) (a 0) (t 0))
    (hP : Transition (s 1) (a 1) (t 1))
    (he : emit (s 0) (a 0) (t 0).high = a 1)
    (hrg : (s 0).overflow = 1) (hrl : (s 0).low ≤ 1)
    (hrb : (s 0).delay.toNat+(s 0).low = 2+(s 0).high)
    (hpg : (s 1).overflow = 1) (hpl0 : (s 1).low = 0)
    (hpb : (t 1).delay.toNat+(t 1).low = 2+(t 1).high) :
    RootCoupled t := by
  have hpl := next_low (s 1) (t 1) (a 1) hP
  have hpd := next_delay (s 1) (t 1) (a 1) hP hpg
  have hscalar : (a 1+(t 1).high)%10+a 1/10 = 2+(t 1).high := by
    simpa only [hpd,hpl,hpl0,Nat.add_zero] using hpb
  have hcases := balance_two_inputs (a 1) (t 1).high hP.1 hP.2.2.1 hscalar
  refine ⟨(next_overflow (s 0) (t 0) (a 0) hR).trans hrg,
    next_low_bounded (s 0) (t 0) (a 0) hR hrl,hR.2.2.1,?_⟩
  rcases hcases with ha2 | ha11
  · have hout : emit (s 0) (a 0) (t 0).high = 2 := he.trans ha2
    obtain ⟨_hnextlow,hnextbalance⟩ :=
      growing_balance (s 0) (t 0) (a 0) 2 2 hR hout hrg hrl hrb
        (by decide) (by decide)
    have htP : (t 1).low = 0 := by
      simpa only [hpl0,ha2,Nat.reduceAdd,Nat.reduceDiv] using hpl
    exact Or.inl ⟨htP,by omega⟩
  · have hout : emit (s 0) (a 0) (t 0).high = 11 := he.trans ha11
    obtain ⟨_hnextlow,hnextbalance⟩ :=
      growing_balance (s 0) (t 0) (a 0) 2 11 hR hout hrg hrl hrb
        (by decide) (by decide)
    have htP : (t 1).low = 1 := by
      simpa only [hpl0,ha11,Nat.reduceAdd,Nat.reduceDiv] using hpl
    exact Or.inr ⟨htP,by omega⟩

/-- Every transition, including the incoming R row, remains on the
same three-column strip. The nontrapped branch keeps the correlated
Rbalance0/P.low0 or Rbalance9/P.low1 alternatives. -/
theorem third_ports_low_H_nine_root_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : ThirdPorts (s 0)) (hH : (s 0 6).high = 0)
    (hG : a 0 7 = 9)
    (hbinary : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11) :
    HighTrapped (s 2 6) (s 2 7) ∨
      (NineSurvivor (s 2) ∧ RootCoupled (s 2)) := by
  have first := third_ports_low_H_nine_first_ports (s 0) (s 1) (a 0)
    (fun r _hrlo hr => ht 0 (by decide) r hr)
    (fun r _hrlo hr => he 0 (by decide) r hr)
    hp hH hG (hbinary 0 (by decide))
  have hroot := first_root_correlation (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hp first
  have old := third_ports_low_H_nine_successor_cases s a
    (fun c hc r _hrlo hr => ht c hc r hr)
    (fun c hc r _hrlo hr => he c hc r hr)
    hp hH hG hbinary
  rcases old with htrap | hsurvive
  · exact Or.inl htrap
  · refine Or.inr ⟨hsurvive,?_⟩
    rcases hroot with ⟨hpl0,hrg,hrl,_hrh,hrb⟩
    rcases first with ⟨_hfi,_hfl,_hfH,hpg,_hfb,_hfrest⟩
    rcases hsurvive with ⟨_hsi,_hsl,_hsH,_hsg,hpb,_hsrest⟩
    exact second_root_correlation (s 1) (s 2) (a 1)
      (ht 1 (by decide) 0 (by decide))
      (ht 1 (by decide) 1 (by decide))
      (he 1 (by decide) 0 (by decide))
      hrg hrl hrb hpg hpl0 hpb

#print axioms third_ports_low_H_nine_root_cases
end Direct196Overflow.AZeroLowGThirdNineRoot
