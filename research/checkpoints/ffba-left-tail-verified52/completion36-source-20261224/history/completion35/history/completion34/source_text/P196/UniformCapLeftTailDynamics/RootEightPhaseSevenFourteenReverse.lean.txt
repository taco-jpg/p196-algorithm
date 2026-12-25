import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts
import P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix
import Init.Data.List.Zip

/-! The complete phase6 residual rejects the reverse-one fourteen tail.
The established shifted-zero carry theorem is reused on the reversed
whole residual. Its actual terminal4 remains present throughout. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixSevenComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenFourteenReverse

macro "ffba_fourteen_phase6_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront
    `UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons))

private theorem reverse_zip_add (L M : List Nat)
    (hlen : L.length=M.length) :
    (List.zipWith (·+·) L M).reverse=
      List.zipWith (·+·) L.reverse M.reverse := by
  induction L generalizing M with
  | nil =>
    have hM : M=[] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst M
    rfl
  | cons x L ih =>
    cases M with
    | nil => simp at hlen
    | cons y M =>
      have hlen' : L.length=M.length := Nat.succ.inj hlen
      have hrev : L.reverse.length=M.reverse.length := by
        simpa only [List.length_reverse] using hlen'
      have hzip := (List.zipWith_append (f := fun a b : Nat => a+b)
        (l₁' := [x]) (l₂' := [y]) hrev).symm
      simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,
        List.reverse_cons,ih M hlen'] using hzip

/-- This is the accepted shifted-zero theorem on the reversed complete
phase6 residual. The actual low terminal is2+exitCarry K0. -/
theorem phase6_nine_complete_reverse_zero
    (K : List Nat) (hK : bounded K) (hKr : exitCarry K.reverse 0=1)
    (hW : bounded (phase6Residual K 9)) :
    exitCarry (phase6Residual K 9).reverse 0=0 := by
  let p := 2+exitCarry K 0
  have hlen : (digits K 0++[p]).length=
      (0::(digits K.reverse 0).reverse).length := by
    simp [digits_length]
  have hrev := reverse_zip_add
    (digits K 0++[p]) (0::(digits K.reverse 0).reverse) hlen
  have hid : (phase6Residual K 9).reverse=
      ShiftedZeroPrefix.word K.reverse p := by
    have hraw : phase6Residual K 9=
        List.zipWith (·+·) (digits K 0++[p])
          (0::(digits K.reverse 0).reverse) := by
      simp only [phase6Residual,Nat.reduceDiv,hKr,Nat.reduceAdd,
        Nat.reduceMod,p]
    rw [hraw,hrev]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.reverse_reverse]
    simpa only [ShiftedZeroPrefix.word,List.reverse_reverse] using
      (List.zipWith_comm_of_comm Nat.add_comm
        (l := p::(digits K 0).reverse) (l' := digits K.reverse 0++[0]))
  have hKrev : bounded K.reverse := by
    intro x hx
    exact hK x (List.mem_reverse.mp hx)
  have hword : bounded (ShiftedZeroPrefix.word K.reverse p) := by
    intro x hx
    rw [←hid] at hx
    exact hW x (List.mem_reverse.mp hx)
  have hz := ShiftedZeroPrefix.source_one_target_zero K.reverse p hKrev hKr hword
  simpa only [←hid] using hz

/-- A complete phase6 residual with pad4 or13 and first output14 has
reverse outlet0 on the remaining physical tail. Terminal4 is retained. -/
theorem phase6_four_thirteen_fourteen_reverse_zero
    (G F : List Nat) (m : Nat) (hG : bounded G) (hF : bounded F)
    (hm : m=4 ∨ m=13)
    (hmap : phase6Residual G m=(14::F)++[4]) :
    exitCarry F.reverse 0=0 := by
  cases G with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    rcases hm with rfl|rfl <;>
      simp [phase6Residual,digits,exitCarry] at hh
  | cons n K =>
    have hn : n≤18 := hG n List.mem_cons_self
    have hK : bounded K := by
      intro x hx
      exact hG x (List.mem_cons_of_mem n hx)
    let c := exitCarry K.reverse 0
    have hc : c≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hq : (n+c)/10≤1 := by omega
    have hrev : exitCarry (n::K).reverse 0=(n+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hcell : (n+m/10)%10+(m+(n+c)/10)%10=14 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      simpa only [phase6Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,hrev] using hh
    rcases hm with rfl|rfl
    · have hpad : (4+(n+c)/10)%10=4+(n+c)/10 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hcell
      have hmod9 : n%10=9 := by
        have hmod := Nat.mod_lt n (by decide : 0<10)
        omega
      have hn9 : n=9 := by
        by_cases hnlt : n<10
        · simpa only [Nat.mod_eq_of_lt hnlt] using hmod9
        · have hmod : n%10=n-10 := by omega
          rw [hmod] at hmod9
          omega
      have hc1 : c=1 := by
        rw [hn9] at hcell
        simp only [Nat.reduceMod,Nat.reduceAdd] at hcell
        omega
      subst n
      have hKr : exitCarry K.reverse 0=1 := hc1
      have htail : phase6Residual K 9=F++[4] := by
        have he := congrArg List.tail hmap
        simpa only [ffba_fourteen_phase6_cons K 9 4 (by decide),
          List.cons_append,List.tail_cons] using he
      have hW : bounded (phase6Residual K 9) := by
        intro x hx
        rw [htail] at hx
        rcases List.mem_append.mp hx with hleft|hright
        · exact hF x hleft
        · have hx4 : x=4 := by simpa only [List.mem_singleton] using hright
          omega
      have hz := phase6_nine_complete_reverse_zero K hK hKr hW
      rw [htail,List.reverse_append,exit_append] at hz
      change exitCarry F.reverse 0=0 at hz
      exact hz
    · have hpad : (13+(n+c)/10)%10=3+(n+c)/10 := by omega
      simp only [Nat.reduceDiv,hpad] at hcell
      have hmod := Nat.mod_lt (n+1) (by decide : 0<10)
      omega

end PhaseSevenFourteenReverse

/-- The original phase6/7 complete producer supplies the same peeled
residual; no branch-specific carry is assumed to prove this zero outlet. -/
theorem returning_phase7_eleven_fourteen_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hs : (Q 7).tail.headD 0=11)
    (ht : (Q 7).tail.tail.headD 0=14) :
    exitCarry (Q 7).tail.tail.tail.reverse 0=0 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,ha,
      hmap6,hfull6,h6f,h6r,m,G,hG,hAword,hm,hpeel,hbound⟩ :=
    returning_phase7_complete_next_head_bound Q h 4 (by decide) (by decide) hs
  have hu : U.headD 0=11 := by
    simpa only [h7,List.tail_cons] using hs
  have hv : U.tail.headD 0=14 := by
    simpa only [h7,List.tail_cons] using ht
  cases U with
  | nil => simp at hu
  | cons u V =>
    have hu11 : u=11 := by simpa only [List.headD_cons] using hu
    subst u
    cases V with
    | nil => simp at hv
    | cons v F =>
      have hv14 : v=14 := by
        simpa only [List.tail_cons,List.headD_cons] using hv
      subst v
      have hF : bounded F := by
        intro x hx
        exact hU x (List.mem_cons_of_mem 11 (List.mem_cons_of_mem 14 hx))
      have hfull : phase6Residual G m=(14::F)++[4] := hpeel
      have hz := PhaseSevenFourteenReverse.phase6_four_thirteen_fourteen_reverse_zero
        G F m hG hF hm hfull
      simpa only [h7,List.tail_cons] using hz

/-- The B10 third14 row has the incompatible actual reverse outlet1.
The same original Q, phase10 source and complete B10 trace are retained. -/
theorem returning_phase10_two_seven_phase7_third_ne_fourteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    (Q 7).tail.tail.headD 0≠14 := by
  intro ht
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
      hs14,hthree⟩ :=
    returning_phase10_two_seven_phase7_three_fronts Q h R A T z hrow10 htrace
  have hs : s=14 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using ht
  have hFr : exitCarry F.reverse 0=1 := by
    simp only [PhaseSevenNextFronts.ThreeB10Fronts] at hthree
    omega
  have h11 : (Q 7).tail.headD 0=11 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hr11
  have hzero := returning_phase7_eleven_fourteen_reverse_zero Q h h11 ht
  have hzeroF : exitCarry F.reverse 0=0 := by
    simpa only [h7word,hUword,List.tail_cons] using hzero
  omega

#print axioms PhaseSevenFourteenReverse.phase6_nine_complete_reverse_zero
#print axioms PhaseSevenFourteenReverse.phase6_four_thirteen_fourteen_reverse_zero
#print axioms returning_phase7_eleven_fourteen_reverse_zero
#print axioms returning_phase10_two_seven_phase7_third_ne_fourteen
end UniformCapLeftTailDynamics
