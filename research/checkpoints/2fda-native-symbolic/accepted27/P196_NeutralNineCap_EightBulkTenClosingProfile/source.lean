import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! Necessary final-pair profiles for roots [13+e,10,1,4].
The same original positive 304*k return is retained throughout. -/
namespace NeutralNineCap.EightBulkTenClosingProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "tenProfileOddInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingThirdTen
    `NeutralNineCap.EightBulkClosingThirdTen.odd_ten_one_inverse))
macro "tenProfileTerminalTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPairArithmetic
    `NeutralNineCap.EightBulkClosingPairArithmetic.terminal_two_options))
macro "tenProfileClosingWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_closing_windows))
macro "tenProfileSuffixPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_suffix_pair))

/- The scalar deductions below are isolated from the complete window
context. The actual profile statement and both physical consumers stay
unchanged; no execution cause or performance outcome is inferred. -/
private theorem binary_sum_carry (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by
  omega

private theorem middle_six_profile (A m e : Nat)
    (hm : m≤1) (he : e≤1) (hAm : A+m<10)
    (hx : 13+e=(A+m)%10+(A+1)%10) : A=6 ∧ m=e := by
  by_cases h9 : A=9
  · have hm0 : m=0 := by omega
    simp only [h9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hA8 : A≤8 := by omega
    have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod,hmod1] at hx
    exact ⟨by omega,by omega⟩

private theorem zero_third_forces_ten (c d r : Nat)
    (hd : d≤18) (hr : r≤1)
    (hz : (d+r)%10+(c+(d+1)/10)%10=0)
    (ht : (d+r)/10+(d+1)%10=2) : d=10 := by
  rcases tenProfileTerminalTwo d r hd hr ht with h1|h10
  · have hlow : (d+r)%10=1+r := by
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  · exact h10

private theorem ten_plus_binary_mod (r : Nat) (hr : r≤1) :
    (10+r)%10=r := by
  omega

private theorem zero_middle_pair (c r : Nat) (hc : c≤18)
    (hz : r+(c+1)%10=0) : r=0 ∧ c=9 := by
  exact ⟨by omega,by omega⟩

private theorem nine_quotient_zero (q : Nat)
    (hq : (9+q)/10=0) : q=0 := by
  omega

private theorem middle_source_five (b p : Nat)
    (hq : (b+p)/10=0) (he : 9+(b+1)%10=15) : b=5 := by
  have hb9 : b≤9 := by omega
  by_cases h9 : b=9
  · simp only [h9,Nat.reduceAdd,Nat.reduceMod] at he <;> omega
  · have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega

private theorem five_plus_binary_mod (p : Nat) (hp : p≤1) :
    (5+p)%10=5+p := Nat.mod_eq_of_lt (by omega)

private theorem first_source_options (a l : Nat)
    (ha : a≤18) (hl : l≤1)
    (he : 5+(a+l)/10+a%10=6) : a=1 ∨ a=10 := by
  by_cases hlo : a≤8
  · have hd : (a+l)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at he
    exact Or.inl (by omega)
  · by_cases h9 : a=9
    · simp only [h9,Nat.reduceMod] at he
      omega
    · have hd : (a+l)/10=1 := by omega
      have hm : a%10=a-10 := by omega
      rw [hd,hm] at he
      exact Or.inr (by omega)

theorem closing_nonexceptional_profile
    (a b c d l A B C m e : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1) (hebit : e≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[13+e,10,1,4]) :
    (a=1 ∨ a=10) ∧ b=5 ∧ c=9 ∧ d=10 ∧
      A=6 ∧ B=15 ∧ C=0 ∧ m=e := by
  obtain ⟨hB15,hC0,hAm,hx⟩ :=
    tenProfileOddInverse A B C m (13+e) hA hB hC hm ho
  obtain ⟨hA6,hme⟩ := middle_six_profile A m e hm hebit hAm hx
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := binary_sum_carry a l ha hl
  have hq : q≤1 := binary_sum_carry b p hb hp
  have hr : r≤1 := binary_sum_carry c q hc hq
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,B,C,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hAe,hBe,hCe,hDe⟩ := he
  have hd10 : d=10 := zero_third_forces_ten c d r hd hr
    (by simpa only [hC0] using hCe) hDe
  have hlow : (d+r)%10=r := by
    simpa only [hd10] using ten_plus_binary_mod r hr
  have hhigh : (d+1)/10=1 := by
    simp only [hd10,Nat.reduceAdd,Nat.reduceDiv]
  have hcz : r+(c+1)%10=0 := by
    simpa only [hlow,hhigh,hC0] using hCe
  obtain ⟨hr0,hc9⟩ := zero_middle_pair c r hc hcz
  have hq0 : q=0 := by
    apply nine_quotient_zero q
    have hh : (c+q)/10=0 := hr0
    simpa only [hc9] using hh
  have hBe' : 9+(b+1)%10=15 := by
    simpa only [hc9,hq0,hhigh,hB15,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hBe
  have hb5 : b=5 := middle_source_five b p hq0 hBe'
  have hpm : (5+p)%10=5+p := five_plus_binary_mod p hp
  have hAe' : 5+p+a%10=6 := by
    simpa only [hb5,hc9,hhigh,hA6,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hAe
  have haopt : a=1 ∨ a=10 := first_source_options a l ha hl hAe'
  exact ⟨haopt,hb5,hc9,hd10,hA6,hB15,hC0,hme⟩

theorem returning_full_nonexceptional_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (e : Nat) (hebit : e≤1)
    (hroot : word 0++R 0=P0++[13+e,10,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,5,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[6,15,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry W 0=e := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    tenProfileSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9
      (13+e) 10 1 hlen he ho hroot
  have ha : a≤18 := hXb a (by change a∈X; rw [hX]; simp)
  have hb : b≤18 := hXb b (by change b∈X; rw [hX]; simp)
  have hc : c≤18 := hXb c (by change c∈X; rw [hX]; simp)
  have hd : d≤18 := hXb d (by change d∈X; rw [hX]; simp)
  have hA : A≤18 := hYb A (by change A∈Y; rw [hY]; simp)
  have hB : B≤18 := hYb B (by change B∈Y; rw [hY]; simp)
  have hC : C≤18 := hYb C (by change C∈Y; rw [hY]; simp)
  have hP : exitCarry P 1≤1 := exit_bound P 1 (by decide) (by
    intro z hz
    apply hXb z
    change z∈X
    rw [hX]
    exact List.mem_append_left _ hz)
  have hW : exitCarry W 0≤1 := exit_bound W 0 (by decide) (by
    intro z hz
    apply hYb z
    change z∈Y
    rw [hY]
    exact List.mem_append_left _ hz)
  obtain ⟨haopt,hb5,hc9,hd10,hA6,hB15,hC0,hWe⟩ :=
    closing_nonexceptional_profile a b c d (exitCarry P 1)
      A B C (exitCarry W 0) e ha hb hc hd hP hA hB hC hW hebit heT hoT
  refine ⟨P,W,a,?_,?_,haopt,hWe⟩
  · simpa only [hb5,hc9,hd10] using hX
  · simpa only [hA6,hB15,hC0] using hY

theorem returning_cap_nonexceptional_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (e : Nat) (hebit : e≤1)
    (hroot : R 0=P0++[13+e,10,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,5,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[6,15,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry W 0=e := by
  apply returning_full_nonexceptional_closing_profile k R hk h (word 0++P0) e hebit
  simp only [hroot,List.append_assoc]

#print axioms closing_nonexceptional_profile
#print axioms returning_full_nonexceptional_closing_profile
#print axioms returning_cap_nonexceptional_closing_profile
end NeutralNineCap.EightBulkTenClosingProfile
