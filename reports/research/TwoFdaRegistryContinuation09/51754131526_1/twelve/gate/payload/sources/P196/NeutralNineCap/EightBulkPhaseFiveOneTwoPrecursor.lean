import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhaseFiveOneTwo
import P196.NeutralNineCap.EightBulkTenPhaseTwo
import P196.NeutralNineCap.EightBulkClosingPair

/-! The accepted phase5 OneTwo continuation requires an actual predecessor
12 or16. Its actual phase4 even window supplies a predecessor at most10.
The phase4 terminal10 case is retained alongside terminal1.
Every prefix and its carry come from the same supplied rows. -/
namespace NeutralNineCap.EightBulkPhaseFiveOneTwoPrecursor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "oneTwoPrecursorFourSuffix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.four_suffix))
macro "oneTwoPrecursorFourSuffixEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.four_suffix_eq))
macro "oneTwoPrecursorWindowFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.window4))

private theorem even_four_formula (v a b c l : Nat) :
    evenTail [v,a,b,c] l 0 4=
      [(a+(v+l)/10)%10+(v+(a+(b+c/10)/10)/10)%10,
       (b+(a+(v+l)/10)/10)%10+(a+(b+c/10)/10)%10,
       (c+(b+(a+(v+l)/10)/10)/10)%10+(b+c/10)%10,
       4+(c+(b+(a+(v+l)/10)/10)/10)/10+c%10] := by
  simp [evenTail,digits,exitCarry]

private theorem last_options (c q : Nat) (hc : c≤18) (hq : q≤1)
    (he : 4+(c+q)/10+c%10=5) : c=1 ∨ c=10 := by
  by_cases hlo : c<10
  · have hm : c%10=c := Nat.mod_eq_of_lt hlo
    have hdiv : (c+q)/10≤1 := by omega
    have hc1 : c≤1 := by omega
    have hz : (c+q)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hm : c%10=c-10 := by omega
    have hdiv : (c+q)/10=1 := by omega
    exact Or.inr (by omega)

private theorem second_options (b p c : Nat)
    (hb : b≤18) (hp : p≤1) (hc : c=1 ∨ c=10)
    (he : (c+(b+p)/10)%10+(b+c/10)%10=2) : b=1 ∨ b=10 := by
  have hcarry : (b+p)/10≤1 := by omega
  rcases hc with rfl|rfl
  · have hm : (1+(b+p)/10)%10=1+(b+p)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [hm,Nat.reduceDiv,Nat.add_zero] at he
    by_cases hsmall : b<10
    · have hr : b%10=b := Nat.mod_eq_of_lt hsmall
      have hb1 : b≤1 := by omega
      have hd : (b+p)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hd : (b+p)/10=1 := by omega
      have hr : b%10=b-10 := by omega
      exact Or.inr (by omega)
  · have hm : (10+(b+p)/10)%10=(b+p)/10 := by omega
    simp only [hm,Nat.reduceDiv] at he
    by_cases hsmall : b≤8
    · have hd : (b+p)/10=0 := Nat.div_eq_of_lt (by omega)
      have hr : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · by_cases h9 : b=9
      · have hr : (b+1)%10=0 := by omega
        omega
      · have hd : (b+p)/10=1 := by omega
        have hr : (b+1)%10=b-9 := by omega
        exact Or.inr (by omega)

private theorem third_one (a q : Nat) (ha : a≤18) (hq : q≤1)
    (he : (1+(a+q)/10)%10+a%10=1) : a=0 := by
  have hcarry : (a+q)/10≤1 := by omega
  have hm : (1+(a+q)/10)%10=1+(a+q)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  by_cases hsmall : a<10
  · have hr : a%10=a := Nat.mod_eq_of_lt hsmall
    omega
  · have hd : (a+q)/10=1 := by omega
    omega

private theorem third_ten (a q : Nat) (ha : a≤18) (hq : q≤1)
    (he : (10+(a+q)/10)%10+(a+1)%10=1) :
    a=0 ∨ (a=9 ∧ q=1) := by
  have hcarry : (a+q)/10≤1 := by omega
  have hm : (10+(a+q)/10)%10=(a+q)/10 := by omega
  rw [hm] at he
  by_cases hsmall : a≤8
  · have hd : (a+q)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · by_cases h9 : a=9
    · have hr : (a+1)%10=0 := by omega
      exact Or.inr ⟨h9,by omega⟩
    · have hd : (a+q)/10=1 := by omega
      have hr : (a+1)%10=a-9 := by omega
      omega

private theorem third_options (a q b c : Nat)
    (ha : a≤18) (hq : q≤1)
    (hb : b=1 ∨ b=10) (hc : c=1 ∨ c=10)
    (he : (b+(a+q)/10)%10+(a+(b+c/10)/10)%10=1) :
    a=0 ∨ (a=9 ∧ q=1 ∧ b=10) := by
  rcases hb with rfl|rfl
  · have hr : (1+c/10)/10=0 := by
      rcases hc with rfl|rfl <;> decide
    have hh : (1+(a+q)/10)%10+a%10=1 := by
      simpa only [hr,Nat.add_zero] using he
    exact Or.inl (third_one a q ha hq hh)
  · have hr : (10+c/10)/10=1 := by
      rcases hc with rfl|rfl <;> decide
    have hh : (10+(a+q)/10)%10+(a+1)%10=1 := by
      simpa only [hr] using he
    rcases third_ten a q ha hq hh with h0|⟨h9,hq1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h9,hq1,rfl⟩

private theorem zero_reverse (b c : Nat)
    (hb : b=1 ∨ b=10) (hc : c=1 ∨ c=10) :
    ((b+c/10)/10)/10=0 := by
  rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide

private theorem nine_reverse (c : Nat) (hc : c=1 ∨ c=10) :
    (9+(10+c/10)/10)/10=1 := by
  rcases hc with rfl|rfl <;> decide

private theorem binary_carry (v l : Nat) (hv : v≤18) (hl : l≤1) :
    (v+l)/10≤1 := by omega

private theorem carry_digit_bound (v q D : Nat) (hq : q≤1)
    (hD : D=q+v%10) : D≤10 := by
  have hm : v%10≤9 := by omega
  omega

private theorem even_predecessor_bound (v a b c l D : Nat)
    (hv : v≤18) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hl : l≤1)
    (hraw : evenTail [v,a,b,c] l 0 4=[D,1,2,5]) : D≤10 := by
  let q := (v+l)/10
  have hq : q≤1 := binary_carry v l hv hl
  let p := (a+q)/10
  have hp : p≤1 := binary_carry a q ha hq
  let t := (b+p)/10
  have ht : t≤1 := binary_carry b p hb hp
  rw [even_four_formula] at hraw
  obtain ⟨hD,hrest⟩ := List.cons.inj hraw
  obtain ⟨hE,hrest⟩ := List.cons.inj hrest
  obtain ⟨hF,hrest⟩ := List.cons.inj hrest
  obtain ⟨hG,_⟩ := List.cons.inj hrest
  have hcopts : c=1 ∨ c=10 := last_options c t hc ht hG
  have hbopts : b=1 ∨ b=10 := second_options b p c hb hp hcopts hF
  have haopts : a=0 ∨ (a=9 ∧ q=1 ∧ b=10) :=
    third_options a q b c ha hq hbopts hcopts hE
  have hD' : D=(a+q)%10+(v+(a+(b+c/10)/10)/10)%10 := hD.symm
  rcases haopts with ha0|⟨ha9,hq1,hb10⟩
  · have hr := zero_reverse b c hbopts hcopts
    have hm : q%10=q := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq (by decide))
    have hd0 : D=q+v%10 := by
      simpa only [ha0,Nat.zero_add,hr,Nat.add_zero,hm] using hD'
    exact carry_digit_bound v q D hq hd0
  · have hr := nine_reverse c hcopts
    have hd9 : D=(v+1)%10 := by
      simpa only [ha9,hq1,hb10,hr,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hD'
    rw [hd9]
    exact Nat.le_of_lt (Nat.mod_lt _ (by decide))

/-- An actual phase5 [1,2] row with prefix exit1 is incompatible with
its own phase4 source and the eight accepted continuation edges.
The complete retained collar supplies the four source coefficients. -/
theorem phase5_one_two_impossible
    (r : Nat) (R : Nat → List Nat) (Q5 : List Nat)
    (hsource : wordAt r 5++R 5=Q5++[1,2])
    (hcarry : exitCarry Q5 (lowInAt r 5)=1)
    (hsteps : ∀ t, 4≤t → t≤12 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  obtain ⟨S5,d,_S6,_u,_S7,_S8,_S9,_S10,hknown,hopt,_rest⟩ :=
    EightBulkPhaseFiveOneTwo.phase5_one_two_corridor r
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      Q5 hsource hcarry
      (hsteps 5 (by decide) (by decide))
      (hsteps 6 (by decide) (by decide))
      (hsteps 7 (by decide) (by decide))
      (hsteps 8 (by decide) (by decide))
      (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
  have e4 := hsteps 4 (by decide) (by decide)
  have hlen : 4≤(wordAt r 4++R 4).length := by
    simp only [List.length_append,EightBulkWidth.wordAt_length]
    omega
  obtain ⟨P,v,a,b,c,h4⟩ := oneTwoPrecursorFourSuffix (wordAt r 4++R 4) hlen
  have hv : v≤18 := e4.1 v (by rw [h4]; simp)
  have ha : a≤18 := e4.1 a (by rw [h4]; simp)
  have hb : b≤18 := e4.1 b (by rw [h4]; simp)
  have hc : c≤18 := e4.1 c (by rw [h4]; simp)
  let l := exitCarry P (lowInAt r 4)
  have hl : l≤1 := exit_bound P (lowInAt r 4) (lowInAt_le r 4) (by
    intro z hz
    apply e4.1 z
    rw [h4]
    exact List.mem_append_left _ hz)
  obtain ⟨W,hw4⟩ := even_window_split P [a,b,c] v
    (lowInAt r 4) 0 4 (highAAt r 4)
  have hh := hw4.symm.trans (by
    simpa only [h4] using oneTwoPrecursorWindowFour r _ _ e4)
  change W++evenTail [v,a,b,c] l 0 4=(wordAt r 5++R 5)++[5] at hh
  let D := (a+(v+l)/10)%10+(v+(a+(b+c/10)/10)/10)%10
  let E := (b+(a+(v+l)/10)/10)%10+(a+(b+c/10)/10)%10
  let F := (c+(b+(a+(v+l)/10)/10)/10)%10+(b+c/10)%10
  let G := 4+(c+(b+(a+(v+l)/10)/10)/10)/10+c%10
  have hform : evenTail [v,a,b,c] l 0 4=[D,E,F,G] :=
    even_four_formula v a b c l
  have htail : [D,E,F,G]=[d,1,2,5] := by
    apply oneTwoPrecursorFourSuffixEq W S5 D E F G d 1 2 5
    simpa only [hform,hknown,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hraw : evenTail [v,a,b,c] l 0 4=[d,1,2,5] := hform.trans htail
  have hbound := even_predecessor_bound v a b c l d hv ha hb hc hl hraw
  rcases hopt with h12|h16
  · have hh : (12:Nat)≤10 := by simpa only [h12.1] using hbound
    exact (by decide : ¬(12:Nat)≤10) hh
  · have hh : (16:Nat)≤10 := by simpa only [h16.1] using hbound
    exact (by decide : ¬(16:Nat)≤10) hh

#print axioms phase5_one_two_impossible
end NeutralNineCap.EightBulkPhaseFiveOneTwoPrecursor
