import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A complete shifted word beginning 4,4,4,2,6,9,8 has next coefficient
between four and fifteen for a binary low terminal pad, and at least four
for an arbitrary low terminal pad, when its incoming forward carry is zero, incoming reversed
carry is one, initial high digit is two, and its actual reversed exit is zero.
The proof carries a symbolic balance through the seven literal output cells.
Every reversed carry belongs to the same remaining source word.
The final remaining source may be empty; its low terminal pad is retained.
No fixed width, physical orbit, finite search, or new graph is assumed.
-/
namespace N76RightTailPrefix4442698
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem carry_balance
    (x l k b base delta : Nat)
    (xb : x≤18) (lb : l≤1) (kb : k≤1) (db : delta≤9)
    (balance : b+l=base+(x+k)/10)
    (output : (x+l)%10+b=base+delta) :
    (x+k)%10+(x+l)/10=delta+k := by
  have lowBound : (x+l)/10≤1 := by omega
  have highBound : (x+k)/10≤1 := by omega
  have lowCases : (x+l)/10=0 ∨ (x+l)/10=1 := by omega
  have highCases : (x+k)/10=0 ∨ (x+k)/10=1 := by omega
  have lowRemainder : (x+l)%10<10 := Nat.mod_lt _ (by decide)
  have highRemainder : (x+k)%10<10 := Nat.mod_lt _ (by decide)
  have lowDivision := Nat.mod_add_div (x+l) 10
  have highDivision := Nat.mod_add_div (x+k) 10
  rcases lowCases with low | low <;> rcases highCases with high | high
  all_goals
    simp only [low,high,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
      at balance output lowDivision highDivision ⊢
    omega

private theorem peel_balanced_prefix
    (A Rest : List Nat) (l L b base delta : Nat)
    (boundA : ∀ x∈A,x≤18) (lb : l≤1) (db : delta≤9)
    (state : b+l=base+exitCarry A.reverse 1)
    (nonemptyRest : Rest≠[])
    (whole : window A l 1 [L] [b] []=(base+delta)::Rest) :
    ∃ x S l' b',
      A=x::S ∧ l'=(x+l)/10 ∧
      b'=(x+exitCarry S.reverse 1)%10 ∧
      (∀ y∈S,y≤18) ∧ l'≤1 ∧
      b'+l'=delta+exitCarry S.reverse 1 ∧
      window S l' 1 [L] [b'] []=Rest := by
  cases A with
  | nil =>
    change [L+b]=(base+delta)::Rest at whole
    have tail : []=Rest := (List.cons.inj whole).2
    exact False.elim (nonemptyRest tail.symm)
  | cons x S =>
    have xb : x≤18 := boundA x (by simp)
    have boundS : ∀ y∈S,y≤18 := by
      intro y hy
      exact boundA y (by simp only [List.mem_cons]; exact Or.inr hy)
    have kb : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide) (by simpa using boundS)
    have reverse :
        exitCarry (x::S).reverse 1=(x+exitCarry S.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    rw [reverse] at state
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at whole
    have parts :
        (x+l)%10+b=base+delta ∧
        window S ((x+l)/10) 1 [L]
          [(x+exitCarry S.reverse 1)%10] []=Rest := List.cons.inj whole
    have next :
        (x+exitCarry S.reverse 1)%10+(x+l)/10=
          delta+exitCarry S.reverse 1 :=
      carry_balance x l (exitCarry S.reverse 1) b base delta
        xb lb kb db state parts.1
    exact ⟨x,S,(x+l)/10,(x+exitCarry S.reverse 1)%10,
      rfl,rfl,rfl,boundS,by omega,next,parts.2⟩

private theorem window_head_lower
    (A T : List Nat) (l L b d : Nat)
    (whole : window A l 1 [L] [b] []=d::T) :
    b≤d := by
  cases A with
  | nil =>
    change [L+b]=d::T at whole
    have first : L+b=d := (List.cons.inj whole).1
    omega
  | cons x S =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at whole
    have first : (x+l)%10+b=d := (List.cons.inj whole).1
    omega

private theorem window_head_upper
    (A T : List Nat) (l L b d : Nat)
    (Lbound : L≤1) (bbound : b≤6)
    (whole : window A l 1 [L] [b] []=d::T) :
    d≤15 := by
  cases A with
  | nil =>
    change [L+b]=d::T at whole
    have first : L+b=d := (List.cons.inj whole).1
    omega
  | cons x S =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at whole
    have first : (x+l)%10+b=d := (List.cons.inj whole).1
    have digitBound : (x+l)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem shifted_prefix_state
    (A T : List Nat) (L d : Nat)
    (boundA : ∀ x∈A,x≤18)
    (reverseZero : exitCarry A.reverse 1=0)
    (whole : window A 0 1 [L] [2] []=[4,4,4,2,6,9,8,d]++T) :
    ∃ S l b,(∀ x∈S,x≤18) ∧ l≤1 ∧
      b+l=5+exitCarry S.reverse 1 ∧
      window S l 1 [L] [b] []=d::T := by
  have state0 : 2+0=2+exitCarry A.reverse 1 := by rw [reverseZero]
  obtain ⟨x1,A1,l1,b1,eq1,low1,high1,bound1,lb1,state1,word1⟩ :=
    peel_balanced_prefix A ([4,4,2,6,9,8,d]++T) 0 L 2 2 2
      boundA (by decide) (by decide) state0 (by simp) (by simpa using whole)
  obtain ⟨x2,A2,l2,b2,eq2,low2,high2,bound2,lb2,state2,word2⟩ :=
    peel_balanced_prefix A1 ([4,2,6,9,8,d]++T) l1 L b1 2 2
      bound1 lb1 (by decide) state1 (by simp) (by simpa using word1)
  obtain ⟨x3,A3,l3,b3,eq3,low3,high3,bound3,lb3,state3,word3⟩ :=
    peel_balanced_prefix A2 ([2,6,9,8,d]++T) l2 L b2 2 2
      bound2 lb2 (by decide) state2 (by simp) (by simpa using word2)
  obtain ⟨x4,A4,l4,b4,eq4,low4,high4,bound4,lb4,state4,word4⟩ :=
    peel_balanced_prefix A3 ([6,9,8,d]++T) l3 L b3 2 0
      bound3 lb3 (by decide) state3 (by simp) (by simpa using word3)
  obtain ⟨x5,A5,l5,b5,eq5,low5,high5,bound5,lb5,state5,word5⟩ :=
    peel_balanced_prefix A4 ([9,8,d]++T) l4 L b4 0 6
      bound4 lb4 (by decide) state4 (by simp) (by simpa using word4)
  obtain ⟨x6,A6,l6,b6,eq6,low6,high6,bound6,lb6,state6,word6⟩ :=
    peel_balanced_prefix A5 ([8,d]++T) l5 L b5 6 3
      bound5 lb5 (by decide) state5 (by simp) (by simpa using word5)
  obtain ⟨x7,A7,l7,b7,eq7,low7,high7,bound7,lb7,state7,word7⟩ :=
    peel_balanced_prefix A6 ([d]++T) l6 L b6 3 5
      bound6 lb6 (by decide) state6 (by simp) (by simpa using word6)
  exact ⟨A7,l7,b7,bound7,lb7,state7,by simpa using word7⟩

/-- The lower bound allows an arbitrary low terminal pad L. -/
theorem shifted_prefix4442698_next_lower
    (A T : List Nat) (L d : Nat)
    (boundA : ∀ x∈A,x≤18)
    (reverseZero : exitCarry A.reverse 1=0)
    (whole : window A 0 1 [L] [2] []=[4,4,4,2,6,9,8,d]++T) :
    4≤d := by
  obtain ⟨S,l,b,boundS,lb,state,word⟩ :=
    shifted_prefix_state A T L d boundA reverseZero whole
  have lower : b≤d := window_head_lower S T l L b d word
  omega

/-- A binary low terminal pad also supplies the upper bound.
Both bounds use the same complete seven-cell prefix witness. -/
theorem shifted_prefix4442698_next_bounds
    (A T : List Nat) (L d : Nat)
    (boundA : ∀ x∈A,x≤18)
    (reverseZero : exitCarry A.reverse 1=0)
    (Lbound : L≤1)
    (whole : window A 0 1 [L] [2] []=[4,4,4,2,6,9,8,d]++T) :
    4≤d ∧ d≤15 := by
  obtain ⟨S,l,b,boundS,lb,state,word⟩ :=
    shifted_prefix_state A T L d boundA reverseZero whole
  have reverseBound : exitCarry S.reverse 1≤1 :=
    exit_bound S.reverse 1 (by decide) (by simpa using boundS)
  have lower : b≤d := window_head_lower S T l L b d word
  have bbound : b≤6 := by omega
  exact ⟨by omega,window_head_upper S T l L b d Lbound bbound word⟩

#print axioms shifted_prefix4442698_next_lower
#print axioms shifted_prefix4442698_next_bounds
end N76RightTailPrefix4442698
