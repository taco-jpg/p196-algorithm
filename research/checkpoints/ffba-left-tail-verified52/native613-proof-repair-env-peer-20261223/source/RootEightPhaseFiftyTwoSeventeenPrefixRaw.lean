import P196.N152CarrySeparation.SevenFrameLiteralBridge
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! Raw unbounded carry obstructions for the first and second u17 source rows.
The two leading15 lemmas and first-row scalar are extracted from Cap's
uncompiled first-row source 632dd8ace6d2ebf177d07d8d10fd1d6b4eb97b6e.
The new reverse-carry lemma and terminal-four argument retain the actual
source word, variable final coefficient, and reverse inlet.
No physical ReturningLeftCap or original196 conclusion is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyTwoSeventeenPrefixRaw

theorem shifted_nine_fifteen_identity
    (C : List Nat) (hC : bounded C) :
    ShiftedNinePrefix.word (15::C) 5 =
      10::List.zipWith (·+·) (digits C 1++[9])
        ((5+exitCarry C.reverse 1)::(digits C.reverse 1).reverse) := by
  have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun n hn => hC n (List.mem_reverse.mp hn))
  have hm : (15+exitCarry C.reverse 1)%10=5+exitCarry C.reverse 1 := by omega
  have hd : digits (15::C).reverse 1 =
      digits C.reverse 1++[5+exitCarry C.reverse 1] := by
    rw [List.reverse_cons,digits_append]
    change digits C.reverse 1++[(15+exitCarry C.reverse 1)%10]=
      digits C.reverse 1++[5+exitCarry C.reverse 1]
    rw [hm]
  have hhi : (digits (15::C).reverse 1).reverse=
      (5+exitCarry C.reverse 1)::(digits C.reverse 1).reverse := by
    rw [hd]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append]
  unfold ShiftedNinePrefix.word
  rw [hhi]
  rfl

theorem one_inlet_five_nine_source_zero_target_one
    (C H : List Nat) (hC : bounded C) (hH : bounded H)
    (hCf : exitCarry C 1=0)
    (hword :
      List.zipWith (·+·) (digits C 1++[9])
        ((5+exitCarry C.reverse 1)::(digits C.reverse 1).reverse)=H) :
    exitCarry H 1=1 := by
  have hw : ShiftedNinePrefix.word (15::C) 5=10::H := by
    simpa only [hword] using shifted_nine_fifteen_identity C hC
  have hsource : exitCarry (15::C) 0=0 := by
    change exitCarry C 1=0
    exact hCf
  have hsourceBounded : bounded (15::C) := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · decide
    · exact hC n hn
  have htargetBounded : bounded (ShiftedNinePrefix.word (15::C) 5) := by
    intro n hn
    rw [hw] at hn
    rcases List.mem_cons.mp hn with rfl|hn
    · decide
    · exact hH n hn
  have hout := ShiftedNinePrefix.source_zero_target_one (15::C) 5
    hsourceBounded hsource htargetBounded
  rw [hw] at hout
  change exitCarry H 1=1 at hout
  exact hout

theorem phase50_three_source_cell
    (a b x t : Nat) (ha : a=4 ∨ a=13) (hx : x=8 ∨ x=17)
    (hb : b≤18) (ht : t≤1)
    (hcell : 3=(a+(b+t)/10)%10+(b+(a+x/10)/10)%10) :
    a=13 ∧ b=9 ∧ t=0 := by
  have hq : (b+t)/10≤1 := by omega
  rcases ha with ha4|ha13
  · have hm : (a+(b+t)/10)%10=4+(b+t)/10 := by
      rw [ha4]
      exact Nat.mod_eq_of_lt (by omega)
    have hmid : (a+x/10)/10=0 := by
      rcases hx with hx8|hx17
      · simp only [ha4,hx8,Nat.reduceDiv,Nat.reduceAdd]
      · simp only [ha4,hx17,Nat.reduceDiv,Nat.reduceAdd]
    rw [hm,hmid] at hcell
    omega
  · have hm : (a+(b+t)/10)%10=3+(b+t)/10 := by
      rw [ha13]
      omega
    have hmid : (a+x/10)/10=1 := by
      rcases hx with hx8|hx17
      · simp only [ha13,hx8,Nat.reduceDiv,Nat.reduceAdd]
      · simp only [ha13,hx17,Nat.reduceDiv,Nat.reduceAdd]
    rw [hm,hmid] at hcell
    have hq0 : (b+t)/10=0 := by omega
    have hmod : (b+1)%10=0 := by omega
    have hb9 : b=9 := by omega
    exact ⟨ha13,hb9,by omega⟩

theorem phase50_three_four_raw_impossible
    (C G : List Nat) (a b x : Nat) (hC : bounded C) (hG : bounded G)
    (ha : a=4 ∨ a=13) (hx : x=8 ∨ x=17) (hb : b≤18)
    (hcell : 3=(a+(b+exitCarry C 1)/10)%10+
      (b+(a+x/10)/10)%10)
    (hmap :
      List.zipWith (·+·) (digits C 1++[(b+exitCarry C 1)%10])
        ((5+exitCarry C.reverse ((b+(a+x/10)/10)/10))::
          (digits C.reverse ((b+(a+x/10)/10)/10)).reverse)=G++[4]) :
    False := by
  have ht : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  obtain ⟨ha13,hb9,hCf0⟩ :=
    phase50_three_source_cell a b x (exitCarry C 1) ha hx hb ht hcell
  have hq : (b+(a+x/10)/10)/10=1 := by
    rcases hx with rfl|rfl <;>
      simp only [hb9,ha13,Nat.reduceAdd,Nat.reduceDiv]
  have hword :
      List.zipWith (·+·) (digits C 1++[9])
        ((5+exitCarry C.reverse 1)::(digits C.reverse 1).reverse)=G++[4] := by
    have hmapOne := hmap
    simp only [hq] at hmapOne
    simpa only [hb9,hCf0,Nat.reduceAdd,Nat.reduceMod] using hmapOne
  have hH : bounded (G++[4]) := by
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · exact hG n hn
    · have he : n=4 := List.mem_singleton.mp hn
      omega
  have hH1 := one_inlet_five_nine_source_zero_target_one C (G++[4])
    hC hH hCf0 hword
  have hG1 : exitCarry G 1≤1 := exit_bound G 1 (by decide) hG
  have hlast : (4+exitCarry G 1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hH0 : exitCarry (G++[4]) 1=0 := by
    simpa only [exit_append,exitCarry] using hlast
  omega

theorem reverse_zero_of_distinct_forward_exits (A : List Nat) :
    bounded A → exitCarry A 0=0 → exitCarry A 1=1 →
      exitCarry A.reverse 0=0 := by
  induction A with
  | nil =>
    intro _ _ _
    rfl
  | cons a A ih =>
    intro hA h0 h1
    have ha : a≤18 := hA a (by simp)
    have hAt : bounded A := by
      intro n hn
      exact hA n (List.mem_cons_of_mem a hn)
    have hne : a/10≠(a+1)/10 := by
      intro he
      have e0 : exitCarry A (a/10)=0 := by
        simpa only [exitCarry,Nat.add_zero] using h0
      have e1 : exitCarry A ((a+1)/10)=1 := by
        simpa only [exitCarry] using h1
      rw [he] at e0
      omega
    have ha9 : a=9 := by omega
    subst a
    have hA0 : exitCarry A 0=0 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h0
    have hA1 : exitCarry A 1=1 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h1
    have hr : exitCarry A.reverse 0=0 := ih hAt hA0 hA1
    simp only [List.reverse_cons,exit_append,exitCarry,hr,
      Nat.reduceAdd,Nat.reduceDiv]

theorem phase50_thirteen_source_cell
    (a b x t : Nat) (ha : a=8 ∨ a=17) (hx : x=8 ∨ x=17)
    (hb : b≤18) (ht : t≤1)
    (hcell : 13=(a+(b+t)/10)%10+(b+(a+x/10)/10)%10) :
    b=5 ∨ b=14 := by
  have hq : (b+t)/10≤1 := by omega
  rcases ha with ha8|ha17
  · have hm : (a+(b+t)/10)%10=8+(b+t)/10 := by
      rw [ha8]
      exact Nat.mod_eq_of_lt (by omega)
    have hmid : (a+x/10)/10=0 := by
      rcases hx with hx8|hx17
      · simp only [ha8,hx8,Nat.reduceDiv,Nat.reduceAdd]
      · simp only [ha8,hx17,Nat.reduceDiv,Nat.reduceAdd]
    rw [hm,hmid,Nat.add_zero] at hcell
    by_cases hb9 : b≤9
    · have hmod : b%10=b := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hcell
      exact Or.inl (by omega)
    · have hq1 : (b+t)/10=1 := by omega
      have hmod : b%10=b-10 := by omega
      rw [hq1,hmod] at hcell
      exact Or.inr (by omega)
  · have hm : (a+(b+t)/10)%10=7+(b+t)/10 := by
      rw [ha17]
      omega
    have hmid : (a+x/10)/10=1 := by
      rcases hx with hx8|hx17
      · simp only [ha17,hx8,Nat.reduceDiv,Nat.reduceAdd]
      · simp only [ha17,hx17,Nat.reduceDiv,Nat.reduceAdd]
    rw [hm,hmid] at hcell
    by_cases hb8 : b≤8
    · have hq0 : (b+t)/10=0 := Nat.div_eq_of_lt (by omega)
      have hmod : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      rw [hq0,hmod] at hcell
      exact Or.inl (by omega)
    · by_cases hb9 : b=9
      · have hmod : (b+1)%10=0 := by
          simp only [hb9,Nat.reduceAdd,Nat.reduceMod]
        rw [hmod] at hcell
        omega
      · have hq1 : (b+t)/10=1 := by omega
        have hmod : (b+1)%10=b-9 := by omega
        rw [hq1,hmod] at hcell
        exact Or.inr (by omega)

def fivePrefix (C : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits C 1++[(b+exitCarry C 1)%10])
    ((5+exitCarry C.reverse (b/10))::(digits C.reverse (b/10)).reverse)

theorem second_prefix_impossible
    (C G : List Nat) (b : Nat) (hC : bounded C) (hG : bounded G)
    (hb : b=5 ∨ b=14)
    (hGf : exitCarry G 0=0) (hGr : exitCarry G.reverse 0=1)
    (hmap : fivePrefix C b=G++[4]) : False := by
  cases hrev : C.reverse with
  | nil =>
    have hh := congrArg List.reverse hrev
    have hnil : C=[] := by
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    have hlast := congrArg (fun A : List Nat => A.getLastD 0) hmap
    rcases hb with rfl|rfl <;>
      simp [fivePrefix,hnil,digits,exitCarry,List.zipWith,
        List.getLastD_concat] at hlast
  | cons x R =>
    let E := R.reverse
    have hshape : C=E++[x] := by
      have hh := congrArg List.reverse hrev
      simpa only [List.reverse_reverse,List.reverse_cons,E] using hh
    have hE : bounded E := by
      intro n hn
      exact hC n (by rw [hshape]; exact List.mem_append_left [x] hn)
    have hx : x≤18 := hC x (by rw [hshape]; simp)
    have hc : exitCarry E 1≤1 := exit_bound E 1 (by decide) hE
    have ht : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
    have hcarry : exitCarry C 1=(x+exitCarry E 1)/10 := by
      rw [hshape,exit_append]
      rfl
    let L := List.zipWith (fun a b : Nat => a+b)
      (digits E 1++[(x+exitCarry E 1)%10])
      ((5+exitCarry C.reverse (b/10))::
        (digits E.reverse ((x+b/10)/10)).reverse)
    have hlo : digits C 1=digits E 1++[(x+exitCarry E 1)%10] := by
      rw [hshape]
      exact digits_append E [x] 1
    have hhi : (digits C.reverse (b/10)).reverse=
        (digits E.reverse ((x+b/10)/10)).reverse++[(x+b/10)%10] := by
      rw [hshape]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,digits]
    have hlen :
        (digits E 1++[(x+exitCarry E 1)%10]).length=
        ((5+exitCarry C.reverse (b/10))::
          (digits E.reverse ((x+b/10)/10)).reverse).length := by
      simp [digits_length]
    have hfactor : fivePrefix C b=
        L++[(b+exitCarry C 1)%10+(x+b/10)%10] := by
      unfold fivePrefix
      rw [hlo,hhi]
      have hz := List.zipWith_append (f := fun a b : Nat => a+b)
        (l₁' := [(b+exitCarry C 1)%10]) (l₂' := [(x+b/10)%10]) hlen
      simpa only [L,List.cons_append,List.append_assoc,
        List.zipWith_cons_cons,List.zipWith_nil_left] using hz
    have hlast : (b+exitCarry C 1)%10+(x+b/10)%10=4 := by
      have hh := congrArg (fun A : List Nat => A.getLastD 0)
        (hfactor.symm.trans hmap)
      simpa only [List.getLastD_concat] using hh
    have hcut : b=14 ∧ x=9 ∧ exitCarry C 1=0 ∧ exitCarry E 1=0 := by
      rcases hb with hb5|hb14
      · have hpad : (b+exitCarry C 1)%10=5+exitCarry C 1 := by
          rw [hb5]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hpad] at hlast
        omega
      · have hpad : (b+exitCarry C 1)%10=4+exitCarry C 1 := by
          rw [hb14]
          omega
        have hdiv : b/10=1 := by simp only [hb14,Nat.reduceDiv]
        rw [hpad,hdiv] at hlast
        have hCf0 : exitCarry C 1=0 := by omega
        have hx9 : x=9 := by omega
        have hEf0 : exitCarry E 1=0 := by
          rw [hx9] at hcarry
          omega
        exact ⟨hb14,hx9,hCf0,hEf0⟩
    obtain ⟨hb14,hx9,hCf0,hEf0⟩ := hcut
    have hCr : exitCarry C.reverse 1=exitCarry E.reverse 1 := by
      rw [hshape,hx9]
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    have hL :
        L=List.zipWith (·+·) (digits E 1++[9])
          ((5+exitCarry E.reverse 1)::(digits E.reverse 1).reverse) := by
      dsimp only [L]
      rw [hb14,hx9,hEf0]
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,hCr]
    have hLG : L=G := by
      have hh := hfactor.symm.trans hmap
      rw [hlast] at hh
      exact List.append_cancel_right hh
    have hGword :
        List.zipWith (·+·) (digits E 1++[9])
          ((5+exitCarry E.reverse 1)::(digits E.reverse 1).reverse)=G :=
      hL.symm.trans hLG
    have hG1 := one_inlet_five_nine_source_zero_target_one E G hE hG
      hEf0 hGword
    have hG0 := reverse_zero_of_distinct_forward_exits G hG hGf hG1
    omega

theorem phase50_thirteen_four_raw_impossible
    (C G : List Nat) (a b x : Nat) (hC : bounded C) (hG : bounded G)
    (ha : a=8 ∨ a=17) (hx : x=8 ∨ x=17) (hb : b≤18)
    (hGf : exitCarry G 0=0) (hGr : exitCarry G.reverse 0=1)
    (hcell : 13=(a+(b+exitCarry C 1)/10)%10+
      (b+(a+x/10)/10)%10)
    (hmap :
      List.zipWith (·+·) (digits C 1++[(b+exitCarry C 1)%10])
        ((5+exitCarry C.reverse ((b+(a+x/10)/10)/10))::
          (digits C.reverse ((b+(a+x/10)/10)/10)).reverse)=G++[4]) :
    False := by
  have ht : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  have hbset := phase50_thirteen_source_cell a b x (exitCarry C 1)
    ha hx hb ht hcell
  have hq : (b+(a+x/10)/10)/10=b/10 := by
    rcases hbset with rfl|rfl <;>
      rcases ha with rfl|rfl <;> rcases hx with rfl|rfl <;> decide
  apply second_prefix_impossible C G b hC hG hbset hGf hGr
  simpa only [fivePrefix,hq] using hmap

#print axioms shifted_nine_fifteen_identity
#print axioms one_inlet_five_nine_source_zero_target_one
#print axioms phase50_three_source_cell
#print axioms phase50_three_four_raw_impossible
#print axioms reverse_zero_of_distinct_forward_exits
#print axioms phase50_thirteen_source_cell
#print axioms second_prefix_impossible
#print axioms phase50_thirteen_four_raw_impossible

end PhaseFiftyTwoSeventeenPrefixRaw
end UniformCapLeftTailDynamics
