import P196.PeriodicCarryStructure.IndependentPhases.Certificate

/-! The entire displayed independent-phase family is realizable and is
strictly outside the complementary-template class, but its second ordinary
addition is a palindrome. These are unbounded-length statements. -/

namespace PaperIndependentPhases

open Agent109 PaperMultiBand PaperMultiBandSafety

def initial : State := ⟨2,4,[10],[],[]⟩
def following : State := ⟨4,8,[1,3],[6],[8]⟩

theorem initial_valid : initial.Valid := by decide
theorem initial_gamma : initial.gamma=1 := by decide
theorem initial_raw : initial.raw=following := by decide
theorem initial_unsafe_test : ¬initial.StepPal := by decide

theorem wrap_mirr (B C : Word) (a G : Nat) (hC : Agent109.Cert.Mirr C) :
    Agent109.Cert.Mirr (wrap B a G C) := by
  have h:=Agent109.Cert.mirr_wrap (B++List.replicate G a) C hC
  simpa only [wrap,List.reverse_append,List.reverse_replicate,List.append_assoc] using h

theorem initial_mirr (G H : Nat) : Agent109.Cert.Mirr (initial.word G H) :=
  wrap_mirr [10] _ 2 G (wrap_mirr [] [] 4 H Agent109.Cert.Mirr.nil)

theorem initial_shape (G H : Nat) :
    (initial.word G H).length=2*G+2*H+2 ∧ (initial.word G H).reverse=initial.word G H := by
  constructor
  · simp only [initial,State.word,wrap_length,List.length_cons,List.length_nil]
    omega
  · simp [initial,State.word,wrap,List.reverse_append,List.append_assoc]

theorem initial_bounded (G H : Nat) : Bounded (initial.word G H) :=
  bounded_wrap [10] _ 2 G (by decide)
    (bounded_wrap [] [] 4 H (by decide) (by decide) (by decide)) (by decide)

theorem initial_realized (G H : Nat) : ∃ n,0<n ∧ pairWord n=initial.word G H := by
  obtain ⟨D,hD,hd,hl⟩:=Agent109.Cert.realize _ (initial_mirr G H) (initial_bounded G H)
  have hp : LastPos (initial.word G H) := by
    intro x hx
    simp only [initial,State.word,wrap,List.getLast?_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] at hx
    omega
  have hcan : Canon D := (canon_iff D).mpr ⟨hd,hl hp⟩
  have hpos : 0<evalL D := by
    cases D with
    | nil =>
      have hh:=congrArg List.length hD
      simp [pair,zipAdd,initial,State.word,wrap] at hh
    | cons d ds => exact evalL_pos_of_canon d ds hcan
  refine ⟨evalL D,hpos,?_⟩
  rw [pairWord,digits_evalL D hcan,hD]

theorem initial_output_ends (G H : Nat) (hG : 2≤G) (hH : 2≤H) :
    (normalize (initial.word G H) 0).head?=some 0 ∧
      (normalize (initial.word G H) 0).getLast?=some 1 := by
  have h:=outer_partition (initial.config G H).first (initial.config G H).rest initial.C
    (initial.valid_config initial_valid G H).1 initial_valid.2.2.2.2
  change normalize (initial.config G H).word 0=_ at h
  rw [initial.config_word G H hG hH] at h
  have hL : outerLeft 2 [10]=[0,3] := by decide
  have hR : outerRight 2 [10] 1=[0,1] := by decide
  have hg : Agent2Exterior.overflow 2 [10]=1 := by decide
  simp only [State.config,initial] at h
  rw [hg,hL,hR] at h
  change normalize (initial.word G H) 0=_ at h
  rw [h]
  constructor
  · rfl
  · simp only [List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or]

theorem initial_ordinary_ends (G H n : Nat) (hG : 2≤G) (hH : 2≤H)
    (hn : pairWord n=initial.word G H) :
    (digits (Lychrel196.step n)).head?=some 0 ∧
      (digits (Lychrel196.step n)).getLast?=some 1 := by
  have hc:=canon_normalize (pairWord n) 0 (bounded_pair_digits n) (by decide) (lastPos_pairWord n)
  have hv : step n=evalL (normalize (pairWord n) 0) := by
    rw [evalL_norm,step_eq_evalL_pair]
    rfl
  rw [Agent109.Compat.step_eq,hv,digits_evalL _ hc,hn]
  exact initial_output_ends G H hG hH

theorem initial_first_not_palindrome (G H n : Nat) (hG : 2≤G) (hH : 2≤H)
    (hn : pairWord n=initial.word G H) : ¬Lychrel196.Palindrome (Lychrel196.step n) := by
  rw [initial.ordinary_palindrome initial_valid G H n hG hH hn]
  exact initial_unsafe_test

theorem initial_first_pair (G H n : Nat) (hG : 2≤G) (hH : 2≤H)
    (hn : pairWord n=initial.word G H) :
    pairWord (Lychrel196.step n)=following.word (G-1) (H-1) := by
  have he:=initial.ordinary_raw_step initial_valid G H n hG hH hn
  rw [initial_raw,initial_gamma] at he
  simpa only [show G+1-2=G-1 by omega,show H+1-2=H-1 by omega] using he

theorem wrap_predicate (P : Nat → Prop) (B C : Word) (a G : Nat)
    (hB : ∀ x∈B,P x) (hC : ∀ x∈C,P x) (ha : P a) :
    ∀ x∈wrap B a G C,P x := by
  intro x hx
  simp only [wrap,List.mem_append,List.mem_reverse,List.mem_replicate] at hx
  rcases hx with (((hx|hx)|hx)|hx)|hx
  · exact hB x hx
  · exact hx.2 ▸ ha
  · exact hC x hx
  · exact hx.2 ▸ ha
  · exact hB x hx

theorem following_low (G H : Nat) : ∀ x∈following.word G H,x≤8 :=
  wrap_predicate (fun x=>x≤8) [1,3] _ 4 G (by decide)
    (wrap_predicate (fun x=>x≤8) [6] [8] 8 H (by decide) (by decide) (by decide)) (by decide)

theorem following_symmetric (G H : Nat) : (following.word G H).reverse=following.word G H := by
  simp [following,State.word,wrap,List.reverse_append,List.append_assoc]

theorem low_norm (W : Word) (h : ∀ x∈W,x<10) : norm W 0=(W,0) := by
  induction W with
  | nil => rfl
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht : ∀ y∈xs,y<10 := fun y hy=>h y (by simp [hy])
    simp only [norm,Nat.add_zero,Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx,ih ht]

theorem following_normalized (G H : Nat) : normalize (following.word G H) 0=following.word G H := by
  rw [normalize_eq_norm,low_norm _ (fun x hx=>Nat.lt_of_le_of_lt (following_low G H x hx) (by decide))]
  simp [carryWord]

theorem initial_second_palindrome (G H n : Nat) (hG : 2≤G) (hH : 2≤H)
    (hn : pairWord n=initial.word G H) :
    Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) := by
  have hp:=initial_first_pair G H n hG hH hn
  have hiff : Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) ↔
      (normalize (pairWord (Lychrel196.step n)) 0).reverse=
        normalize (pairWord (Lychrel196.step n)) 0 := by
    rw [Agent109.Compat.palindrome_eq,Agent109.Compat.step_eq,step_palindrome_iff]
  apply hiff.mpr
  rw [hp,following_normalized,following_symmetric]

theorem initial_alphabet (G H x : Nat) (hx : x∈initial.word G H) :
    x=2 ∨ x=4 ∨ x=10 :=
  wrap_predicate (fun y=>y=2 ∨ y=4 ∨ y=10) [10] _ 2 G (by decide)
    (wrap_predicate (fun y=>y=2 ∨ y=4 ∨ y=10) [] [] 4 H
      (by decide) (by decide) (by decide)) (by decide) x hx

theorem initial_not_complementary (G H c U V : Nat) (B A C : Word)
    (hc : Phase c) (hU : 2≤U) (hV : 2≤V) :
    initial.word G H≠template c B A C U V := by
  intro he
  have h1 : c∈template c B A C U V := by
    simp [template,show 0<U by omega,show U≠0 by omega]
  have h2 : 18-c∈template c B A C U V := by
    simp [template,show 0<V by omega,show V≠0 by omega]
  rw [←he] at h1 h2
  have h1':=initial_alphabet G H c h1
  have h2':=initial_alphabet G H (18-c) h2
  unfold Phase at hc
  omega

theorem displayed_numeric_control :
    pairWord 9224400001=initial.word 2 2 ∧
      Lychrel196.step 9224400001=10224444230 ∧
      Lychrel196.step 10224444230=13468886431 := by decide

end PaperIndependentPhases

#print axioms PaperIndependentPhases.initial_realized
#print axioms PaperIndependentPhases.initial_shape
#print axioms PaperIndependentPhases.initial_output_ends
#print axioms PaperIndependentPhases.initial_ordinary_ends
#print axioms PaperIndependentPhases.initial_first_not_palindrome
#print axioms PaperIndependentPhases.initial_first_pair
#print axioms PaperIndependentPhases.following_low
#print axioms PaperIndependentPhases.following_normalized
#print axioms PaperIndependentPhases.initial_second_palindrome
#print axioms PaperIndependentPhases.initial_not_complementary
#print axioms PaperIndependentPhases.displayed_numeric_control
