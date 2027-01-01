import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyTerminal

/-! The actual phase41 reverse guard rejects phase40 heads0/9.
The complete phase40 terminal10 map and every earlier whole word remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyHeadExclusion

def phase40Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    ((7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)

theorem phase40_fourteen_prefix (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 40) 1 5 10)
      (D++[14,14]) (Z++[10,10])) :
    phase40Prefix D=Z++[10] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 1≤1 :=
    exit_bound D.reverse 1 (by decide) (by simpa [bounded] using hD)
  have hcq : (14+exitCarry D 1)/10=1 := by omega
  have hcm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  have hlo : digits (D++[14,14]) 1=
      digits D 1++[4+exitCarry D 1,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (D++[14,14]).reverse 1).reverse=
      (digits D.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[14,14]).reverse 1=exitCarry D.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 40).lowIn=1 := rfl
  have hH0 : (tableFrame 40).highLeft0=[7] := rfl
  have hH1 : (tableFrame 40).highLeft1=[8] := rfl
  have hR : (tableFrame 40).highRight0=[] := rfl
  have hTL : (tableFrame 40).targetLeft=[] := rfl
  have hTR : (tableFrame 40).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[14,14]).reverse 1=0 then
        (tableFrame 40).highLeft0 else (tableFrame 40).highLeft1)=
      [7+exitCarry D.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[14,14]) 1 1 [5]
      [7+exitCarry D.reverse 1] []=Z++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[4+exitCarry D 1]).length=
      ((7+exitCarry D.reverse 1)::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (D++[14,14]) 1 1 [5]
      [7+exitCarry D.reverse 1] []=phase40Prefix D++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase40Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase40Prefix D++[10,10]=(Z++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The actual phase41 prefix guard, with its full input/output words. -/
theorem phase41_ten_reverse_guard (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 41) 1 1 2)
      (A++[10,10]) (Z++[2,2])) : exitCarry A.reverse 1=1 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hp0 : (tableFrame 41).prefix0=false := rfl
  have hp1 : (tableFrame 41).prefix1=true := rfl
  have hex : exitCarry (A++[10,10]).reverse 1=exitCarry A.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hg : (if exitCarry A.reverse 1=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hn : exitCarry A.reverse 1≠0 := by
    intro hz
    simp [hz] at hg
  omega

/-- The full terminal10 equality handles every empty-word boundary. -/
theorem phase40_zero_nine_impossible (D A : List Nat)
    (hD : bounded D) (hA : bounded A)
    (hmap : phase40Prefix D=A++[10])
    (hrA : exitCarry A.reverse 1=1)
    (hhead : D.headD 0=0 ∨ D.headD 0=9) : False := by
  cases D with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.getLastD 0) hmap
    simp [phase40Prefix,digits,exitCarry,List.getLastD_concat] at hh
  | cons d T =>
    have hT : bounded T := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    have hc : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hd : d=0 ∨ d=9 := by simpa only [List.headD_cons] using hhead
    have hf : (phase40Prefix (d::T)).headD 0=
        (d+1)%10+(7+(d+exitCarry T.reverse 1)/10) := by
      simp only [phase40Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry]
    have hle : (phase40Prefix (d::T)).headD 0≤8 := by
      rw [hf]
      rcases hd with rfl|rfl <;> omega
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    cases A with
    | nil =>
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons a S =>
      have hS : bounded S := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      have hs : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
      have ha : (a+exitCarry S.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hrA
      simp only [List.cons_append,List.headD_cons] at hh
      omega

/-- Pull the exclusions through the same accepted phase39 aligned word. -/
theorem aligned_zero_one_head_restrictions (L D : List Nat)
    (hL : bounded L) (hrL : exitCarry L.reverse 1=1)
    (hword : D=N152CarrySeparation.NeutralRunInverse.aligned L 0 1)
    (hzero : D.headD 0≠0) (hnine : D.headD 0≠9) :
    L.headD 0≠9 ∧ (L.headD 0=10 → exitCarry L.tail.reverse 1=1) := by
  cases L with
  | nil => simp
  | cons a S =>
    have hS : bounded S := by
      intro x hx
      exact hL x (List.mem_cons_of_mem a hx)
    have hc : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hwhole : (a+exitCarry S.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrL
    have hf : D.headD 0=a%10+(a+exitCarry S.reverse 1)%10 := by
      rw [hword,aligned_cons]
      simp only [Nat.add_zero,List.headD_cons]
    constructor
    · intro ha
      have ha9 : a=9 := by simpa only [List.headD_cons] using ha
      have hc1 : exitCarry S.reverse 1=1 := by omega
      have hd9 : D.headD 0=9 := by
        simpa only [ha9,hc1,Nat.reduceAdd,Nat.reduceMod] using hf
      exact hnine hd9
    · intro ha
      have ha10 : a=10 := by simpa only [List.headD_cons] using ha
      have hm : (10+exitCarry S.reverse 1)%10=exitCarry S.reverse 1 := by omega
      have hd : D.headD 0=exitCarry S.reverse 1 := by
        simpa only [ha10,hm,Nat.reduceMod,Nat.zero_add] using hf
      have hc1 : exitCarry S.reverse 1=1 := by
        have hn : exitCarry S.reverse 1≠0 := by
          intro hz
          exact hzero (hd.trans hz)
        omega
      simpa only [List.tail_cons] using hc1

abbrev FortyHeadTrace (Q : Nat → List Nat) : Prop :=
  bounded (Q 40) ∧ bounded (Q 41) ∧
    phase40Prefix (Q 40)=Q 41++[10] ∧
    Accept (leftFrame (tableFrame 41) 1 1 2)
      (Q 41++[10,10]) (Q 42++[2,2]) ∧
    exitCarry (Q 41).reverse 1=1 ∧
    (Q 40).headD 0≠0 ∧ (Q 40).headD 0≠9 ∧
    (Q 39).headD 0≠9 ∧
    ((Q 39).headD 0=10 → exitCarry (Q 39).tail.reverse 1=1)

/-- Preserve both earlier complete traces before adding the actual guard. -/
theorem returning_phase40_head_exclusions
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q := by
  have hprior := returning_phase37_forty_terminal_trace Q h
  have hkeep := hprior
  obtain ⟨T,R,L,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,
    h39,hLf,hLr,h40,hQ40,hrest⟩ := hprior.2
  have he40 := h 40 (by decide)
  change Accept (leftFrame (tableFrame 40) 1 5 10)
    (Q 40++[14,14]) (Q 41++[10,10]) at he40
  have he41 := h 41 (by decide)
  change Accept (leftFrame (tableFrame 41) 1 1 2)
    (Q 41++[10,10]) (Q 42++[2,2]) at he41
  have hQ41 : bounded (Q 41) := by
    intro x hx
    exact he41.1 x (List.mem_append_left _ hx)
  have hm := phase40_fourteen_prefix (Q 40) (Q 41) he40
  have hr := phase41_ten_reverse_guard (Q 41) (Q 42) he41
  have hz : (Q 40).headD 0≠0 := by
    intro hh
    exact phase40_zero_nine_impossible (Q 40) (Q 41) hQ40 hQ41 hm hr (Or.inl hh)
  have hn : (Q 40).headD 0≠9 := by
    intro hh
    exact phase40_zero_nine_impossible (Q 40) (Q 41) hQ40 hQ41 hm hr (Or.inr hh)
  have hp := aligned_zero_one_head_restrictions L (Q 40) hL hLr h40 hz hn
  have hpQ : (Q 39).headD 0≠9 ∧
      ((Q 39).headD 0=10 → exitCarry (Q 39).tail.reverse 1=1) := by
    simpa only [h39] using hp
  exact ⟨hkeep.1,hkeep.2,hQ40,hQ41,hm,he41,hr,hz,hn,hpQ⟩

#print axioms phase40_fourteen_prefix
#print axioms phase41_ten_reverse_guard
#print axioms phase40_zero_nine_impossible
#print axioms aligned_zero_one_head_restrictions
#print axioms returning_phase40_head_exclusions
end PhaseFortyHeadExclusion
end UniformCapLeftTailDynamics

