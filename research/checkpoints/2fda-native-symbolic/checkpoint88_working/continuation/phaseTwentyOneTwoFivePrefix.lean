import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors

/-! Extend the genuine phase21 predecessor by one coefficient. The
same phase25 terminal five forces the actual phase23 prefix reset. -/
namespace NeutralNineCap.EightBulkPhaseTwentyOneTwoFivePrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoFiveWindow21" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
    `NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors.window21))

macro "existingTwoFiveWindow22" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
    `NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors.window22))

macro "existingTwoFiveWindow23" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
    `NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors.window23))

macro "existingTwoFiveWindow24" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors
    `NeutralNineCap.EightBulkPhaseTwentyOneFivePredecessors.window24))

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

def TwoFiveOptions (a c : Nat) : Prop :=
  2*a+c≤5 ∨ (10≤2*a+c ∧ 2*a+c≤14)

private theorem image21 (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,2,5] c 5=[2*a+c,4,10,10] := by
  have hs : a+c<10 := by omega
  have ha : a<10 := by omega
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt hs
  have ham : a%10=a := Nat.mod_eq_of_lt ha
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,ham,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem image22 (i c : Nat) (hi : i≤18) (hc : c≤1) :
    evenTail [i,4,10] c 1 0=[4+(i+c)/10+i%10,5,2] := by
  have hq : (i+c)/10≤1 := by omega
  have hd : (4+(i+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+(i+c)/10)%10=4+(i+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image23 (c : Nat) (hc : c≤1) :
    oddTail [5,2] c 5=[10+c,4,10] := by
  rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image24 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [10+c,4] d 1 0=[5+c,5] := by
  rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem crop_length_impossible (n : Nat) (h : 3=1+(8+n)) : False := by omega

private theorem fifth_eq_zero (c : Nat) (h : 5+c=5) : c=0 := by omega

private theorem zero_exit_small (d c : Nat) (h : (d+c)/10=0) : d≤9 := by omega

private theorem small_image_inverse (i c : Nat) (hi : i≤18) (hc : c≤1)
    (h : 4+(i+c)/10+i%10≤9) :
    i≤5 ∨ (10≤i ∧ i≤14) := by
  by_cases hs : i≤8
  · have hd : (i+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : i%10=i := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases hn : i=9
    · have hm : i%10=9 := by simpa only [hn,Nat.reduceMod]
      rw [hm] at h
      omega
    · have hd : (i+c)/10=1 := by omega
      have hm : i%10=i-10 := by omega
      rw [hd,hm] at h
      exact Or.inr (by omega)

theorem phase21_two_five_prefix
    (r : Nat) (R : Nat → List Nat) (P : List Nat) (a : Nat)
    (hrow : wordAt r 21++R 21=P++[a,2,5])
    (hzero : exitCarry (P++[a]) (lowInAt r 21)=0)
    (hsteps : ∀ t, 21≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    TwoFiveOptions a (exitCarry P (lowInAt r 21)) ∧
      ∃ P23 : List Nat, ∃ d : Nat,
        wordAt r 23++R 23=P23++[d,5,2] ∧
        exitCarry (P23++[d]) (lowInAt r 23)=0 ∧ d≤9 := by
  have hroot5 : wordAt r 21++R 21=(P++[a,2])++[5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow
  have hsplit : P++[a,2]=(P++[a])++[2] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hzero2 : exitCarry (P++[a,2]) (lowInAt r 21)=0 := by
    rw [hsplit,exit_append,hzero]
    rfl
  obtain ⟨_Q,P25,_P26,_a,_hP,_hoptions,hrow25,_hzero25,_hrow26⟩ :=
    EightBulkPhaseTwentyOneFivePredecessors.phase21_five_predecessors
      r R (P++[a,2]) hroot5 hzero2 hsteps
  have h21 := hsteps 21 (by decide) (by decide)
  have h22 := hsteps 22 (by decide) (by decide)
  have h23 := hsteps 23 (by decide) (by decide)
  have h24 := hsteps 24 (by decide) (by decide)
  have h21' : Accept (rightFrameAtCut r 21) (P++[a,2,5]) (wordAt r 22++R 22) := by
    rw [←hrow]
    exact h21
  let c21 := exitCarry P (lowInAt r 21)
  have hreset : (a+c21)/10=0 := by
    simpa only [exit_append,exitCarry,c21] using hzero
  let i := 2*a+c21
  have hw21 := existingTwoFiveWindow21 r (P++[a,2,5]) (wordAt r 22++R 22) h21'
  obtain ⟨P22,hs21⟩ := odd_window_split P [a,2,5] (lowInAt r 21) 5
  have hrow22 : wordAt r 22++R 22=P22++[i,4,10] := by
    have hh := hs21.symm.trans hw21
    change P22++oddTail [a,2,5] c21 5=(wordAt r 22++R 22)++[10] at hh
    rw [image21 a c21 hreset] at hh
    have he : (P22++[i,4,10])++[10]=(wordAt r 22++R 22)++[10] := by
      simpa only [i,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h22' : Accept (rightFrameAtCut r 22) (P22++[i,4,10]) (wordAt r 23++R 23) := by
    rw [←hrow22]
    exact h22
  have hi : i≤18 := h22'.1 i (by simp)
  let c22 := exitCarry P22 (lowInAt r 22)
  have hc22 : c22≤1 := prefix_bound r 22 P22 [i,4,10] (wordAt r 23++R 23) h22'
  let d := 4+(i+c22)/10+i%10
  have hw22 := existingTwoFiveWindow22 r (P22++[i,4,10]) (wordAt r 23++R 23) h22'
  obtain ⟨W,hs22⟩ := even_window_split P22 [4,10] i (lowInAt r 22) 1 0 (highAAt r 22)
  have he22 : W++[d,5,2]=[vPrevAt r 22]++(wordAt r 23++R 23) := by
    have hh := hs22.symm.trans (by simpa only [Nat.zero_add] using hw22)
    change W++evenTail [i,4,10] c22 1 0=[vPrevAt r 22]++(wordAt r 23++R 23) at hh
    rw [image22 i c22 hi hc22] at hh
    exact hh
  obtain ⟨P23,hrow23⟩ : ∃ P23, wordAt r 23++R 23=P23++[d,5,2] := by
    cases hw : W with
    | nil =>
      rw [hw] at he22
      have hl := congrArg List.length he22
      have hbad : 3=1+(8+(R 23).length) := by
        simpa only [List.length_append,List.length_cons,List.length_nil,
          wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.add_comm] using hl
      exact False.elim (crop_length_impossible (R 23).length hbad)
    | cons v P23 =>
      rw [hw] at he22
      have hh := congrArg List.tail he22
      refine ⟨P23,?_⟩
      simpa only [List.cons_append,List.nil_append,List.tail_cons] using hh.symm
  let Q23 := P23++[d]
  have h23' : Accept (rightFrameAtCut r 23) (Q23++[5,2]) (wordAt r 24++R 24) := by
    have hh := h23
    rw [hrow23] at hh
    simpa only [Q23,List.append_assoc,List.cons_append,List.nil_append] using hh
  let c23 := exitCarry Q23 (lowInAt r 23)
  have hc23 : c23≤1 := prefix_bound r 23 Q23 [5,2] (wordAt r 24++R 24) h23'
  have hw23 := existingTwoFiveWindow23 r (Q23++[5,2]) (wordAt r 24++R 24) h23'
  obtain ⟨P24,hs23⟩ := odd_window_split Q23 [5,2] (lowInAt r 23) 5
  have hrow24 : wordAt r 24++R 24=P24++[10+c23,4] := by
    have hh := hs23.symm.trans hw23
    change P24++oddTail [5,2] c23 5=(wordAt r 24++R 24)++[10] at hh
    rw [image23 c23 hc23] at hh
    have he : (P24++[10+c23,4])++[10]=(wordAt r 24++R 24)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h24' : Accept (rightFrameAtCut r 24) (P24++[10+c23,4]) (wordAt r 25++R 25) := by
    rw [←hrow24]
    exact h24
  let c24 := exitCarry P24 (lowInAt r 24)
  have hc24 : c24≤1 := prefix_bound r 24 P24 [10+c23,4] (wordAt r 25++R 25) h24'
  have hw24 := existingTwoFiveWindow24 r (P24++[10+c23,4]) (wordAt r 25++R 25) h24'
  obtain ⟨U25,hs24⟩ := even_window_split P24 [4] (10+c23) (lowInAt r 24) 1 0 (highAAt r 24)
  have hrow25' : wordAt r 25++R 25=U25++[5+c23] := by
    have hh := hs24.symm.trans (by simpa only [Nat.zero_add] using hw24)
    change U25++evenTail [10+c23,4] c24 1 0=(wordAt r 25++R 25)++[5] at hh
    rw [image24 c23 c24 hc23 hc24] at hh
    have he : (U25++[5+c23])++[5]=(wordAt r 25++R 25)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hlast : 5+c23=5 := last_cell_eq U25 P25 _ 5 (hrow25'.symm.trans hrow25)
  have hc230 : c23=0 := fifth_eq_zero c23 hlast
  have hsmall : d≤9 := zero_exit_small d (exitCarry P23 (lowInAt r 23)) (by
    simpa only [c23,Q23,exit_append,exitCarry] using hc230)
  have hopts : TwoFiveOptions a c21 :=
    small_image_inverse i c22 hi hc22 hsmall
  exact ⟨hopts,P23,d,hrow23,hc230,hsmall⟩

#print axioms phase21_two_five_prefix
end NeutralNineCap.EightBulkPhaseTwentyOneTwoFivePrefix
