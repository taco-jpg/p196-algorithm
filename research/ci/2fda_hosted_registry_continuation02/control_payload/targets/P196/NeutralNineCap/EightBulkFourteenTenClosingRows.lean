import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourteenTenAlphabet

/-! Exact final-row alternatives for the surviving predecessors1 and9
before [14,10,1,4], with their original physical prefixes. -/
namespace NeutralNineCap.EightBulkFourteenTenClosingRows
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "fourteenClosingEvenImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.extended_even_image))
macro "fourteenClosingMiddleBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.extended_middle_bound))
macro "fourteenClosingOddImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenTenPredecessors
    `NeutralNineCap.EightBulkFourteenTenPredecessors.extended_odd_image))

private theorem source_selection (a z l D : Nat)
    (ha : a=1 ∨ a=10) (hz : z≤18) (hl : l≤1)
    (hD : D=(a+(z+l)/10)%10+(z+a/10)%10) :
    (D=9 → z=8 ∨ z=17) ∧
    (D=10 → (a=1 ∧ z=9 ∧ l=0) ∨ z=18) := by
  rcases ha with rfl|rfl
  · by_cases hz8 : z≤8
    · have hp : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
      simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm] at hD
      constructor
      · intro h9
        exact Or.inl (by omega)
      · intro h10
        omega
    · by_cases hz9 : z=9
      · subst z
        have hp : (9+l)/10=l := by omega
        have hm : (1+l)%10=1+l := Nat.mod_eq_of_lt (by omega)
        simp only [hp,hm,Nat.reduceDiv,Nat.add_zero,Nat.reduceMod] at hD
        constructor
        · intro h9
          omega
        · intro h10
          exact Or.inl ⟨rfl,rfl,by omega⟩
      · have hp : (z+l)/10=1 := by omega
        have hm : z%10=z-10 := by omega
        simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm] at hD
        constructor
        · intro h9
          exact Or.inr (by omega)
        · intro h10
          exact Or.inr (by omega)
  · by_cases hz8 : z≤8
    · have hp : (z+l)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,hm] at hD
      constructor
      · intro h9
        exact Or.inl (by omega)
      · intro h10
        omega
    · by_cases hz9 : z=9
      · subst z
        have hp : (9+l)/10=l := by omega
        have hm : (10+l)%10=l := by omega
        simp only [hp,hm,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hD
        constructor <;> intro h <;> omega
      · have hp : (z+l)/10=1 := by omega
        have hm : (z+1)%10=z-9 := by omega
        simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hm] at hD
        constructor
        · intro h9
          exact Or.inr (by omega)
        · intro h10
          exact Or.inr (by omega)

private theorem scalar_selection (a z l n D s : Nat)
    (ha : a=1 ∨ a=10) (hz : z≤18) (hl : l≤1) (hn : n≤1)
    (hD : D=(a+(z+l)/10)%10+(z+a/10)%10)
    (hDb : D≤11) (hcarry : (D+n)/10=1)
    (hs : s=(D+n)%10+D%10) (hsopt : s=1 ∨ s=9) :
    n=1 ∧
    ((s=1 ∧ D=10 ∧ ((a=1 ∧ z=9 ∧ l=0) ∨ z=18)) ∨
     (s=9 ∧ D=9 ∧ (z=8 ∨ z=17))) := by
  have hsel := source_selection a z l D ha hz hl hD
  by_cases h9 : D=9
  · have hn1 : n=1 := by omega
    have hs9 : s=9 := by
      simpa only [h9,hn1,Nat.reduceAdd,Nat.reduceMod] using hs
    exact ⟨hn1,Or.inr ⟨hs9,h9,hsel.1 h9⟩⟩
  · have hDlo : 10≤D := by omega
    have hm : D%10=D-10 := by omega
    have hmn : (D+n)%10=D+n-10 := by omega
    have hs1 : s=1 := by omega
    have hD10 : D=10 := by omega
    have hn1 : n=1 := by omega
    exact ⟨hn1,Or.inl ⟨hs1,hD10,hsel.2 hD10⟩⟩

theorem returning_full_fourteen_ten_closing_rows
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat)
    (hroot : word 0++R 0=P0++[s,14,10,1,4]) :
    ∃ Q V z a D,
      word (304*k-2)++R (304*k-2)=Q++[z,a,5,9,10] ∧
      word (304*k-1)++R (304*k-1)=V++[D,6,15,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry V 0=1 ∧
      ((s=1 ∧ D=10 ∧ ((a=1 ∧ z=9 ∧ exitCarry Q 1=0) ∨ z=18)) ∨
       (s=9 ∧ D=9 ∧ (z=8 ∨ z=17))) := by
  have hsopt := (EightBulkFourteenTenAlphabet.returning_full_fourteen_ten_alphabet
    k R hk h P0 s hroot).1
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,a,hX,hY,haopts,hW1⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[s]) 1 (by decide) (by
        simpa only [Nat.reduceAdd,List.append_assoc,List.singleton_append] using hroot)
  change X=P++[a,5,9,10] at hX
  change Y=W++[6,15,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen8 : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPb : bounded P := by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX]
    exact List.mem_append_left _ ht
  have hPn : P≠[] := by
    intro hz
    have hh := congrArg List.length hX
    simp only [hz,List.nil_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨Q,z,hP⟩ : ∃ Q z, P=Q++[z] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,z,hP⟩
    · exact False.elim (hPn hz)
    · exact ⟨Q,z,by simpa only [List.concat_eq_append] using hP⟩
  have hQb : bounded Q := by
    intro t ht
    apply hPb t
    rw [hP]
    exact List.mem_append_left _ ht
  have hz : z≤18 := hPb z (by rw [hP]; simp)
  let l := exitCarry Q 1
  have hl : l≤1 := exit_bound Q 1 (by decide) hQb
  have hX5 : X=Q++[z,a,5,9,10] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hX
  let D := (a+(z+l)/10)%10+(z+a/10)%10
  have hD : D≤11 := fourteenClosingMiddleBound a z l D haopts hz hl rfl
  obtain ⟨V,hwE⟩ := even_window_split Q [a,5,9,10] z 1 1 0 (highA 302)
  have hY4 : Y=V++[D,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX5,Nat.zero_add] using he)
    change V++evenTail [z,a,5,9,10] l 1 0=Y++[2] at hh
    rw [fourteenClosingEvenImage z a l hz hl haopts] at hh
    have hh' : (V++[D,6,15,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[D] := by
    have hh : W++[6,15,0]=(V++[D])++[6,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hY.symm.trans hY4
    exact List.append_cancel_right hh
  have hVb : bounded V := by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY4]
    exact List.mem_append_left _ ht
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) hVb
  have hcarry : (D+n)/10=1 := by
    rw [hWV,exit_append] at hW1
    exact hW1
  obtain ⟨U,hwO⟩ := odd_window_split V [D,6,15,0] 0 2
  have hraw : U++[(D+n)%10+D%10,14,10,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY4] using ho)
    change U++oddTail [D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [fourteenClosingOddImage D n hcarry] at hh
    exact hh
  have hs : s=(D+n)%10+D%10 := by
    have hh : (U++[(D+n)%10+D%10])++[14,10,1,4]=
        (([9]++P0)++[s])++[14,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    simpa only [List.getLastD_concat] using hlast.symm
  have hselect := scalar_selection a z l n D s haopts hz hl hn rfl hD hcarry hs hsopt
  refine ⟨Q,V,z,a,D,hX5,hY4,haopts,hselect.1,?_⟩
  simpa only [l] using hselect.2

theorem returning_cap_fourteen_ten_closing_rows
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (s : Nat) (hroot : R 0=P0++[s,14,10,1,4]) :
    ∃ Q V z a D,
      word (304*k-2)++R (304*k-2)=Q++[z,a,5,9,10] ∧
      word (304*k-1)++R (304*k-1)=V++[D,6,15,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry V 0=1 ∧
      ((s=1 ∧ D=10 ∧ ((a=1 ∧ z=9 ∧ exitCarry Q 1=0) ∨ z=18)) ∨
       (s=9 ∧ D=9 ∧ (z=8 ∨ z=17))) := by
  apply returning_full_fourteen_ten_closing_rows k R hk h (word 0++P0) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_fourteen_ten_closing_rows
#print axioms returning_cap_fourteen_ten_closing_rows
end NeutralNineCap.EightBulkFourteenTenClosingRows
