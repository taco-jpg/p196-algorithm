import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED. INERT SUPPORT DRAFT, NOT A NATIVE SELECTION.

This structural consequence uses exact finite-word normalization
identities. The words and every reverse exit remain shared. Both shifted
windows retain terminal border 5, including the empty-word case. This is
a necessary head restriction, not a contradiction or a cap construction.
An actual Right228 adapter remains a separate obligation.
-/
namespace N76RightZero35SuffixRigidity
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

theorem aligned_shifted_zero_head_rigidity
    (A C U : List Nat) (L32 L34 : Nat)
    (boundA : ∀ x ∈ A,x≤18)
    (boundC : ∀ x ∈ C,x≤18)
    (boundD : ∀ x ∈ aligned C 1 0,x≤18)
    (zeroA : exitCarry A.reverse 0=0)
    (zeroB : exitCarry (aligned A 1 0).reverse 0=0)
    (window32 : window (aligned A 1 0) 0 0 [L32] [9] []=C++[5])
    (window34 : window (aligned C 1 0) 1 1 [L34]
      [8+exitCarry (aligned C 1 0).reverse 1] []=U++[5])
    (zeroU : exitCarry U.reverse 0=0) :
    ∃ A' C' : List Nat,
      A=2::A' ∧ C=14::C' ∧
      aligned C 1 0=9::aligned C' 1 0 ∧
      exitCarry A'.reverse 0=0 ∧ exitCarry C'.reverse 0=0 ∧
      U.headD 0=8+exitCarry (aligned C' 1 0).reverse 1 := by
  cases A with
  | nil =>
    exfalso
    have border : [L32+9]=C++[5] := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,window,digits] using window32
    have lengths := congrArg List.length border
    simp only [List.length_cons,List.length_nil,List.length_append] at lengths
    have emptyC : C=[] := List.length_eq_zero_iff.mp (by omega)
    rw [emptyC] at border
    have impossible : L32+9=5 := (List.cons.inj border).1
    omega
  | cons a A =>
    let k : Nat := exitCarry A.reverse 0
    have boundA' : ∀ x ∈ A,x≤18 := fun x hx => boundA x (by simp [hx])
    have kbound : k≤1 := exit_bound A.reverse 0 (by decide) (by simpa using boundA')
    rw [reverse_exit] at zeroA
    change (a+k)/10=0 at zeroA
    let b : Nat := (a+1)%10+(a+k)%10
    let B : List Nat := aligned A ((a+1)/10) 0
    have alignedA : aligned (a::A) 1 0=b::B := aligned_cons a A 1 0
    rw [alignedA] at zeroB window32
    rw [reverse_exit] at zeroB
    have bbound : b≤9 := by omega
    have abound : a≤9 := by omega
    have bpositive : 1≤b := by
      by_cases last : a=9
      · have zero : k=0 := by omega
        simp [b,last,zero]
      · have left : a+1<10 := by omega
        have right : a+k<10 := by omega
        change 1≤(a+1)%10+(a+k)%10
        rw [Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]
        omega
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at window32
    cases C with
    | nil =>
      exfalso
      have impossible := congrArg (fun W : List Nat => W.headD 0) window32
      change (b+0)%10+9=5 at impossible
      omega
    | cons c C =>
      have firstC := congrArg (fun W : List Nat => W.headD 0) window32
      change (b+0)%10+9=c at firstC
      have cvalue : c=b+9 := by
        have small : b<10 := by omega
        simpa only [Nat.add_zero,Nat.mod_eq_of_lt small] using firstC.symm
      let s : Nat := exitCarry C.reverse 0
      have boundC' : ∀ x ∈ C,x≤18 := fun x hx => boundC x (by simp [hx])
      have sbound : s≤1 := exit_bound C.reverse 0 (by decide) (by simpa using boundC')
      let d : Nat := (c+1)%10+(c+s)%10
      let D : List Nat := aligned C ((c+1)/10) 0
      have alignedC : aligned (c::C) 1 0=d::D := aligned_cons c C 1 0
      rw [alignedC] at boundD window34
      have dbound : d≤18 := boundD d (by simp)
      have boundD' : ∀ x ∈ D,x≤18 := fun x hx => boundD x (by simp [hx])
      let e : Nat := exitCarry D.reverse 1
      have ebound : e≤1 := exit_bound D.reverse 1 (by decide) (by simpa using boundD')
      have dpositive : 1≤d := by
        change 1≤(c+1)%10+(c+s)%10
        omega
      rw [reverse_exit,N152CarrySeparation.NeutralEvenBarrier.window_cons] at window34
      cases U with
      | nil =>
        exfalso
        have impossible := congrArg (fun W : List Nat => W.headD 0) window34
        change (d+1)%10+(8+(d+e)/10)=5 at impossible
        omega
      | cons u U =>
        have firstU := congrArg (fun W : List Nat => W.headD 0) window34
        change (d+1)%10+(8+(d+e)/10)=u at firstU
        rw [reverse_exit] at zeroU
        have ubound : u≤9 := by omega
        have quotient : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
        have dnine : d=9 := by
          rcases quotient with zero|one
          · rw [zero] at firstU
            omega
          · rw [one] at firstU
            omega
        have exactB : b=5 ∧ s=0 := by
          have relation : 2*b+s=10 := by
            change (c+1)%10+(c+s)%10=9 at dnine
            omega
          omega
        have exactA : a=2 ∧ k=0 := by
          have bfive : (a+1)%10+(a+k)%10=5 := exactB.1
          by_cases last : a=9
          · have zero : k=0 := by omega
            rw [last,zero] at bfive
            omega
          · have left : a+1<10 := by omega
            have right : a+k<10 := by omega
            rw [Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at bfive
            omega
        have cfourteen : c=14 := by omega
        have uvalue : u=8+e := by
          rw [dnine] at firstU
          have exactQuotient : (9+e)/10=e := by omega
          simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,exactQuotient]
            using firstU.symm
        refine ⟨A,C,?_,?_,?_,exactA.2,exactB.2,?_⟩
        · rw [exactA.1]
        · rw [cfourteen]
        · rw [alignedC,dnine]
          simp only [D,cfourteen,Nat.reduceAdd,Nat.reduceDiv]
        · change u=8+exitCarry (aligned C 1 0).reverse 1
          simpa only [e,D,cfourteen,Nat.reduceAdd,Nat.reduceDiv] using uvalue

end N76RightZero35SuffixRigidity
#print axioms N76RightZero35SuffixRigidity.aligned_shifted_zero_head_rigidity
