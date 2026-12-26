import P196.NeutralNineCap.EightBulkCanonicalMovingStencil
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! The canonical outer anchor cannot supply a uniform six-clock cell at
phase one of a SAME complete positive 304*k physical right-cap return.
The proof uses the actual edges 1 -> 2 -> 3. Both crops are zero and the
complete row lengths agree, so the last source and target indices align.
The odd terminal forces the actual forward exit to zero; the accepted
next-even terminal and scalar fiber restrict the last phase-one cell.

This is an obstruction to this boundary-anchored uniform-cell supplier.
It neither excludes a physical return nor rules out shifted interior
windows. No temporal return is used as a spatial closing hypothesis.
SOURCE ONLY: this new module has not been compiled.
-/
namespace NeutralNineCap.EightBulkOuterUniformObstruction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkCanonicalMovingStencil
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingOuterZipTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEvenTerminalBoundary
    `NeutralNineCap.EightBulkEvenTerminalBoundary.zip_prefix_terminal))

macro "existingOuterAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

private theorem split_last (Q : List Nat) (hQ : 0<Q.length) :
    ∃ P : List Nat, ∃ d : Nat, Q=P++[d] := by
  cases hr : Q.reverse with
  | nil =>
    have hn : Q=[] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    have hz : Q.length=0 := congrArg List.length hn
    omega
  | cons d P =>
    refine ⟨P.reverse,d,?_⟩
    have hh := congrArg List.reverse hr
    simpa only [List.reverse_reverse,List.reverse_cons] using hh

private theorem last_cell (P : List Nat) (d : Nat) :
    cell (P++[d]) P.length=d := by
  have hh := existingOuterAppendGet P [d] 0
  simpa only [cell,Nat.add_zero] using hh

private theorem last_reverse (P : List Nat) (d : Nat) :
    (P++[d]).reverse.headD 0=d := by
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append] using
    (rfl : (d::P.reverse).headD 0=d)

private theorem prefix_bounded (P : List Nat) (d : Nat)
    (h : bounded (P++[d])) : bounded P := by
  intro x hx
  exact h x (List.mem_append.mpr (Or.inl hx))

private theorem last_bounded (P : List Nat) (d : Nat)
    (h : bounded (P++[d])) : d≤18 := by
  exact h d (List.mem_append.mpr (Or.inr List.mem_cons_self))

/-- This is the raw terminal at source.length, outside the range of the
accepted interior-column theorem. It uses the full window equality. -/
private theorem phase_one_exit_zero (Q Z : List Nat)
    (h : Accept (rightFrameAt 1) Q Z) (hlen : Q.length=Z.length) :
    exitCarry Q 0=0 := by
  have he : exitCarry Q 0≤1 := exit_bound Q 0 (by omega) h.1
  have hpad : (if exitCarry Q 0=0 then [5] else [6])=
      [5+exitCarry Q 0] := by
    have hb : exitCarry Q 0=0 ∨ exitCarry Q 0=1 := by omega
    rcases hb with hb | hb <;> simp only [hb] <;> rfl
  have hf : tableFrame (1%76)=f1 := frame1_eq
  have hli : lowIn 1=0 := rfl
  have hwin : frameWindow (rightFrameAt 1) Q=
      window Q 0 0 [5+exitCarry Q 0] [] [5] := by
    change window Q (lowIn 1) (tableFrame (1%76)).highIn
      (if exitCarry Q (lowIn 1)=0 then
        (tableFrame (1%76)).lowHead0 else (tableFrame (1%76)).lowHead1)
      (if exitCarry Q.reverse (tableFrame (1%76)).highIn=0 then
        List.replicate (tableFrame (1%76)).highLeft0.length (highA 1)
       else List.replicate (tableFrame (1%76)).highLeft0.length (highA 1))
      (if exitCarry Q (lowIn 1)=0 then
        (tableFrame (1%76)).highRight0 else (tableFrame (1%76)).highRight1)=_
    rw [hli,hf]
    change window Q 0 0 (if exitCarry Q 0=0 then [5] else [6])
      (if exitCarry Q.reverse 0=0 then [] else [])
      (if exitCarry Q 0=0 then [5] else [5])=_
    simp only [ite_self,hpad]
  have hout : window Q 0 0 [5+exitCarry Q 0] [] [5]=Z++[10] := by
    have hh := h.2.2.1
    change frameWindow (rightFrameAt 1) Q=
      List.replicate (tableFrame (1%76)).targetLeft.length (vPrev 1)++
        Z++(tableFrame (1%76)).targetRight at hh
    rw [hf] at hh
    change frameWindow (rightFrameAt 1) Q=Z++[10] at hh
    rw [hwin] at hh
    exact hh
  have hdigits : (digits Q 0).length=(digits Q.reverse 0).reverse.length := by
    simp only [digits_length,List.length_reverse]
  have hz := existingOuterZipTerminal (digits Q 0)
    (digits Q.reverse 0).reverse (5+exitCarry Q 0) 5 [] [] hdigits
  change ((window Q 0 0 [5+exitCarry Q 0] [] [5]).drop
    (digits Q 0).length).headD 0=(5+exitCarry Q 0)+5 at hz
  simp only [digits_length] at hz
  rw [hout,hlen,List.drop_left] at hz
  change 10=(5+exitCarry Q 0)+5 at hz
  omega

/-- The complete source and target lengths, not an independently chosen
last-cell observation, align the odd interior column with the next actual
even terminal. Both prefix carries below scan the same source rows. -/
private theorem phase_one_last_pair (R1 R2 R3 : List Nat)
    (hR : 0<R1.length) (h12len : R1.length=R2.length)
    (h23len : R2.length=R3.length)
    (h12 : Accept (rightFrameAt 1) (word 1++R1) (word 2++R2))
    (h23 : Accept (rightFrameAt 2) (word 2++R2) (word 3++R3)) :
    (word 1++R1).reverse.headD 0=0 ∨
      (word 1++R1).reverse.headD 0=5 := by
  let Q := word 1++R1
  let Z := word 2++R2
  let T := word 3++R3
  have hw1 : (word 1).length=8 := (existingMovingPorts 1).1
  have hw2 : (word 2).length=8 := (existingMovingPorts 2).1
  have hw3 : (word 3).length=8 := (existingMovingPorts 3).1
  have hQL : Q.length=8+R1.length := by
    simp only [Q,List.length_append,hw1]
  have hZL : Z.length=8+R2.length := by
    simp only [Z,List.length_append,hw2]
  have hTL : T.length=8+R3.length := by
    simp only [T,List.length_append,hw3]
  have hQZ : Q.length=Z.length := by omega
  have hZT : Z.length=T.length := by omega
  obtain ⟨P,d,hQ⟩ := split_last Q (by omega)
  obtain ⟨S,x,hZ⟩ := split_last Z (by omega)
  have hQP : Q.length=P.length+1 := by
    simp only [hQ,List.length_append,List.length_cons,List.length_nil]
  have hZS : Z.length=S.length+1 := by
    simp only [hZ,List.length_append,List.length_cons,List.length_nil]
  have hPS : P.length=S.length := by omega
  have hPpos : 0<P.length := by omega
  have hbQ : bounded (P++[d]) := by simpa only [←hQ] using h12.1
  have hbZ : bounded (S++[x]) := by simpa only [←hZ] using h23.1
  have hd : d≤18 := last_bounded P d hbQ
  have hx : x≤18 := last_bounded S x hbZ
  let c := exitCarry P 0
  let e := exitCarry S 1
  have hc : c≤1 := exit_bound P 0 (by omega) (prefix_bounded P d hbQ)
  have he : e≤1 := exit_bound S 1 (by omega) (prefix_bounded S x hbZ)
  have hfields : (rightFrameAt 1).lowIn=0 ∧
      (rightFrameAt 1).highIn=0 ∧ (rightFrameAt 1).targetLeft.length=0 := by
    exact ⟨rfl,rfl,rfl⟩
  have hcellQ : cell Q P.length=d := by
    rw [hQ]
    exact last_cell P d
  have hcellZ : Z.getD P.length 0=x := by
    rw [hPS,hZ]
    exact last_cell S x
  have hlow : lowAt Q 0 P.length=c := by
    change exitCarry (Q.take P.length) 0=exitCarry P 0
    rw [hQ,List.take_left]
  have hlastIndex : P.length+1=Q.length := hQP.symm
  have hhigh : highAt Q 0 (P.length+1)=0 := by
    simp only [highAt,hlastIndex,List.drop_length,List.reverse_nil,exitCarry]
  have hcol := right_cap_interior_step 1 P.length Q Z h12 hPpos
    (by omega) (by rw [hfields.2.2]; omega)
    (by rw [hfields.2.2]; omega)
  have hodd : ¬1%2=0 := by decide
  simp only [hfields.1,hfields.2.1,hfields.2.2,Nat.sub_zero,
    hodd,ite_false,hcellQ,hlow,hhigh,Nat.add_zero,hcellZ] at hcol
  have hzero : exitCarry Q 0=0 := phase_one_exit_zero Q Z h12 hQZ
  have hQexit : exitCarry Q 0=(d+c)/10 := by
    simp only [hQ,exit_append,exitCarry,c]
  have hdc : d+c<10 := by omega
  have hdmod : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hdcmod : (d+c)%10=d+c := Nat.mod_eq_of_lt hdc
  have hlinear : x=d+c+d := by
    simpa only [hdmod,hdcmod] using hcol
  have hterminal : 2=exitCarry Z 1+(Z.reverse.headD 0+1)%10 := by
    have ht := even_edge_last_output 2 R2 T (by omega) h23
      (by change (tableFrame 2).targetLeft.length=0
          rw [frame2_eq] <;> rfl)
      (by change (tableFrame 2).highLeft0.length=1
          rw [frame2_eq] <;> rfl)
      hZT
    change (tableFrame 2).targetRight.headD 0=
      (tableFrame 2).lowHead0.headD 0+exitCarry Z (lowIn 2)+
        (Z.reverse.headD 0+(tableFrame 2).highIn)%10 at ht
    rw [frame2_eq] at ht
    change 2=0+exitCarry Z 1+(Z.reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add] using ht
  have hZexit : exitCarry Z 1=(x+e)/10 := by
    simp only [hZ,exit_append,exitCarry,e]
  have hlastZ : Z.reverse.headD 0=x := by
    rw [hZ]
    exact last_reverse S x
  rw [hZexit,hlastZ] at hterminal
  have hfiber := (terminal_fiber 2 1 x e (by omega) hx he hterminal).2
  change x=1 ∨ x=10 at hfiber
  have hdlast : d=0 ∨ d=5 := by omega
  change Q.reverse.headD 0=0 ∨ Q.reverse.headD 0=5
  simpa only [hQ,last_reverse] using hdlast

private theorem six_ne_zero_five (rotation : Nat) :
    sixValue rotation 1≠0 ∧ sixValue rotation 1≠5 := by
  have hb : (1+rotation)%6<6 := Nat.mod_lt _ (by omega)
  have hc : (1+rotation)%6=0 ∨ (1+rotation)%6=1 ∨
      (1+rotation)%6=2 ∨ (1+rotation)%6=3 ∨
      (1+rotation)%6=4 ∨ (1+rotation)%6=5 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc <;>
    simp [sixValue,sixCycle,hc]

/-- A nonempty SAME complete physical return cannot make the phase-one
canonical outer anchor any rotation of the six-clock uniform cell.
All prefix and terminal carries come from the actual two consecutive
edges. This excludes only the boundary-anchored supplier: it says
nothing about the existence of suitably shifted interior windows. -/
theorem returning_phase_one_outer_buffer_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hR : 0<(R 0).length) :
    rightAnchor R 0 1=(fullRow k R 1).length-1 ∧
    (cell (fullRow k R 1) (rightAnchor R 0 1)=0 ∨
      cell (fullRow k R 1) (rightAnchor R 0 1)=5) ∧
    (∀ rotation, cell (fullRow k R 1) (rightAnchor R 0 1)≠sixValue rotation 1) := by
  have hr1 := existingMovingWidth k R hk h 1
  have hr2 := existingMovingWidth k R hk h 2
  have hr3 := existingMovingWidth k R hk h 3
  have hedge1 := existingLocalColumnEdge k R hk h 1
  have hedge2 := existingLocalColumnEdge k R hk h 2
  have hd := phase_one_last_pair
    (periodicRow (304*k) R 1) (periodicRow (304*k) R 2)
    (periodicRow (304*k) R 3) (by omega) (by omega) (by omega)
    hedge1 hedge2
  change (fullRow k R 1).reverse.headD 0=0 ∨
    (fullRow k R 1).reverse.headD 0=5 at hd
  have hw : (word 1).length=8 := (existingMovingPorts 1).1
  have hlen : (fullRow k R 1).length=8+(R 0).length := by
    simp only [fullRow,List.length_append,hw,hr1]
  have hc0 : (rightFrameAt 0).targetLeft.length=0 := rfl
  have hcrop : cumulativeCrop 0 1=0 := by
    simpa only [cumulativeCrop,Nat.zero_add] using hc0
  have hanchor : rightAnchor R 0 1=(fullRow k R 1).length-1 := by
    simp only [rightAnchor,hcrop,Nat.sub_zero,hlen]
  obtain ⟨P,d,hQ⟩ := split_last (fullRow k R 1) (by omega)
  have hindex : (fullRow k R 1).length-1=P.length := by
    simp only [hQ,List.length_append,List.length_cons,List.length_nil] <;> omega
  have hcell : cell (fullRow k R 1) ((fullRow k R 1).length-1)=
      (fullRow k R 1).reverse.headD 0 := by
    rw [hindex,hQ,last_reverse]
    exact last_cell P d
  have ha : cell (fullRow k R 1) (rightAnchor R 0 1)=0 ∨
      cell (fullRow k R 1) (rightAnchor R 0 1)=5 := by
    rw [hanchor,hcell]
    exact hd
  refine ⟨hanchor,ha,?_⟩
  intro rotation
  have hn := six_ne_zero_five rotation
  rcases ha with ha | ha
  · rw [ha]
    exact Ne.symm hn.1
  · rw [ha]
    exact Ne.symm hn.2

#print axioms returning_phase_one_outer_buffer_obstruction
end NeutralNineCap.EightBulkOuterUniformObstruction
