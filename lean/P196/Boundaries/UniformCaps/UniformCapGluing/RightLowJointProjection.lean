import P196.Boundaries.UniformCaps.UniformCapGluing.RightLowPairProjection

/-! Joint adjacent low-frame support. Both target coefficients use the
same two actual exterior carries. The padded adapter retains the moving
j=0 collar case. No local realizability or cap existence is asserted. -/
namespace N76RightLowJointProjection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence N76RightLowPairProjection
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def lowJointValue (a q lo hi : Nat) : Nat × Nat :=
  ((a+lo)%10+(a+(q+hi)/10)%10,lowPairValue a q lo hi)

def lowJointOutputs (a q : Nat) : List (Nat × Nat) :=
  [lowJointValue a q 0 0,lowJointValue a q 0 1,
   lowJointValue a q 1 0,lowJointValue a q 1 1]

def LowJointAllowed (a q y z : Nat) : Prop := (y,z)∈lowJointOutputs a q

instance (a q y z : Nat) : Decidable (LowJointAllowed a q y z) := by
  unfold LowJointAllowed
  infer_instance

def rightPaddedTarget (R : Nat → List Nat) (rotation : Nat) (t : Fin 228) : List Nat :=
  [sixValue rotation (nextPhase t).val,sixValue rotation (nextPhase t).val]++R (nextPhase t)

theorem physical_low_joint_projection
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    LowJointAllowed a q (coeff Z n) (coeff Z (n+1)) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (List.mem_reverse.mp hx))))
  have hlo := exit_bound P l hl hP
  have hhi := exit_bound T.reverse f.highIn hh hT
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v f.targetLeft.length n
    hH rfl hn hz hcap
  have hr : exitCarry (q::T).reverse f.highIn =
      (q+exitCarry T.reverse f.highIn)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  rw [hr] at hu
  have hlo' : exitCarry P l=0 ∨ exitCarry P l=1 := by omega
  have hhi' : exitCarry T.reverse f.highIn=0 ∨
      exitCarry T.reverse f.highIn=1 := by omega
  rcases hlo' with hlo'|hlo' <;> rcases hhi' with hhi'|hhi' <;>
    simp only [hlo',hhi'] at hu hv <;>
    simp [LowJointAllowed,lowJointOutputs,lowJointValue,lowPairValue,←hu,←hv]

private theorem split_two (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hj : j<W.length := by omega
  have hj1 : j+1<W.length := by omega
  have hd0 := List.drop_eq_getElem_cons hj
  have hd1 := List.drop_eq_getElem_cons hj1
  have h0 : coeff W j=W[j] := by simp only [coeff,hd0,List.headD_cons]
  have h1 : coeff W (j+1)=W[j+1] := by simp only [coeff,hd1,List.headD_cons]
  refine ⟨W.take j,W.drop (j+2),?_,List.length_take_of_le (by omega)⟩
  calc
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::W.drop (j+2) := by
      rw [hd0,hd1,h0,h1]

/-- Full original228 low transition, including the moving j=0 boundary. -/
theorem right228_low_joint_padded
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) :
    LowJointAllowed (coeff (R t) j) (coeff (R t) (j+1))
      (coeff (rightPaddedTarget R rotation t) (if Six.moving t then j+1 else j+2))
      (coeff (rightPaddedTarget R rotation t) (if Six.moving t then j+2 else j+3)) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_two (R t) j (hw t)
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=0 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm := (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hA] at edge
  have hPc : ([u,u]++P).length=j+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+2) := by omega
      have hz : j+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_joint_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [rightPaddedTarget,hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+1) := by omega
      have hz : j+1+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_joint_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+1)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [rightPaddedTarget,hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

/-- Two free target cells, with no restriction on either source value. -/
theorem right228_low_joint_projection
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length) :
    LowJointAllowed (coeff (R t) (j+1)) (coeff (R t) (j+2))
      (coeff (R (nextPhase t)) (if Six.moving t then j else j+1))
      (coeff (R (nextPhase t)) (if Six.moving t then j+1 else j+2)) := by
  have he := right228_low_joint_padded R rotation h t (j+1) hH
    (by intro p; have hh := hw p; omega)
  cases hm : Six.moving t with
  | false =>
      simpa only [rightPaddedTarget,hm,Bool.false_eq_true,if_false,coeff,
        List.cons_append,List.nil_append,List.drop_succ_cons] using he
  | true =>
      simpa only [rightPaddedTarget,hm,if_true,coeff,
        List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_low_joint_projection
#print axioms right228_low_joint_padded
#print axioms right228_low_joint_projection
end N76RightLowJointProjection
