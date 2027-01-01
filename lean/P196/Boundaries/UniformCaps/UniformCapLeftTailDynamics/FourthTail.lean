import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ThirdTail
import P196.Boundaries.UniformCaps.UniformLeftTemporal.Relation
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.TripleCountermodel

/-! Four retained LEFT coefficients with an actual fifth source cell.
The complete accepted source/target words remain hypotheses.  The fifth
cell and its preceding prefix carry feed the same fourth source used by
the retained-three relation.  This is a necessary physical implication
for source free width at least five, not a converse or a cap witness. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformLeftTailTemporal
open UniformCapLeftTailTriples

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- The fourth target coefficient, for both physical high alignments and
both target crops.  The source has five explicit free coefficients; the
prefix may be empty.  In particular no artificial physical-left pad is
substituted for the fifth source coefficient. -/
theorem accepted_left_fourth_tail (f : CapFrame) (H m : Bool)
    (P Z : List Nat) (u c d n v w z x v' w' z' x' : Nat)
    (hf : Shape f) (hu : u≤18)
    (hr : ∀ a, a≤1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (leftFrame f c d (d+d))
      (P++[n,v,w,z,x,u,u]) (Z++[v',w',z',x',d+d,d+d])) :
    let beta := (n+exitCarry P f.lowIn)/10
    let k := (v+beta)/10
    let hx := (x+c)/10
    let hz := (z+hx)/10
    let hv := (w+hz)/10
    let hn := (v+hv)/10
    v' = if m then
      (w+k)%10 + (if H then (v+hv)%10 else (w+hz)%10)
    else (v+beta)%10 +
      (if H then (n+hn)%10 else (v+hv)%10) := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hnB : n≤18 := hcap.1 n (by simp)
  have hvB : v≤18 := hcap.1 v (by simp)
  have hwB : w≤18 := hcap.1 w (by simp)
  have hzB : z≤18 := hcap.1 z (by simp)
  have hxB : x≤18 := hcap.1 x (by simp)
  have hp : bounded P := by
    intro a ha
    exact hcap.1 a (List.mem_append_left _ ha)
  have ha0 := exit_bound P f.lowIn hf.lowIn hp
  have hnC : (n+exitCarry P f.lowIn)/10≤1 := by omega
  have hvC : (v+(n+exitCarry P f.lowIn)/10)/10≤1 := by omega
  have hwC : (w+(v+(n+exitCarry P f.lowIn)/10)/10)/10≤1 := by omega
  have hzC : (z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)/10≤1 := by omega
  have hxC : (x+(z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)/10)/10≤1 := by omega
  have hre := hr ((x+(z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)/10)/10) hxC
  have hlo : (digits (P++[n,v,w,z,x,u,u]) f.lowIn).reverse =
      d::((u+(x+(z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)/10)/10)%10)::
        ((x+(z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)/10)%10)::
        ((z+(w+(v+(n+exitCarry P f.lowIn)/10)/10)/10)%10)::
        ((w+(v+(n+exitCarry P f.lowIn)/10)/10)%10)::
        ((v+(n+exitCarry P f.lowIn)/10)%10)::
        ((n+exitCarry P f.lowIn)%10)::(digits P f.lowIn).reverse := by
    simp only [digits_append,digits,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,hre,hd]
  have hhi : digits (P++[n,v,w,z,x,u,u]).reverse c =
      d::d::((x+c)%10)::((z+(x+c)/10)%10)::
        ((w+(z+(x+c)/10)/10)%10)::
        ((v+(w+(z+(x+c)/10)/10)/10)%10)::
        ((n+(v+(w+(z+(x+c)/10)/10)/10)/10)%10)::
        digits P.reverse ((n+(v+(w+(z+(x+c)/10)/10)/10)/10)/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,hr c hc,hd]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  let A := if exitCarry (P++[n,v,w,z,x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hAlen : A.length=f.highLeft0.length := by
    dsimp [A]
    split
    · rfl
    · exact hf.highLeft
  have hwin : window (P++[n,v,w,z,x,u,u]) f.lowIn c [d] A
      (List.replicate f.highRight0.length d) =
      f.targetLeft ++ (Z++[v',w',z',x',d+d,d+d]) ++
        List.replicate f.targetRight.length (d+d) := by
    simpa only [frameWindow,leftFrame,ite_self] using hcap.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 7) hwin
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by
    simp only [List.length_append,digits_length,List.length_reverse,
      List.length_cons,List.length_nil,List.length_replicate,hAlen]
    have hs := hf.highSum
    omega)] at hh
  have hs := hf.highSum
  have ht := hf.targetSum
  dsimp only
  cases H <;> cases m
  · have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
    have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.2.2.1.symm
  · have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.2.1.symm

/-- Four retained source/target coefficients.  The fifth source n and its
preceding inlet are shared within this edge; the same fourth source v
also feeds ThreeTailStep.  Temporal use must share all four target cells
with the next source row.  No finite-prefix converse is asserted. -/
def FourTailStep (H m : Bool) (u n v w z x inlet v' w' z' x' : Nat) : Prop :=
  let c := u/10
  let beta := (n+inlet)/10
  let k := (v+beta)/10
  let hx := (x+c)/10
  let hz := (z+hx)/10
  let hv := (w+hz)/10
  let hn := (v+hv)/10
  n≤18 ∧ inlet≤1 ∧ v'≤18 ∧
    ThreeTailStep H m u v w z x beta w' z' x' ∧
    v' = if m then
      (w+k)%10 + (if H then (v+hv)%10 else (w+hz)%10)
    else (v+beta)%10 +
      (if H then (n+hn)%10 else (v+hv)%10)

/-- Full accepted uniform-six LEFT windows imply the coupled four-tail
relation with the actual fifth cell and actual preceding prefix exit.
Earlier tail equations are reused from their physical extraction proofs. -/
theorem accepted_four_tail_relation (f : CapFrame) (H m : Bool)
    (P Z : List Nat) (u n v w z x v' w' z' x' : Nat)
    (hf : Shape f) (hu : N76UniformCapGluing.LeftTail.Six u)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (leftFrame f (u/10) ((u+u/10)%10)
        (((u+u/10)%10)+((u+u/10)%10)))
      (P++[n,v,w,z,x,u,u])
      (Z++[v',w',z',x',((u+u/10)%10)+((u+u/10)%10),
        ((u+u/10)%10)+((u+u/10)%10)])) :
    FourTailStep H m u n v w z x (exitCarry P f.lowIn) v' w' z' x' := by
  let c := u/10
  let d := (u+c)%10
  have hu18 : u≤18 := by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hr : ∀ a, a≤1 → (u+a)/10=c := by
    intro a ha
    dsimp [c]
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hd : (u+c)%10=d := rfl
  have hnB : n≤18 := hcap.1 n (by simp)
  have hvB : v≤18 := hcap.1 v (by simp)
  have hp : bounded P := by
    intro a ha
    exact hcap.1 a (List.mem_append_left _ ha)
  have ha0 := exit_bound P f.lowIn hf.lowIn hp
  have hbeta : (n+exitCarry P f.lowIn)/10≤1 := by omega
  have hprefix1 : exitCarry (P++[n]) f.lowIn = (n+exitCarry P f.lowIn)/10 := by
    simp only [exit_append,exitCarry]
  have hprefix2 : exitCarry (P++[n,v]) f.lowIn =
      (v+(n+exitCarry P f.lowIn)/10)/10 := by
    simp only [exit_append,exitCarry]
  have htwo := accepted_two_tail_relation f H m (P++[n,v]) (Z++[v',w'])
    u w z x z' x' hf hu hH hM
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  rw [hprefix2] at htwo
  have hthree := accepted_left_third_tail f H m (P++[n]) (Z++[v'])
    u c d v w z x w' z' x' hf hu18 hr hd hH hM
    (by simpa only [c,d,List.append_assoc,List.cons_append,List.nil_append] using hcap)
  dsimp only at hthree
  rw [hprefix1] at hthree
  have hfour := accepted_left_fourth_tail f H m P Z u c d n v w z x v' w' z' x'
    hf hu18 hr hd hH hM hcap
  dsimp only at hfour
  have hw'B : w'≤18 := by
    cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hthree <;> omega
  have hv'B : v'≤18 := by
    cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hfour <;> omega
  unfold FourTailStep ThreeTailStep
  dsimp only
  exact ⟨hnB,ha0,hv'B,⟨hvB,hbeta,hw'B,htwo,hthree⟩,hfour⟩

#print axioms accepted_left_fourth_tail
#print axioms accepted_four_tail_relation
end N76UniformLeftTemporal
