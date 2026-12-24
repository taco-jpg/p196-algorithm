import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! The next-to-last coefficient supplies the spatial consistency missing
from a one-tail temporal abstraction. Existing one-tail laws belong to
UniformCapLeftTailDynamics and are not rediscovered by this theorem. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact next-to-last target coefficient, with the actual third source
cell and the actual inward carry. All four alignment/crop choices retain
the complete accepted physical window. The source prefix P is arbitrary. -/
theorem accepted_left_second_tail (f : CapFrame) (H m : Bool)
    (P Z : List Nat) (u c d w z x z' x' : Nat)
    (hf : Shape f) (hu : u≤18)
    (hr : ∀ a, a≤1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (leftFrame f c d (d+d))
      (P++[w,z,x,u,u]) (Z++[z',x',d+d,d+d])) :
    let a := (w+exitCarry P f.lowIn)/10
    let b := (z+a)/10
    z' = if m then
      (x+b)%10 + (if H then (z+(x+c)/10)%10 else (x+c)%10)
    else (z+a)%10 +
      (if H then (w+(z+(x+c)/10)/10)%10 else (z+(x+c)/10)%10) := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hw : w≤18 := hcap.1 w (by simp)
  have hz : z≤18 := hcap.1 z (by simp)
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : bounded P := by
    intro a ha
    exact hcap.1 a (List.mem_append_left _ ha)
  have hk := exit_bound P f.lowIn hf.lowIn hp
  have ha : (w+exitCarry P f.lowIn)/10≤1 := by omega
  have hb : (z+(w+exitCarry P f.lowIn)/10)/10≤1 := by omega
  have he : (x+(z+(w+exitCarry P f.lowIn)/10)/10)/10≤1 := by omega
  have hre := hr ((x+(z+(w+exitCarry P f.lowIn)/10)/10)/10) he
  have hlo : (digits (P++[w,z,x,u,u]) f.lowIn).reverse =
      d::((u+(x+(z+(w+exitCarry P f.lowIn)/10)/10)/10)%10)::
        ((x+(z+(w+exitCarry P f.lowIn)/10)/10)%10)::
        ((z+(w+exitCarry P f.lowIn)/10)%10)::
        ((w+exitCarry P f.lowIn)%10)::(digits P f.lowIn).reverse := by
    simp only [digits_append,digits,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,hre,hd]
  have hhi : digits (P++[w,z,x,u,u]).reverse c =
      d::d::((x+c)%10)::((z+(x+c)/10)%10)::
        ((w+(z+(x+c)/10)/10)%10)::
        digits P.reverse ((w+(z+(x+c)/10)/10)/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,hr c hc,hd]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  let A := if exitCarry (P++[w,z,x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hAlen : A.length=f.highLeft0.length := by
    dsimp [A]
    split
    · rfl
    · exact hf.highLeft
  have hwin : window (P++[w,z,x,u,u]) f.lowIn c [d] A
      (List.replicate f.highRight0.length d) =
      f.targetLeft ++ (Z++[z',x',d+d,d+d]) ++ List.replicate f.targetRight.length (d+d) := by
    simpa only [frameWindow,leftFrame,ite_self] using hcap.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 5) hwin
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
    exact hh.2.2.2.2.1.symm
  · have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.1.symm

#print axioms accepted_left_second_tail
end N76UniformLeftTemporal
