import P196.Boundaries.UniformCaps.UniformLeftTemporal.SecondTail

/-! The third target-cap coefficient retains one more actual source cell.
This extends the accepted-window extraction pattern of SecondTail without
reproving its next-to-last coefficient theorem. Source cap width at least
four is explicit in the displayed suffix; the prefix remains arbitrary. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact third-from-last target coefficient for all four alignment/crop
choices. The fourth source cell determines the inward carry of the third
source cell, using the exit of the actual preceding prefix. -/
theorem accepted_left_third_tail (f : CapFrame) (H m : Bool)
    (P Z : List Nat) (u c d v w z x w' z' x' : Nat)
    (hf : Shape f) (hu : u≤18)
    (hr : ∀ a, a≤1 → (u+a)/10=c) (hd : (u+c)%10=d)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (leftFrame f c d (d+d))
      (P++[v,w,z,x,u,u]) (Z++[w',z',x',d+d,d+d])) :
    let k := (v+exitCarry P f.lowIn)/10
    let a := (w+k)/10
    let hx := (x+c)/10
    let hz := (z+hx)/10
    w' = if m then
      (z+a)%10 + (if H then (w+hz)%10 else (z+hx)%10)
    else (w+k)%10 +
      (if H then (v+(w+hz)/10)%10 else (w+hz)%10) := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hv : v≤18 := hcap.1 v (by simp)
  have hw : w≤18 := hcap.1 w (by simp)
  have hz : z≤18 := hcap.1 z (by simp)
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : bounded P := by
    intro a ha
    exact hcap.1 a (List.mem_append_left _ ha)
  have hk0 := exit_bound P f.lowIn hf.lowIn hp
  have hk : (v+exitCarry P f.lowIn)/10≤1 := by omega
  have ha : (w+(v+exitCarry P f.lowIn)/10)/10≤1 := by omega
  have hb : (z+(w+(v+exitCarry P f.lowIn)/10)/10)/10≤1 := by omega
  have he : (x+(z+(w+(v+exitCarry P f.lowIn)/10)/10)/10)/10≤1 := by omega
  have hre := hr ((x+(z+(w+(v+exitCarry P f.lowIn)/10)/10)/10)/10) he
  have hlo : (digits (P++[v,w,z,x,u,u]) f.lowIn).reverse =
      d::((u+(x+(z+(w+(v+exitCarry P f.lowIn)/10)/10)/10)/10)%10)::
        ((x+(z+(w+(v+exitCarry P f.lowIn)/10)/10)/10)%10)::
        ((z+(w+(v+exitCarry P f.lowIn)/10)/10)%10)::
        ((w+(v+exitCarry P f.lowIn)/10)%10)::
        ((v+exitCarry P f.lowIn)%10)::(digits P f.lowIn).reverse := by
    simp only [digits_append,digits,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,hre,hd]
  have hhi : digits (P++[v,w,z,x,u,u]).reverse c =
      d::d::((x+c)%10)::((z+(x+c)/10)%10)::
        ((w+(z+(x+c)/10)/10)%10)::
        ((v+(w+(z+(x+c)/10)/10)/10)%10)::
        digits P.reverse ((v+(w+(z+(x+c)/10)/10)/10)/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,hr c hc,hd]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  let A := if exitCarry (P++[v,w,z,x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hAlen : A.length=f.highLeft0.length := by
    dsimp [A]
    split
    · rfl
    · exact hf.highLeft
  have hwin : window (P++[v,w,z,x,u,u]) f.lowIn c [d] A
      (List.replicate f.highRight0.length d) =
      f.targetLeft ++ (Z++[w',z',x',d+d,d+d]) ++
        List.replicate f.targetRight.length (d+d) := by
    simpa only [frameWindow,leftFrame,ite_self] using hcap.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 6) hwin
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
    exact hh.2.2.2.2.2.1.symm
  · have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.2.1.symm
  · have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
    have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,hlo,hhi,
      hR,hT,List.reverse_replicate,List.replicate_succ,List.replicate_zero,
      List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,List.cons.injEq] at hh
    exact hh.2.2.2.2.1.symm

#print axioms accepted_left_third_tail
end N76UniformLeftTemporal
