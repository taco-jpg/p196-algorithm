import P196.V3LateRefill.RightRefund
import P196.V3SourceConnection.Regroup

/-! Exact class-specific obstruction at phase18. The bounded-terminal outside
prefix is an explicit hypothesis. Uncorrelated continuation remains open. -/
namespace V3LateRefill.EighteenBarrier
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup V3LateRefill.RightRefund
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sourceStem : List Nat := [1,16,9,11,1,13,17,6,9]
def sourceCap : List Nat := sourceStem++[5]
def nextCap : List Nat := [11,8,7,2,3,5,12,14,15,14]
def actualPort : List Nat := [6,2,5]

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

theorem canonical_data :
    highCarry 18 sourceCap=0 ∧ exitLow 18 sourceCap=0 ∧
    capNext 18 sourceCap=nextCap ∧ capPort 18 sourceCap=actualPort ∧
    actualPort≠V 19 := by decide +kernel

theorem phase0_data (t : Nat) (ht : t%6=0) :
    highCarry t sourceCap=0 ∧ exitLow t sourceCap=0 ∧
    capNext t sourceCap=nextCap ∧ capPort t sourceCap=actualPort ∧
    actualPort≠V (t+1) := by
  have hm : t%6=18%6 := by omega
  have hv : V (t+1)=V 19 := by
    have h : (t+1)%6=19%6 := by omega
    simp only [V,h]
  rw [high_congr t 18 sourceCap hm,exit_congr t 18 sourceCap hm,
    next_congr t 18 sourceCap hm,port_congr t 18 sourceCap hm,hv]
  exact canonical_data

theorem small_terminal_low (t x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 1≤x) (hx1 : x≤4) : lowCarry t (A++[x])=0 := by
  have hc := low_le t A hA
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (x+lowCarry t A)/10=0
  omega

/-- A terminal in1..4 has actual even-prefix image ending x+4 for every bounded stem. -/
theorem small_terminal_image (t x : Nat) (A : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 1≤x) (hx1 : x≤4) :
    evenPrefix t (A++[x]) sourceStem 5=
      Recharge.leftPrefix t A x++[x+4] := by
  have hS : ∀ z ∈ sourceStem,z≤18 := by decide +kernel
  have hi : capIn t (sourceStem++[5])≤1 := by unfold capIn; omega
  have hz := norm_carry_le_one 10 (by decide) sourceStem
    (capIn t (sourceStem++[5])) hS hi
  have hf : exitLow t (sourceStem++[5])=0 := by
    simp only [exitLow,norm_append,norm_cons,norm_nil]
    omega
  have hc := low_le t A hA
  have hlen :
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[x+lowCarry t A]).length=
      ((norm 10 (U t).reverse (norm 10 A.reverse 0).2).1.headD 0::
        (norm 10 A.reverse 0).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  have hzip := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[3]) (l₂':=[x+1]) hlen
  rcases (show x=1 ∨ x=2 ∨ x=3 ∨ x=4 by omega) with rfl | rfl | rfl | rfl
  all_goals
    rcases (show lowCarry t A=0 ∨ lowCarry t A=1 by omega) with h | h
  all_goals
    change (norm 10 A (mwcU 10 (B t) (U t))).2=_ at h
    simpa [evenPrefix,hf,Recharge.leftPrefix,lowCarry,norm_append,
      norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
      List.append_assoc,h] using hzip

theorem no_dual_port_suffix (t x : Nat) (A Q : List Nat)
    (hA : ∀ z ∈ A,z≤18) (hx0 : 1≤x) (hx1 : x≤4) :
    evenPrefix t (A++[x]) sourceStem 5≠Q++dual actualPort := by
  rw [small_terminal_image t x A hA hx0 hx1]
  intro h
  have hl := congrArg (fun L : List Nat => L.reverse.headD 0) h
  have he : x+4=12 := by
    simpa [actualPort,dual,V3ComplementBuffer.Transport.flip,List.reverse_append] using hl
  omega

theorem no_absorbed_recut (t q x : Nat) (A Q : List Nat)
    (ht : t%6=0) (hA : ∀ z ∈ A,z≤18) (hx0 : 1≤x) (hx1 : x≤4) :
    word (evenPrefix t (A++[x]) sourceStem 5++dual (capNext t sourceCap))
        q (capNext t sourceCap)++capPort t sourceCap ≠
      correlated Q q (capNext t sourceCap++capPort t sourceCap) := by
  have hd := phase0_data t ht
  rw [hd.2.2.1,hd.2.2.2.1]
  intro h
  have hframe :
      (evenPrefix t (A++[x]) sourceStem 5++dual nextCap)++
          (List.replicate q 9++nextCap++actualPort) =
      ((Q++dual actualPort)++dual nextCap)++
          (List.replicate q 9++nextCap++actualPort) := by
    simpa only [correlated,word,dual,V3ComplementBuffer.Transport.flip,
      List.reverse_append,List.map_append,List.append_assoc] using h
  have hprefix :
      evenPrefix t (A++[x]) sourceStem 5++dual nextCap =
        (Q++dual actualPort)++dual nextCap := by
    simpa only [List.append_left_inj] using hframe
  have heq : evenPrefix t (A++[x]) sourceStem 5=Q++dual actualPort := by
    simpa only [List.append_left_inj] using hprefix
  exact no_dual_port_suffix t x A Q hA hx0 hx1 heq

/-- The complete original zero-trim equation fails for this target class. -/
theorem no_original_zero_trim_equation (t q x : Nat) (A Q : List Nat)
    (ht : t%6=0) (hA : ∀ z ∈ A,z≤18) (hx0 : 1≤x) (hx1 : x≤4) :
    mwNextJ 10 (B t) (U t)
        (correlated (A++[x]) (q+1) sourceCap) (V t) (C t) ≠
      U (t+1)++correlated Q q (capNext t sourceCap++capPort t sourceCap) := by
  have hP : ∀ z ∈ A++[x],z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hA z hz
    · simp at hz
      omega
  have hR : ∀ z ∈ sourceStem++[5],z≤18 := by decide +kernel
  have hp : lowCarry t (A++[x])=1-rightCarry t := by
    rw [small_terminal_low t x A hA hx0 hx1]
    simp [rightCarry,ht]
  have hraw := even_raw_correlated t q (A++[x]) sourceStem 5
    (by omega) hP hR hp
  intro h
  have heq :
      U (t+1)++
        (word (evenPrefix t (A++[x]) sourceStem 5++dual (capNext t sourceCap))
          q (capNext t sourceCap)++capPort t sourceCap) =
      U (t+1)++correlated Q q (capNext t sourceCap++capPort t sourceCap) := by
    exact hraw.symm.trans h
  apply no_absorbed_recut t q x A Q ht hA hx0 hx1
  simpa only [List.append_right_inj] using heq

#print axioms phase0_data
#print axioms small_terminal_low
#print axioms small_terminal_image
#print axioms no_dual_port_suffix
#print axioms no_absorbed_recut
#print axioms no_original_zero_trim_equation
end V3LateRefill.EighteenBarrier
