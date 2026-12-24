import P196.Boundaries.V3Junctions.ReturnContract.OuterPort
import P196.Boundaries.V3Junctions.ReturnContract.PrefixProjection

/-! Actual source/remainder constraints of the surviving head18 branch.
The local normalization-bound and reassociation helpers are reused verbatim
from OuterBlockPort; no new head itinerary or returning class is assumed. -/
namespace V3RefillDomain.OuterEighteen
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
open V3ReturnContract.OuterPort V3ReturnContract.PrefixProjection
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def deeperFirst (A : List Nat) : Nat := (norm 10 ((firstWhole A).drop 2).reverse 1).2
def deeperLast (A : List Nat) : Nat := (norm 10 ((finalMiddle A).drop 2).reverse 1).2

private theorem append_bound (X Y : List Nat)
    (hX : ∀ v ∈ X, v≤18) (hY : ∀ v ∈ Y, v≤18) :
    ∀ v ∈ X++Y, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hX v hv
  · exact hY v hv

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem odd_bound (t d : Nat) (X : List Nat) :
    ∀ v ∈ leftOdd t X d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) X (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) X.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem first_middle_bound (A : List Nat) : ∀ v ∈ firstMiddle A, v≤18 :=
  V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
private theorem first_whole_bound (A : List Nat) : ∀ v ∈ firstWhole A, v≤18 :=
  append_bound _ _ (first_middle_bound A) (buffer_bound 5)
private theorem q_bound (A : List Nat) : ∀ v ∈ qPrefix A, v≤18 := odd_bound _ _ _
private theorem final_middle_bound (A : List Nat) : ∀ v ∈ finalMiddle A, v≤18 :=
  append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
    (by intro v hv; exact buffer_bound 7 v (List.mem_of_mem_drop hv))

private theorem middle_reassociation (A : List Nat) :
    finalMiddle A=middle 6 (qPrefix A) := by
  have hb : ∀ v ∈ [2,5,4,6,5,2], v≤18 := by simp
  have hp : capPort 5 [2,5,4,6,5,2]=V 6 := by decide +kernel
  have hq := balanced_return_weak 4 (source A) [2,5,4,6,5,2]
    (by decide) hb hp
  change qPrefix A=balancedPrefix 4 (source A)++weak 6 at hq
  have hbal : ∀ v ∈ balancedPrefix 4 (source A), v≤18 := by
    intro v hv
    exact q_bound A v (by rw [hq]; exact List.mem_append_left _ hv)
  have hR : ∀ v ∈ [5,10,8,12,10,4,10,10]++[4], v≤18 := by simp
  have hpR : capPort 6 ([5,10,8,12,10,4,10,10]++[4])=V 7 := by decide +kernel
  have hf : exitLow 6 ([5,10,8,12,10,4,10,10]++[4])=0 := by decide +kernel
  have h := even_weak_transport 6 4 (balancedPrefix 4 (source A))
    [5,10,8,12,10,4,10,10] (by decide) hbal hR hpR
  rw [← hq] at h
  have hv : (buffer 6).headD 0=14 := by decide +kernel
  simpa only [finalMiddle,evenPrefix,hf,Nat.sub_zero,Nat.reduceSub,
    middle,V3NeutralChannel.Recharge.leftPrefix,hv,Nat.reduceDiv] using h.symm

private theorem prefix_two (t x y w : Nat) (D : List Nat) (ht : t%2=0) :
    (V3NeutralChannel.Recharge.leftPrefix t (x::y::D) w).take 2=
      pairImage t x y (norm 10 D.reverse (w/10)).2 := by
  simp [V3NeutralChannel.Recharge.leftPrefix,pairImage,pairExit,ht,
    List.reverse_cons,norm_append,norm_cons,norm_nil]

private theorem odd_two (t x y d : Nat) (D T : List Nat) (ht : t%2=1) :
    (leftOdd t (x::y::D) d++T).take 2=
      pairImage t x y (norm 10 D.reverse d).2 := by
  have hn : ¬t%2=0 := by omega
  simp [leftOdd,pairImage,pairExit,hn,List.reverse_cons,norm_append,norm_cons,norm_nil]

private theorem first_shape (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    ∃ m D, firstMiddle A=3::m::D ∧ m≤12 ∧
      (m=10 → A=[] ∨ A.headD 0=8 ∨ A.headD 0=17) := by
  cases A with
  | nil =>
    refine ⟨10,[],?_,by decide,?_⟩
    · decide +kernel
    · intro _; exact Or.inl rfl
  | cons y E =>
    have hy := hA y (by simp)
    have hEr : ∀ v ∈ E.reverse, v≤18 := by
      intro v hv
      exact hA v (by simp [List.mem_reverse.mp hv])
    have he := norm_carry_le_one 10 (by decide) E.reverse 0 hEr (by decide)
    let e := (norm 10 E.reverse 0).2
    let m := y%10+2+(y+e)/10
    have he1 : e≤1 := he
    have hq : (y+e)/10≤1 := by omega
    have hq0 : (2+(y+e)/10)/10=0 := by omega
    have hm2 : (2+(y+e)/10)%10=2+(y+e)/10 := by omega
    have hb : (buffer 4).headD 0=8 := by decide +kernel
    have hu : mwcU 10 (B 4) (U 4)=0 := by decide +kernel
    have hh : (norm 10 (U 4).reverse 0).1.headD 0=1 := by decide +kernel
    have hp := prefix_two 4 2 y ((buffer 4).headD 0) E (by decide)
    have hp' : (firstMiddle (y::E)).take 2=[3,m] := by
      simpa only [firstMiddle,source,middle,pairImage,pairExit,hb,Nat.reduceDiv,
        Nat.reduceMod,if_true,hu,Nat.add_zero,hq0,hm2,hh,e,m,Nat.reduceAdd,
        Nat.add_assoc] using hp
    have hf : firstMiddle (y::E)=3::m::(firstMiddle (y::E)).drop 2 := by
      simpa only [hp',List.cons_append,List.nil_append] using
        (List.take_append_drop 2 (firstMiddle (y::E))).symm
    refine ⟨m,(firstMiddle (y::E)).drop 2,hf,?_,?_⟩
    · dsimp [m]; omega
    · intro hm
      have hm' : y%10+2+(y+e)/10=10 := hm
      have hc : y=8 ∨ y=17 := by
        by_cases hy8 : y≤8
        · have hdiv : (y+e)/10=0 := by omega
          have hmod : y%10=y := by omega
          rw [hdiv,hmod] at hm'
          omega
        · by_cases hy9 : y=9
          · subst y
            omega
          · have hdiv : (y+e)/10=1 := by omega
            have hmod : y%10=y-10 := by omega
            rw [hdiv,hmod] at hm'
            omega
      simpa using hc

private theorem q_shape (A D : List Nat) (m : Nat)
    (hM : firstMiddle A=3::m::D) (hd : firstCarry A=1) :
    qPrefix A=8::(m%10+(m+deeperFirst A)%10)::(qPrefix A).drop 2 ∧
      (m+deeperFirst A)/10=1 ∧ deeperFirst A≤1 := by
  have hDB : ∀ v ∈ (D++buffer 5).reverse, v≤18 := by
    intro v hv
    have hv' : v ∈ firstWhole A := by
      simp only [firstWhole,hM,List.cons_append]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hv))
    exact first_whole_bound A v hv'
  have he : deeperFirst A=(norm 10 (D++buffer 5).reverse 1).2 := by
    simp only [deeperFirst,firstWhole,hM,List.cons_append,List.drop_succ_cons,List.drop_zero]
  have he1 : deeperFirst A≤1 := by
    rw [he]
    exact norm_carry_le_one 10 (by decide) _ 1 hDB (by decide)
  have hd' : (m+deeperFirst A)/10=1 := by
    simpa only [firstCarry,firstWhole,hM,List.cons_append,List.tail_cons,
      List.reverse_cons,norm_append,norm_cons,norm_nil,←he] using hd
  have hp := odd_two 5 3 m 1 (D++buffer 5) [] (by decide)
  have hu : mwcU 10 (B 5) (U 5)=1 := by decide +kernel
  have hp' : (qPrefix A).take 2=[8,m%10+(m+deeperFirst A)%10] := by
    change (leftOdd 5 (firstMiddle A++buffer 5) 1).take 2=_
    rw [hM]
    simpa only [List.append_nil,List.cons_append,pairImage,pairExit,Nat.reduceMod,
      if_false,hu,←he,hd',Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero] using hp
  refine ⟨?_,hd',he1⟩
  simpa only [hp',List.cons_append,List.nil_append] using
    (List.take_append_drop 2 (qPrefix A)).symm

private theorem final_shape (A D : List Nat) (z : Nat)
    (hQ : qPrefix A=8::z::D) :
    ∃ w, finalMiddle A=9::w::(finalMiddle A).drop 2 ∧
      w=z%10+(8+(z+(norm 10 D.reverse 1).2)/10)%10 ∧
      (norm 10 D.reverse 1).2≤1 ∧ deeperLast A≤1 := by
  have hz : z≤18 := q_bound A z (by rw [hQ]; simp)
  have hD : ∀ v ∈ D.reverse, v≤18 := by
    intro v hv
    exact q_bound A v (by rw [hQ]; simp [List.mem_reverse.mp hv])
  have he := norm_carry_le_one 10 (by decide) D.reverse 1 hD (by decide)
  have hq : (z+(norm 10 D.reverse 1).2)/10≤1 := by omega
  have hq0 : (8+(z+(norm 10 D.reverse 1).2)/10)/10=0 := by omega
  have hb : (buffer 6).headD 0=14 := by decide +kernel
  have hu : mwcU 10 (B 6) (U 6)=0 := by decide +kernel
  have hh : (norm 10 (U 6).reverse 0).1.headD 0=1 := by decide +kernel
  let w := z%10+(8+(z+(norm 10 D.reverse 1).2)/10)%10
  have hp := prefix_two 6 8 z ((buffer 6).headD 0) D (by decide)
  have hp' : (finalMiddle A).take 2=[9,w] := by
    rw [middle_reassociation,hQ]
    simpa only [middle,pairImage,pairExit,hb,Nat.reduceDiv,Nat.reduceMod,if_true,
      hu,Nat.add_zero,hq0,hh,Nat.reduceAdd,w] using hp
  have hf : finalMiddle A=9::w::(finalMiddle A).drop 2 := by
    simpa only [hp',List.cons_append,List.nil_append] using
      (List.take_append_drop 2 (finalMiddle A)).symm
  refine ⟨w,hf,rfl,he,?_⟩
  apply norm_carry_le_one 10 (by decide) _ 1 _ (by decide)
  intro v hv
  exact final_middle_bound A v (List.mem_of_mem_drop (List.mem_reverse.mp hv))

private theorem branch_arithmetic (m e h k w : Nat)
    (hm : m≤12) (he : e≤1) (hh : h≤1) (hk : k≤1)
    (hd : (m+e)/10=1)
    (hw : w=(m%10+(m+e)%10)%10+
      (8+(m%10+(m+e)%10+h)/10)%10)
    (hf : (w+k)/10=0) : m=10 ∧ w=8+e ∧ e+k≤1 := by
  have hm' : m=9 ∨ m=10 ∨ m=11 ∨ m=12 := by omega
  rcases hm' with rfl | rfl | rfl | rfl <;> omega

private theorem eighteen_data (A : List Nat) (hA : ∀ v ∈ A, v≤18)
    (hp : secondPort A) (hhead : (finishPrefix A).headD 0=18) :
    (A=[] ∨ A.headD 0=8 ∨ A.headD 0=17) ∧
      deeperFirst A+deeperLast A≤1 ∧
      (qPrefix A).take 2=[8,deeperFirst A] ∧
      (finalMiddle A).take 2=[9,8+deeperFirst A] ∧
      (finishPrefix A).take 2=[18,16+2*deeperFirst A+deeperLast A] := by
  have hc := (block_second_port_iff A hA).mp hp
  have hh := finish_head_of_ports A hA hp
  have hd : firstCarry A=1 ∧ secondCarry A=0 := by omega
  obtain ⟨m,D,hM,hm,hs⟩ := first_shape A hA
  obtain ⟨hQ,hd0,he⟩ := q_shape A D m hM hd.1
  obtain ⟨w,hN,hw,hq,hk⟩ := final_shape A ((qPrefix A).drop 2)
    (m%10+(m+deeperFirst A)%10) hQ
  have hk' : deeperLast A=(norm 10 ((finalMiddle A).drop 2).reverse 1).2 := rfl
  have hf : (w+deeperLast A)/10=0 := by
    have hzero := hd.2
    change (norm 10 (finalMiddle A).tail.reverse 1).2=0 at hzero
    rw [hN] at hzero
    simpa only [List.tail_cons,List.reverse_cons,norm_append,norm_cons,norm_nil,←hk'] using hzero
  obtain ⟨hm10,hw',hopp⟩ := branch_arithmetic m (deeperFirst A)
    (norm 10 ((qPrefix A).drop 2).reverse 1).2 (deeperLast A) w hm he hq hk hd0 hw hf
  have hzm : m%10+(m+deeperFirst A)%10=deeperFirst A := by omega
  have hqTake : (qPrefix A).take 2=[8,deeperFirst A] := by
    rw [hQ]
    simp only [List.take_succ_cons,List.take_zero,hzm]
  have hnTake : (finalMiddle A).take 2=[9,8+deeperFirst A] := by
    rw [hN]
    simp only [List.take_succ_cons,List.take_zero,hw']
  refine ⟨hs hm10,hopp,hqTake,hnTake,?_⟩
  have ho := odd_two 7 9 w 1 ((finalMiddle A).drop 2) (buffer 8) (by decide)
  have hu : mwcU 10 (B 7) (U 7)=0 := by decide +kernel
  have hm0 : w%10=w := by omega
  have hmk : (w+deeperLast A)%10=w+deeperLast A := by omega
  change (leftOdd 7 (finalMiddle A) 1++buffer 8).take 2=_
  rw [hN]
  have hO : (leftOdd 7 (9::w::(finalMiddle A).drop 2) 1++buffer 8).take 2=
      [18,w+(w+deeperLast A)] := by
    simpa [pairImage,pairExit,hu,←hk',hf,hm0,hmk,Nat.add_assoc] using ho
  have heq : w+(w+deeperLast A)=16+2*deeperFirst A+deeperLast A := by omega
  simpa only [heq] using hO

/-- A returned18 is not an independent head choice: the actual earlier
source has either no second coefficient or second coefficient8/17. -/
theorem eighteen_source_constraint (A : List Nat) (hA : ∀ v ∈ A, v≤18)
    (hp : secondPort A) (hhead : (finishPrefix A).headD 0=18) :
    A=[] ∨ A.headD 0=8 ∨ A.headD 0=17 :=
  (eighteen_data A hA hp hhead).1

/-- The next two coefficients are forced by the same computed remainders.
In particular the returned second coefficient belongs to16/17/18; none
of these actual deep exits is an independently assigned temporal bit. -/
theorem eighteen_actual_remainders (A : List Nat) (hA : ∀ v ∈ A, v≤18)
    (hp : secondPort A) (hhead : (finishPrefix A).headD 0=18) :
    deeperFirst A+deeperLast A≤1 ∧
      (qPrefix A).take 2=[8,deeperFirst A] ∧
      (finalMiddle A).take 2=[9,8+deeperFirst A] ∧
      (finishPrefix A).take 2=[18,16+2*deeperFirst A+deeperLast A] :=
  (eighteen_data A hA hp hhead).2

#print axioms eighteen_source_constraint
#print axioms eighteen_actual_remainders
end V3RefillDomain.OuterEighteen
