import P196.Boundaries.V3Junctions.PostRefillContinuation.PhaseOne

/-! Actual last-two compatibility of the following phase1 core.
The scalar reductions retain the normalization carries at every stage. -/
namespace V3PostRefillContinuation.PhaseOneReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillSources
open V3RefillCompatibility.PostRefill
open V3PostRefillContinuation.Core
open V3PostRefillContinuation.PhaseOne
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem tail_values (u d c w p y : Nat)
    (hu : u≤1) (hd : d≤1) (hc : c≤1)
    (hw : w=(9+u+d)/10) (hp : p=(9+u+d)%10+(9+u)%10)
    (hy : y=2+w+(p+c)/10+(p+1)%10) :
    (u=1 ∧ d=1 ∧ y=5) ∨ y≤4 ∨ y=12 := by
  by_cases hu0 : u=0
  · by_cases hd0 : d=0
    · have hw0 : w=0 := by simpa [hu0,hd0] using hw
      have hp18 : p=18 := by simpa [hu0,hd0] using hp
      right; right; omega
    · have hd1 : d=1 := by omega
      have hw1 : w=1 := by simpa [hu0,hd1] using hw
      have hp9 : p=9 := by simpa [hu0,hd1] using hp
      right; left; omega
  · have hu1 : u=1 := by omega
    by_cases hd0 : d=0
    · have hw1 : w=1 := by simpa [hu1,hd0] using hw
      have hp0 : p=0 := by simpa [hu1,hd0] using hp
      right; left; omega
    · have hd1 : d=1 := by omega
      have hw1 : w=1 := by simpa [hu1,hd1] using hw
      have hp1 : p=1 := by simpa [hu1,hd1] using hp
      left; refine ⟨hu1,hd1,?_⟩; omega

private theorem output_tail (x y z : Nat) (hx : x≤18) (hz : z≤1)
    (h : (y+(x+z)/10)%10+y%10=10) : ¬(y≤4 ∨ y=12) := by
  rintro (hy | hy)
  · have hq : (x+z)/10≤1 := by omega
    have hr : (y+(x+z)/10)%10=y+(x+z)/10 := by omega
    have hr0 : y%10=y := by omega
    omega
  · subst y
    have hq : (x+z)/10≤1 := by omega
    have hr : (12+(x+z)/10)%10=2+(x+z)/10 := by omega
    omega

private theorem output_pair (x z : Nat) (hx : x≤18) (hz : z≤1)
    (h0 : (5+(x+z)/10)%10+5=10)
    (h1 : (x+z)%10+(x+5/10)%10=9) : x=4 := by
  have hq : (x+z)/10≤1 := by omega
  have hq0 : (x+z)/10=0 := by omega
  have hxl : x+z<10 := by omega
  have hxmod : x%10=x := by omega
  have hxzmod : (x+z)%10=x+z := by omega
  omega

private theorem front_residue (f r c : Nat) (hf : f≤18) (hr : r≤1)
    (hc : c=(f+r)/10) (h : f%10+c=3) : f=3 ∨ f=12 := by
  have hc1 : c≤1 := by omega
  by_cases hc0 : c=0
  · left; omega
  · right; omega

private theorem middle_residue (m e f : Nat) (hm : m≤18) (he : e≤1)
    (hd : (m+e)/10=1) (hf : f=(m+e)%10+(m+1)%10)
    (h : f=3 ∨ f=12) : m=11 ∨ m=15 := by
  have hm9 : 9≤m := by omega
  have hmdiv : (m+1)/10=1 := by omega
  omega

private theorem tail_arithmetic (m u e r z d w p f c x y : Nat)
    (hm : m≤18) (hu : u≤1) (he : e≤1) (hr : r≤1) (hz : z≤1)
    (hd : d=(m+e)/10) (hw : w=(9+u+d)/10)
    (hp : p=(9+u+d)%10+(9+u)%10)
    (hf : f=(m+e)%10+(m+u)%10) (hc : c=(f+r)/10)
    (hx : x=(p+c)%10+(f+(p+1)/10)%10)
    (hy : y=2+w+(p+c)/10+(p+1)%10)
    (hxB : x≤18)
    (hyl : (y+(x+z)/10)%10+y%10=10)
    (hxl : (x+z)%10+(x+y/10)%10=9) :
    u=1 ∧ (m=11 ∨ m=15) := by
  have hdB : d≤1 := by
    clear hw hp hf hc hx hy hxB hyl hxl
    omega
  have hfB : f≤18 := by
    clear hd hw hp hc hx hy hxB hyl hxl
    omega
  have hcB : c≤1 := by
    clear hd hw hp hf hx hy hxB hyl hxl
    omega
  obtain ⟨hu1,hd1,hy5⟩ | hybad := tail_values u d c w p y hu hdB hcB hw hp hy
  · have hx4 := output_pair x z hxB hz (by simpa [hy5] using hyl) (by simpa [hy5] using hxl)
    have hp1 : p=1 := by simpa [hu1,hd1] using hp
    have hfc : f%10+c=3 := by
      clear hd hw hf hy hxB hyl hxl
      simp only [hp1,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hx
      omega
    have hff := front_residue f r c hfB hr hc hfc
    refine ⟨hu1,middle_residue m e f hm he (by omega) ?_ hff⟩
    simpa only [hu1] using hf
  · exact False.elim (output_tail x y z hxB hz hyl hybad)

private def short4 (a : Nat) : List Nat :=
 [((low4 a).1).getD 0 0+9*inlet4 a,
  ((low4 a).1).getD 1 0+((high4 a).1.reverse).getD 0 0,
  ((low4 a).1).getD 2 0+((high4 a).1.reverse).getD 1 0]
private def last4 (a : Nat) : Nat :=
  4+u a+(low4 a).2+((high4 a).1.reverse).getD 2 0
private def before5 (a : Nat) := norm 10 (short4 a) (inlet5 a)
private def frontHead (a : Nat) : List Nat :=
  List.zipWith (·+·) (before5 a).1
    (norm 10 (short4 a).reverse ((last4 a+u a)/10)).1.reverse
private def frontLast (a : Nat) : Nat :=
  (last4 a+(before5 a).2)%10+(last4 a+u a)%10

private theorem middle_split (a : Nat) : middle4 a=short4 a++[last4 a] := rfl

private theorem front_split (a : Nat) : front a=frontHead a++[frontLast a] := by
  simp only [front,low5,high5,middle_split,norm_append,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,norm_cons,norm_nil,
    List.cons_append,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.append_nil]
  rw [List.zipWith_append (by simp [norm_length])]
  simp [frontHead,frontLast,before5]

private def frontLow (a : Nat) := norm 10 (front a) (inlet0 a)
private def before0 (a : Nat) := norm 10 (frontHead a) (inlet0 a)
private def highHead0 (a : Nat) :=
  norm 10 (frontHead a).reverse ((frontLast a+(penultimate a+1)/10)/10)
private def forwardHead (a : Nat) : List Nat :=
  List.zipWith (·+·)
    ((before0 a).1++[(frontLast a+(before0 a).2)%10])
    (9*inlet0 a::(highHead0 a).1.reverse)
private def forwardX (a : Nat) : Nat :=
  (penultimate a+(frontLow a).2)%10+(frontLast a+(penultimate a+1)/10)%10
private def forwardY (a : Nat) : Nat :=
  2+tailCarry a+(penultimate a+(frontLow a).2)/10+(penultimate a+1)%10

private theorem front_low (a : Nat) :
    (frontLow a).2=(frontLast a+(before0 a).2)/10 := by
  simp [frontLow,front_split,norm_append,norm_cons,before0]

private theorem forward_split (a : Nat) :
    forward0 a=forwardHead a++[forwardX a,forwardY a] := by
  have hlen : (frontHead a).length=3 := by
    simp [frontHead,before5,norm_length,short4]
  simp only [forward0,low0,high0,prefix0,front_split,List.append_assoc,
    norm_append,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,norm_cons,norm_nil,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_reverse,
    List.append_nil]
  change List.zipWith (·+·)
    ((before0 a).1++[(frontLast a+(before0 a).2)%10,
      (penultimate a+(frontLast a+(before0 a).2)/10)%10,
      2+tailCarry a+(penultimate a+(frontLast a+(before0 a).2)/10)/10])
    ((9*inlet0 a::(highHead0 a).1.reverse)++
      [(frontLast a+(penultimate a+1)/10)%10,(penultimate a+1)%10])=_
  rw [show (before0 a).1++[(frontLast a+(before0 a).2)%10,
      (penultimate a+(frontLast a+(before0 a).2)/10)%10,
      2+tailCarry a+(penultimate a+(frontLast a+(before0 a).2)/10)/10]=
      ((before0 a).1++[(frontLast a+(before0 a).2)%10])++
      [(penultimate a+(frontLast a+(before0 a).2)/10)%10,
       2+tailCarry a+(penultimate a+(frontLast a+(before0 a).2)/10)/10] by
        simp only [List.append_assoc,List.cons_append,List.nil_append]]
  rw [List.zipWith_append (by simp [before0,highHead0,norm_length])]
  simp [forwardHead,forwardX,forwardY,front_low]

private def before1 (a : Nat) := norm 10 (forwardHead a) (inlet1 a)

private theorem forward_bounded (a : Nat) (ha : a≤7) :
    ∀ z ∈ forward0 a, z≤18 := by
  have hn := (phase0_forward 0 a (by decide) ha).2.2.1
  rw [←hn,even_cap_whole 0 _ (by decide)]
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) (nextCore a) (capIn 0 (nextCore a)) z hz
    omega
  · intro z hz
    simp only [List.mem_cons,List.mem_reverse] at hz
    rcases hz with rfl | hz
    · omega
    · have h := norm_digit_lt 10 (by decide) (nextCore a).reverse (rightCarry 0) z hz
      omega

private theorem suffix_forces_middle (a : Nat) (A : List Nat) (ha : a≤7)
    (heq : core1 a=A++[9,10]) : u a=1 ∧ (last4 a=11 ∨ last4 a=15) := by
  have hM : ∀ z ∈ middle4 a, z≤18 := by
    have hb := (V3RefillSupply.LateCore.core_data 4 a (by decide) ha).2.1
    rw [phase4_core_formula 4 a (by decide) ha] at hb
    intro z hz
    exact hb z (List.mem_append_left _ hz)
  have hF : ∀ z ∈ front a, z≤18 := by
    intro z hz
    exact (next_core_data a ha).1 z (by simp [nextCore,hz])
  have hm : last4 a≤18 := hM _ (by rw [middle_split]; simp)
  have hu : u a≤1 := by dsimp [u]; omega
  have he : (before5 a).2≤1 := by
    apply norm_carry_le_one 10 (by decide) _ _
    · intro z hz
      exact hM z (by rw [middle_split]; exact List.mem_append_left _ hz)
    · unfold inlet5; omega
  have hr : (before0 a).2≤1 := by
    apply norm_carry_le_one 10 (by decide) _ _
    · intro z hz
      exact hF z (by rw [front_split]; exact List.mem_append_left _ hz)
    · unfold inlet0; omega
  have hR := forward_bounded a ha
  have hz : (before1 a).2≤1 := by
    apply norm_carry_le_one 10 (by decide) _ _
    · intro z hz
      exact hR z (by rw [forward_split]; exact List.mem_append_left _ hz)
    · unfold inlet1; omega
  have hxB : forwardX a≤18 := hR _ (by rw [forward_split]; simp)
  have hd : (low5 a).2=(last4 a+(before5 a).2)/10 := by
    simp [low5,middle_split,norm_append,norm_cons,before5]
  have hrev := congrArg List.reverse heq
  unfold core1 low1 high1 at hrev
  rw [List.reverse_zipWith (by simp [norm_length])] at hrev
  have hyl : (forwardY a+(forwardX a+(before1 a).2)/10)%10+forwardY a%10=10 := by
    have h := congrArg (fun W : List Nat => W.getD 0 0) hrev
    simpa [forward_split,norm_append,norm_cons,List.reverse_append,returned,before1] using h
  have hxl : (forwardX a+(before1 a).2)%10+(forwardX a+forwardY a/10)%10=9 := by
    have h := congrArg (fun W : List Nat => W.getD 1 0) hrev
    simpa [forward_split,norm_append,norm_cons,List.reverse_append,returned,before1] using h
  exact tail_arithmetic (last4 a) (u a) (before5 a).2 (before0 a).2 (before1 a).2
    (low5 a).2 (tailCarry a) (penultimate a) (frontLast a) (frontLow a).2
    (forwardX a) (forwardY a) hm hu he hr hz hd rfl rfl rfl (front_low a)
    rfl rfl hxB hyl hxl

private theorem middle_forces_parameter (a : Nat) (ha : a≤7) (hu : u a=1)
    (hm : last4 a=11 ∨ last4 a=15) : a=4 ∨ a=5 := by
  have ha3 : 3≤a := by dsimp [u] at hu; omega
  have hyB : y a≤18 := by unfold y; omega
  have hv : v a≤1 := by dsimp [v]; rw [hu]; omega
  have hz : z a=2*a-6 := by dsimp [z]; rw [hu]; omega
  have hzB : z a≤8 := by omega
  have hP : ∀ z ∈ prefix3 a, z≤18 := by
    intro z hz
    exact (V3RefillSupply.LateCore.core_data 4 a (by decide) ha).1 z
      (List.mem_of_mem_take hz)
  have hc : (low4 a).2≤1 :=
    norm_carry_le_one 10 (by decide) _ _ hP (by unfold inlet4; omega)
  have hmexpr : last4 a=5+(low4 a).2+((z a+v a)%10+(z a+1)%10)%10 := by
    simp [last4,high4,prefix3,second,hu,norm_cons]
  have hzv : (z a+v a)%10=z a+v a := by omega
  have hz1 : (z a+1)%10=z a+1 := by omega
  rw [hzv,hz1] at hmexpr
  omega

/-- The actual phase1 core cannot have suffix[9,10], for any earlier
finite prefix. Only these two target coefficients force the two final
parameter possibilities; neither is a free carry branch or trial sweep. -/
theorem no_suffix_9_10 (a : Nat) (A : List Nat) (ha : a≤7) :
    core1 a≠A++[9,10] := by
  intro heq
  obtain ⟨hu,hm⟩ := suffix_forces_middle a A ha heq
  have ha45 := middle_forces_parameter a ha hu hm
  have ht := congrArg (fun W : List Nat => W.reverse.getD 1 0) heq
  dsimp only at ht
  rcases ha45 with rfl | rfl
  · have hc : (core1 4).reverse.getD 1 0=10 := rfl
    rw [hc] at ht
    simp [returned] at ht
  · have hc : (core1 5).reverse.getD 1 0=6 := rfl
    rw [hc] at ht
    simp [returned] at ht

/-- The original phase2 family is a particular instance of the forbidden
actual suffix. Its original signature is unchanged. -/
theorem core_ne_returned (a b : Nat) (ha : a≤7) : core1 a≠returned b := by
  simpa only [returned,List.cons_append,List.nil_append] using
    no_suffix_9_10 a [2*b,2*b+4,9,2] ha

/-- Full unit-source cap-and-port cuts cannot restore the original
phase2 family, with arbitrary natural neutral emission and RIGHT trim. -/
theorem no_unit_return (t a b j p : Nat) (ht : t%6=1) (ha : a≤7) :
    capNext t (forward0 a)++capPort t (forward0 a)≠
      List.replicate j 9++(returned b++rp (V (t+1)) p) := by
  intro hcut
  exact core_ne_returned a b ha ((unit_return_cut_iff t a b j p ht ha).mp hcut).2.2.2

/-- The complete absorbed phase0-port source likewise has no one-edge
return to the original phase2 family, including the computed w=0 branch. -/
theorem no_absorbed_return (t a b j p : Nat) (ht : t%6=1) (ha : a≤7) :
    capNext t (absorbed a)++capPort t (absorbed a)≠
      List.replicate j 9++(returned b++rp (V (t+1)) p) := by
  intro hcut
  exact core_ne_returned a b ha ((absorbed_return_cut_iff t a b j p ht ha).mp hcut).2.2.2.2

#print axioms no_suffix_9_10
#print axioms core_ne_returned
#print axioms no_unit_return
#print axioms no_absorbed_return
end V3PostRefillContinuation.PhaseOneReturn
