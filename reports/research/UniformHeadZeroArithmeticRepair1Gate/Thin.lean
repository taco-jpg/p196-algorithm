import P196.UniformHeadZeroCut.Physical
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Free-second width-four boundary adapter.

The two moving cases instantiate the boundary argument of the already
checked P196.FixedTraceK4Cut.Thin (source SHA256 0442b1964be9d6b38ade194f3ddbb719c0ded67b2e99764949c13b33471a405c).
Its generic padding and empty-tail helpers are private. The permitted
ordinary identifier syntax cannot address their numeric private prefix,
so this module applies their public normalization ingredients directly at
the two concrete frames. No new generic padding theorem is exported.

Ports 10 and 2 represent the actual boundary contributions. They are not
asserted to be absent coefficients of the physical word. -/
namespace N76UniformHeadZeroCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem moving_zero_free (b z c d c' d' : Nat) (T : List Nat)
    (h : Accept (rightFrame (tableFrame 68) 1 5 10)
      [14,14,14,b,c,d] (10::10::10::z::c'::d'::T)) :
    N76FixedTraceK4Cut.Step (parameters 0 b z) c d 10 0 c' d' := by
  let X := [14,14,14,b,c,d]
  have hbound : exitCarry X 1≤1 := exit_bound X 1 (by decide) h.1
  have hm : (10+exitCarry X 1)%10=exitCarry X 1 := by omega
  have hlen : (digits X 1++[exitCarry X 1]).length =
      ([5]++(digits X.reverse 1).reverse).length := by
    simp [digits_length]
  have hzip := List.zipWith_append (f := Nat.add)
    (l₁ := digits X 1++[exitCarry X 1]) (l₁' := [])
    (l₂ := [5]++(digits X.reverse 1).reverse) (l₂' := [0]) hlen
  have hpad : List.zipWith (·+·) (digits (X++[10]) 1)
      ([5]++(digits (X++[10]).reverse 0).reverse) =
      window X 1 1 [exitCarry X 1] [5] [] := by
    simpa [window,digits_append,List.reverse_append,digits,hm,List.append_assoc] using hzip
  have hf : tableFrame 68 =
      (⟨1,1,1,[0],[9],[],true,true,[1],[0],[],false,true,[17],[]⟩ : CapFrame) := rfl
  have hw := h.2.2.1
  have hc : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
  have hr : N76FixedTraceK4Cut.rawWindow (parameters 0 b z) c d 10 0 =
      10::10::10::10::z::c'::d'::T := by
    calc
      N76FixedTraceK4Cut.rawWindow (parameters 0 b z) c d 10 0 =
          window X 1 1 [exitCarry X 1] [5] [] := by
        simpa [N76FixedTraceK4Cut.rawWindow,parameters,value,high,moving,X] using hpad
      _ = _ := by
        rcases hc with hc | hc
        all_goals
          dsimp only [X] at hc
          simpa [frameWindow,rightFrame,hf,X,hc] using hw
  have ht := congrArg (List.take 7) hr
  have hrawlen : (N76FixedTraceK4Cut.rawWindow (parameters 0 b z) c d 10 0).length≤7 := by
    simp [N76FixedTraceK4Cut.rawWindow,parameters,value,high,moving,digits_length] <;> omega
  rw [List.take_of_length_le hrawlen] at ht
  simpa [N76FixedTraceK4Cut.Step,N76FixedTraceK4Cut.targetWindow,
    N76FixedTraceK4Cut.Params.shift,N76FixedTraceK4Cut.Params.nextValue,
    parameters,value,nextHead,moving] using ht

private theorem moving_seven_free (b z c d c' d' : Nat) (T : List Nat)
    (h : Accept (rightFrame (tableFrame 75) 1 1 2)
      [10,10,10,b,c,d] (2::2::0::z::c'::d'::T)) :
    N76FixedTraceK4Cut.Step (parameters 7 b z) c d 2 0 c' d' := by
  let X := [10,10,10,b,c,d]
  have hbound : exitCarry X 1≤1 := exit_bound X 1 (by decide) h.1
  have hm : (2+exitCarry X 1)%10=2+exitCarry X 1 := by omega
  have hpad : List.zipWith (·+·) (digits (X++[2]) 1)
      (digits (X++[2]).reverse 0).reverse =
      window X 1 0 [2+exitCarry X 1] [] [2] := by
    simp [window,digits_append,List.reverse_append,digits,hm,List.append_assoc]
  have hf : tableFrame 75 =
      (⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[13],[]⟩ : CapFrame) := rfl
  have hw := h.2.2.1
  have hc : exitCarry X 1=0 ∨ exitCarry X 1=1 := by omega
  have hr : N76FixedTraceK4Cut.rawWindow (parameters 7 b z) c d 2 0 =
      2::2::2::0::z::c'::d'::T := by
    calc
      N76FixedTraceK4Cut.rawWindow (parameters 7 b z) c d 2 0 =
          window X 1 0 [2+exitCarry X 1] [] [2] := by
        simpa [N76FixedTraceK4Cut.rawWindow,parameters,value,high,moving,X] using hpad
      _ = _ := by
        rcases hc with hc | hc
        all_goals
          dsimp only [X] at hc
          simpa [frameWindow,rightFrame,hf,X,hc] using hw
  have ht := congrArg (List.take 7) hr
  have hrawlen : (N76FixedTraceK4Cut.rawWindow (parameters 7 b z) c d 2 0).length≤7 := by
    simp [N76FixedTraceK4Cut.rawWindow,parameters,value,high,moving,digits_length] <;> omega
  rw [List.take_of_length_le hrawlen] at ht
  simpa [N76FixedTraceK4Cut.Step,N76FixedTraceK4Cut.targetWindow,
    N76FixedTraceK4Cut.Params.shift,N76FixedTraceK4Cut.Params.nextValue,
    parameters,value,nextHead,moving] using ht

/-- Exact width-four actual sources supply the same free-second K4
relation. The target tail is arbitrary. The two moving ports represent
the real boundary and carry zero; stationary ports use the real highIn. -/
theorem accepted_free_second_thin_step (i : Fin 8) (W Z : List Nat)
    (hW : W.length=4) (hZ : 4≤Z.length)
    (ha : W.headD 0=value i.val) (hy : Z.headD 0=nextHead i.val)
    (hcap : Accept
      (rightFrame (N76FixedTraceK4Cut.intervalFrame i.val) ((value i.val)/10)
        (((value i.val)+(value i.val)/10)%10)
        (parameters i.val (capSecond W) (capSecond Z)).nextValue)
      ([value i.val,value i.val]++W)
      ([(parameters i.val (capSecond W) (capSecond Z)).nextValue,
        (parameters i.val (capSecond W) (capSecond Z)).nextValue]++Z)) :
    ∃ e k : Nat, e≤18 ∧ k≤1 ∧
      N76FixedTraceK4Cut.Step (parameters i.val (capSecond W) (capSecond Z))
        ((W.drop 2).headD 0) ((W.drop 3).headD 0) e k
        ((Z.drop 2).headD 0) ((Z.drop 3).headD 0) := by
  obtain ⟨a,W,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<W.length)
  simp only [List.length_cons] at hW
  obtain ⟨b,W,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<W.length)
  simp only [List.length_cons] at hW
  obtain ⟨c,W,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<W.length)
  simp only [List.length_cons] at hW
  obtain ⟨d,T,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<W.length)
  have hT : T=[] := List.eq_nil_of_length_eq_zero (by simpa using hW)
  subst T
  obtain ⟨y,Z,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<Z.length)
  simp only [List.length_cons] at hZ
  obtain ⟨z,Z,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<Z.length)
  simp only [List.length_cons] at hZ
  obtain ⟨c',Z,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<Z.length)
  simp only [List.length_cons] at hZ
  obtain ⟨d',U,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0<Z.length)
  simp only [List.headD_cons] at ha hy
  subst a
  subst y
  change ∃ e k : Nat, e≤18 ∧ k≤1 ∧
    N76FixedTraceK4Cut.Step (parameters i.val b z) c d e k c' d'
  by_cases h0 : i.val=0
  · refine ⟨10,0,by decide,by decide,?_⟩
    have hs := moving_zero_free b z c d c' d' U
      (by simpa [h0,capSecond,parameters,value,nextHead,
        N76FixedTraceK4Cut.intervalFrame,N76FixedTraceK4Cut.originalPhase,
        N76FixedTraceK4Cut.Params.nextValue] using hcap)
    simpa only [h0] using hs
  by_cases h7 : i.val=7
  · refine ⟨2,0,by decide,by decide,?_⟩
    have hs := moving_seven_free b z c d c' d' U
      (by simpa [h7,capSecond,parameters,value,nextHead,
        N76FixedTraceK4Cut.intervalFrame,N76FixedTraceK4Cut.originalPhase,
        N76FixedTraceK4Cut.Params.nextValue] using hcap)
    simpa only [h7] using hs
  have hi : i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 := by
    have hil := i.isLt
    omega
  have hm : moving i.val=false := by
    rcases hi with hi | hi | hi | hi | hi | hi <;> simp [hi,moving]
  have hg :
      (N76FixedTraceK4Cut.intervalFrame i.val).highLeft0.length=
        (if high i.val then 1 else 0) ∧
      (N76FixedTraceK4Cut.intervalFrame i.val).targetLeft.length=0 := by
    rcases hi with hi | hi | hi | hi | hi | hi
    all_goals
      simp only [hi]
      constructor <;> rfl
  have hin := (table_shape ((N76FixedTraceK4Cut.originalPhase i.val).val%76)
    (Nat.mod_lt _ (by decide))).highIn
  refine ⟨0,(N76FixedTraceK4Cut.intervalFrame i.val).highIn,by decide,hin,?_⟩
  let p := parameters i.val b z
  have hp := take_window_prefix
    (rightFrame (N76FixedTraceK4Cut.intervalFrame i.val) (p.value/10)
      ((p.value+p.value/10)%10) p.nextValue)
    [p.value,p.value,p.a,p.b,c,d] []
  have hc := congrArg (List.take 6) hcap.2.2.1
  have hj := hp.symm.trans hc
  cases hh : high i.val <;>
    simpa [N76FixedTraceK4Cut.Step,N76FixedTraceK4Cut.rawWindow,
      N76FixedTraceK4Cut.targetWindow,N76FixedTraceK4Cut.Params.shift,
      parameters,p,capSecond,prefixFrame,rightFrame,hm,hh,hg.1,hg.2,
      exitCarry,List.append_assoc] using hj

#print axioms accepted_free_second_thin_step
end N76UniformHeadZeroCut
