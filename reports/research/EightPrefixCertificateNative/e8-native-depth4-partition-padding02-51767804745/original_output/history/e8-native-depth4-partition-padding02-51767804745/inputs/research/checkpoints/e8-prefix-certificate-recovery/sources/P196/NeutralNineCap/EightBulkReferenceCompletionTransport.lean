import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Source-only composition for complete physical right caps.
A full rotating reference block is added at the SAME spatial cut in every
original row. The original right exterior, all original time edges, and
the full304*k closing edge remain. No returning cap is constructed from
nothing: the input is an already complete returning cap.
The only new finite local lemma below concerns a four-cell carry reset
for2 parities,8 rotations and2 incoming bits; it is not a graph census. -/
namespace NeutralNineCap.EightBulkReferenceCompletionTransport

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkMass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

macro "storedPaddingPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "storedPaddingSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "storedPaddingTile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tile))

private theorem cyclic_raw_window (L H : List Nat) (lb hb ha q : Nat)
    (hlen : L.length=H.length) (hH : H=H.dropLast++[ha])
    (hq : q<2) :
    List.zipWith (·+·) (L++[lb])
      (List.replicate q ha++H++List.replicate (1-q) hb) =
      List.zipWith (·+·) L (if q=0 then H else ha::H.dropLast)++
        [lb+(if q=0 then hb else ha)] := by
  have hq' : q=0 ∨ q=1 := by omega
  rcases hq' with rfl|rfl
  · change List.zipWith (·+·) (L++[lb]) (H++[hb]) =
      List.zipWith (·+·) L H++[lb+hb]
    exact @List.zipWith_append Nat Nat Nat (·+·) L [lb] H [hb] hlen
  · have hlen' : L.length=(ha::H.dropLast).length := by
      have hh := congrArg List.length hH
      simp only [List.length_append,List.length_cons,List.length_nil] at hh ⊢
      omega
    have hh : ha::H=(ha::H.dropLast)++[ha] := congrArg (List.cons ha) hH
    simp only [Nat.sub_self,List.replicate_zero,List.append_nil]
    change List.zipWith (·+·) (L++[lb]) (ha::H) =
      List.zipWith (·+·) L (ha::H.dropLast)++[lb+ha]
    rw [hh]
    exact @List.zipWith_append Nat Nat Nat (·+·) L [lb]
      (ha::H.dropLast) [ha] hlen'

private theorem cons_of_length (L : List Nat) (n : Nat)
    (h : L.length=n+1) : ∃ a T, L=a::T ∧ T.length=n := by
  cases L with
  | nil => simp only [List.length_nil] at h; omega
  | cons a T =>
      refine ⟨a,T,rfl,?_⟩
      simp only [List.length_cons] at h
      omega

/-- A structural nine-cell cyclic-window identity. No actual frame,
word values, or normalizer are evaluated here. -/
private theorem cyclic_target_window (O : List Nat) (hO : O.length=8)
    (m : Nat) (hm : m<2) :
    O++[if m=0 then (O.rotateLeft m).headD 0
          else (O.rotateLeft m).getLast?.getD 0] =
      List.replicate m ((O.rotateLeft m).getLast?.getD 0)++
        O.rotateLeft m++
        List.replicate (1-m) ((O.rotateLeft m).headD 0) := by
  obtain ⟨a,O,rfl,h7⟩ := cons_of_length O 7 hO
  obtain ⟨b,O,rfl,h6⟩ := cons_of_length O 6 h7
  obtain ⟨c,O,rfl,h5⟩ := cons_of_length O 5 h6
  obtain ⟨d,O,rfl,h4⟩ := cons_of_length O 4 h5
  obtain ⟨e,O,rfl,h3⟩ := cons_of_length O 3 h4
  obtain ⟨f,O,rfl,h2⟩ := cons_of_length O 2 h3
  obtain ⟨g,O,rfl,h1⟩ := cons_of_length O 1 h2
  obtain ⟨h,O,rfl,h0⟩ := cons_of_length O 0 h1
  have hz : O=[] := List.length_eq_zero_iff.mp h0
  subst O
  have hm' : m=0 ∨ m=1 := by omega
  rcases hm' with rfl|rfl <;> rfl

private theorem output_length (t : Nat) : (interiorOutput t).length=8 := by
  have hW := (storedPaddingPorts t).1
  unfold interiorOutput
  split <;> simp only [lowWord,highWord,digits_length,List.length_reverse,
    hW,List.length_zipWith,List.length_cons,List.length_dropLast] <;> rfl

private theorem cyclic_bulk_accept (t : Fin 304) :
    Accept (PeriodicCapGluing.leftFrame (rightFrameAt t.val)
      (highIn t.val) (lowB t.val) (highB t.val) (vFirst t.val))
      (word t.val) (word (next t.val)) := by
  let f := tableFrame (t.val%76)
  have hf := table_shape (t.val%76) (Nat.mod_lt _ (by decide))
  have hq : f.highLeft0.length<2 := by
    have hh := hf.highSum
    dsimp only [f]
    omega
  have hr : f.highRight0.length=1-f.highLeft0.length := by
    have hh := hf.highSum
    dsimp only [f]
    omega
  have hm : f.targetLeft.length<2 := (storedPaddingSchedule t).2.2.2
  have htr : f.targetRight.length=1-f.targetLeft.length := by
    have hh := hf.targetSum
    dsimp only [f]
    omega
  have hraw := cyclic_raw_window (lowWord t.val) (highWord t.val)
    (lowB t.val) (highB t.val) (highA t.val) f.highLeft0.length
    (by simp only [lowWord,highWord,digits_length,List.length_reverse])
    (storedPaddingPorts t.val).2.2.2.2.2.2.1 hq
  change List.zipWith (·+·) (lowWord t.val++[lowB t.val])
    (List.replicate f.highLeft0.length (highA t.val)++
      highWord t.val++List.replicate (1-f.highLeft0.length) (highB t.val)) =
    interiorOutput t.val++
      [lowB t.val+(if f.highLeft0.length=0 then highB t.val else highA t.val)] at hraw
  rw [original_boundary_coefficient t] at hraw
  have htarget := cyclic_target_window (interiorOutput t.val)
    (output_length t.val) f.targetLeft.length hm
  rw [original_bulk_step t] at htarget
  have hwindow :
      frameWindow (PeriodicCapGluing.leftFrame (rightFrameAt t.val)
        (highIn t.val) (lowB t.val) (highB t.val) (vFirst t.val))
        (word t.val) =
      List.replicate f.targetLeft.length (vPrev t.val)++
        word (next t.val)++List.replicate f.targetRight.length (vFirst t.val) := by
    calc
      _ = List.zipWith (·+·) (lowWord t.val++[lowB t.val])
          (List.replicate f.highLeft0.length (highA t.val)++
            highWord t.val++List.replicate (1-f.highLeft0.length) (highB t.val)) := by
        simp only [frameWindow,window,PeriodicCapGluing.leftFrame,rightFrameAt,
          PeriodicCapGluing.rightFrame,ite_self,List.length_replicate,
          lowWord,highWord,f,hr,List.append_assoc]
      _ = interiorOutput t.val++
          [if f.targetLeft.length=0 then vFirst t.val else vPrev t.val] := hraw
      _ = _ := by
        simpa only [vFirst,vPrev,htr] using htarget
  refine ⟨(storedPaddingPorts t.val).2.2.2.1,?_,?_,?_⟩
  · simp only [PeriodicCapGluing.leftFrame,rightFrameAt,
      PeriodicCapGluing.rightFrame,ite_self]
  · simpa only [PeriodicCapGluing.leftFrame,rightFrameAt,
      PeriodicCapGluing.rightFrame,List.length_replicate,f] using hwindow
  · simp only [PeriodicCapGluing.leftFrame,ite_self]

private theorem prepend_at (t : Fin 304) (R Z : List Nat)
    (h : Accept (rightFrameAt t.val)
      (word t.val++R) (word (next t.val)++Z)) :
    Accept (rightFrameAt t.val)
      (word t.val++(word t.val++R))
      (word (next t.val)++(word (next t.val)++Z)) := by
  let f := rightFrameAt t.val
  have hf := table_shape (t.val%76) (Nat.mod_lt _ (by decide))
  obtain ⟨_,hl,_,_,hports,hlo,hhi,_⟩ := storedPaddingPorts t.val
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right _ hx)
  have hbR : exitCarry R.reverse f.highIn≤1 :=
    exit_bound R.reverse f.highIn hf.highIn
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hA : exitCarry (word t.val) f.lowIn=lowIn t.val :=
    (hports ⟨lowIn t.val,by omega⟩).1
  have hB : exitCarry (word t.val++R).reverse f.highIn=highIn t.val :=
    right_collar_high_exit t.val R f.highIn hR hf.highIn
  have hDR : ∃ D, digits (word t.val++R) (lowIn t.val)=lowB t.val::D := by
    rw [digits_append]
    change ∃ D, lowWord t.val++_=lowB t.val::D
    rw [hlo]
    exact ⟨_,rfl⟩
  have hHR : ∃ E, (digits (word t.val++R).reverse f.highIn).reverse=
      highB t.val::E := by
    simp only [List.reverse_append,digits_append,List.reverse_append]
    have hhead := (hports ⟨exitCarry R.reverse f.highIn,by omega⟩).2.2
    rw [hhead]
    exact ⟨_,rfl⟩
  have hHL : ∃ F, (digits (word t.val).reverse (highIn t.val)).reverse=
      F++[highA t.val] := ⟨(highWord t.val).dropLast,hhi⟩
  have hn : word (next t.val)=vFirst t.val::(word (next t.val)).tail :=
    (storedPaddingPorts (next t.val)).2.2.2.2.2.2.2
  have hZB : ∃ V, word (next t.val)++Z=vFirst t.val::V := by
    rw [hn]
    exact ⟨_,rfl⟩
  have hsame : PeriodicCapGluing.rightFrame f
      (lowIn t.val) (highA t.val) (vPrev t.val)=f := by
    simp only [f,rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  have hleft : f.highLeft1.length=f.highLeft0.length := by
    simp only [f,rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  have hright : f.highRight1.length=f.highRight0.length := hf.highRight
  have hsum : f.highLeft0.length+f.highRight0.length=1 := by
    simpa only [f,rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hf.highSum
  have htarget : f.targetLeft.length+f.targetRight.length=1 := by
    simpa only [f,rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hf.targetSum
  exact PeriodicCapGluing.accept_join f
    (word t.val) (word t.val++R) (word (next t.val)) (word (next t.val)++Z)
    (lowIn t.val) (highIn t.val) (lowB t.val) (highB t.val) (highA t.val)
    (vFirst t.val) (vPrev t.val) hleft hright hsum htarget hA hB hDR hHR hHL hZB
    (cyclic_bulk_accept t) (by simpa only [hsame] using h)

/-- The same physical right exterior survives insertion of one full
reference block. The incoming cap remains a mandatory premise. -/
theorem right_cap_prepend_word (t : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t) (word t++R) (word (next t)++Z)) :
    Accept (rightFrameAt t) (word t++(word t++R))
      (word (next t)++(word (next t)++Z)) := by
  have hw := existingPrefixWordClock t
  have hf := existingPrefixFrameClock t
  have hn : word (next (t%304))=word (next t) := by
    unfold NeutralNineCap.EightBulkRotation.next
    congr 1
    omega
  have h' : Accept (rightFrameAt (t%304))
      (word (t%304)++R) (word (next (t%304))++Z) := by
    simpa only [hw,hf,hn] using h
  have hp := prepend_at ⟨t%304,Nat.mod_lt _ (by decide)⟩ R Z h'
  simpa only [hw,hf,hn] using hp

def prependWord (R : Nat → List Nat) (t : Nat) : List Nat := word t++R t

/-- Width is increased by exactly8; no fixed-width equivalence is claimed. -/
theorem prepend_word_length (R : Nat → List Nat) (t : Nat) :
    (prependWord R t).length=8+(R t).length := by
  simp only [prependWord,List.length_append,(storedPaddingPorts t).1]

/-- Every original row and the304*k closing edge use the same insertion.
No temporal compression or new row choice occurs. -/
theorem returning_right_caps_prepend_word (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    ReturningRightCaps (304*k) (prependWord R) := by
  intro t ht
  let j : Fin (304*k) := ⟨(t+1)%(304*k),Nat.mod_lt _ (by omega)⟩
  have hp := right_cap_prepend_word t (R t) (R j.val) (h t ht)
  have hj : j.val%304=(t+1)%304 :=
    Nat.mod_mod_of_dvd (t+1) (show 304∣304*k from ⟨k,rfl⟩)
  have hw : word ((t+1)%(304*k))=word (t+1) :=
    existingEightCutWordCongr j.val (t+1) hj
  have hn := existingEightCutWordNext t
  simpa only [prependWord,hw,hn] using hp

/-- A local reset check only: no time schedule, target rows, edges,
retained selector, or full-cap predicate is evaluated. -/
private theorem four_tail_reset_data :
    ∀ p : Fin 2, ∀ r : Fin 8, ∀ c : Fin 2,
      exitCarry ((storedPaddingTile p.val r.val).drop 4).reverse c.val =
      exitCarry ((storedPaddingTile p.val r.val).drop 4).reverse 0 := by
  decide +kernel

private theorem four_tail_reset (t c d : Nat) (hc : c≤1) (hd : d≤1) :
    exitCarry ((word t).drop 4).reverse c =
      exitCarry ((word t).drop 4).reverse d := by
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  have h1 := four_tail_reset_data p r ⟨c,by omega⟩
  have h2 := four_tail_reset_data p r ⟨d,by omega⟩
  have he := h1.trans h2.symm
  change exitCarry ((word t).drop 4).reverse c =
    exitCarry ((word t).drop 4).reverse d at he
  exact he

/-- This relation names the SAME complete reference prefix/inlet trace.
The inlet is not a freely chosen temporal bit. -/
def ReferenceTrace (k : Nat) (S : Nat → List Nat) : Prop :=
  ∀ t, prefixRow 4 (304*k) S t=(word t).take 4 ∧
    omittedCarry 4 (304*k) S t=
      exitCarry ((word t).drop 4).reverse (rightFrameAt t).highIn

theorem prepended_reference_trace (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    ReferenceTrace k (prependWord R) := by
  intro t
  let j := t%(304*k)
  have hj : j<304*k := Nat.mod_lt _ (by omega)
  have hjc : j%304=t%304 :=
    Nat.mod_mod_of_dvd t (show 304∣304*k from ⟨k,rfl⟩)
  have hw := existingEightCutWordCongr j t hjc
  have ha := h j hj
  have hR : bounded (R j) := by
    intro x hx
    exact ha.1 x (List.mem_append_right _ hx)
  have hf : (rightFrameAt t).highIn≤1 :=
    (table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn
  have he : exitCarry (R j).reverse (rightFrameAt t).highIn≤1 :=
    exit_bound _ _ hf (fun x hx => hR x (List.mem_reverse.mp hx))
  have hW := (storedPaddingPorts t).1
  constructor
  · change ((word j++R j).take 4)=(word t).take 4
    simpa only [hw] using
      (List.take_append_of_le_length (l₁ := word t) (l₂ := R j) (i := 4)
        (by omega : 4 ≤ (word t).length))
  · change exitCarry ((word j++R j).drop 4).reverse (rightFrameAt t).highIn=_
    rw [hw,List.drop_append_eq_append_drop,hW]
    change exitCarry (((word t).drop 4)++R j).reverse (rightFrameAt t).highIn=_
    rw [List.reverse_append,exit_append]
    exact four_tail_reset t _ _ he hf

/-- Existence with the reference trace is equivalent to the original
physical-cap existence question at the SAME positive304*k period.
This supplies no actual returning cap and no global nonexistence proof. -/
theorem reference_completion_exists_iff (k : Nat) (hk : 0<k) :
    (∃ R, ReturningRightCaps (304*k) R) ↔
      ∃ S, ReturningRightCaps (304*k) S ∧ ReferenceTrace k S := by
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨prependWord R,returning_right_caps_prepend_word k R hk hR,
      prepended_reference_trace k R hk hR⟩
  · rintro ⟨S,hS,_⟩
    exact ⟨S,hS⟩

#print axioms right_cap_prepend_word
#print axioms prepend_word_length
#print axioms returning_right_caps_prepend_word
#print axioms prepended_reference_trace
#print axioms reference_completion_exists_iff

end NeutralNineCap.EightBulkReferenceCompletionTransport
