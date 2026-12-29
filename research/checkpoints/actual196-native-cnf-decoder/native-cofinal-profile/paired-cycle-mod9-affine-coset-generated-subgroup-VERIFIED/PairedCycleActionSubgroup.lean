import PairedCycleMod9
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {N K L : Nat}

/-- Literal iteration of a fixed finite word. -/
def cycleRepeat (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => cycleRepeat xs n++xs

theorem cycleRepeat_segment (R : DFA N) (S : DFA K)
    {a : MixedNode N K} {xs ys : List Nat}
    (h : ExactPairedSegment R S a a xs ys) (n : Nat) :
    ExactPairedSegment R S a a (cycleRepeat xs n) (cycleRepeat ys n) := by
  induction n with
  | zero => exact ExactPairedSegment.nil _
  | succ n ih => exact exact_segment_append R S ih h

theorem cycleRepeat_run (G : DFA L) (s : Fin L) (xs : List Nat) (n : Nat) :
    G.run s (cycleRepeat xs n)=unaryLengthRun (fun z => G.run z xs) s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cycleRepeat,DFA.run_append,ih,unaryLengthRun]

theorem valid_word_action_injective (G : DFA L) (hG : AbelianLetterAction G)
    (xs : List Nat) (ha : ∀ q∈xs,q<19) :
    ∀ s t, G.run s xs=G.run t xs → s=t := by
  induction xs with
  | nil => intro s t he; exact he
  | cons q xs ih =>
    intro s t he
    rw [DFA.run_cons,DFA.run_cons] at he
    exact hG.1 q (ha q (by simp)) _ _ (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)) _ _ he)

/-- Common period across all states of a finite injective action. -/
theorem all_states_action_period (f : Fin L → Fin L) (hf : ∀ s t, f s=f t → s=t) :
    ∃ p, 0<p ∧ ∀ s, unaryLengthRun f s p=s := by
  let P (s : Fin L) (p : Nat) := unaryLengthRun f s p=s
  obtain ⟨p,hp,h⟩ := finite_common_positive_multiple (List.finRange L) P
    (fun s _ => unary_permutation_period f hf s)
    (fun s p hp k => unary_period_mul f s p k hp)
  exact ⟨p,hp,fun s => h s (List.mem_ofFn.mpr ⟨_,rfl⟩)⟩

/-- Actual exact closed paired segment realizes the ENTIRE action
    on each observer, not just a sampled starting state. -/
def PairedCycleAction (R : DFA N) (S : DFA K) (G : DFA L)
    (a : MixedNode N K) (f g : Fin L → Fin L) : Prop :=
  ∃ xs ys, ExactPairedSegment R S a a xs ys ∧
    (∀ s, G.run s xs=f s) ∧ (∀ s, G.run s ys=g s)

theorem paired_action_identity (R : DFA N) (S : DFA K) (G : DFA L)
    (a : MixedNode N K) : PairedCycleAction R S G a id id :=
  ⟨[],[],ExactPairedSegment.nil _,fun _ => rfl,fun _ => rfl⟩

theorem paired_action_comp (R : DFA N) (S : DFA K) (G : DFA L)
    (a : MixedNode N K) {f g h k : Fin L → Fin L}
    (h1 : PairedCycleAction R S G a f g) (h2 : PairedCycleAction R S G a h k) :
    PairedCycleAction R S G a (h∘f) (k∘g) := by
  obtain ⟨xs,ys,hp,hx,hy⟩ := h1
  obtain ⟨u,v,hp',hu,hv⟩ := h2
  refine ⟨xs++u,ys++v,exact_segment_append R S hp hp',?_,?_⟩
  · intro s
    rw [DFA.run_append,hx,hu]; rfl
  · intro s
    rw [DFA.run_append,hy,hv]; rfl

theorem cycleRepeat_inverse_word (G : DFA L) (xs : List Nat) (m : Nat) (hm : 0<m)
    (hp : ∀ s, unaryLengthRun (fun z => G.run z xs) s m=s) (s : Fin L) :
    G.run (G.run s xs) (cycleRepeat xs (m-1))=s ∧
    G.run (G.run s (cycleRepeat xs (m-1))) xs=s := by
  have h1 := unary_power_add (fun z => G.run z xs) s 1 (m-1)
  have h2 := unary_power_add (fun z => G.run z xs) s (m-1) 1
  rw [show 1+(m-1)=m by omega,hp] at h1
  rw [show m-1+1=m by omega,hp] at h2
  change s=unaryLengthRun (fun z => G.run z xs) (G.run s xs) (m-1) at h1
  change s=G.run (unaryLengthRun (fun z => G.run z xs) s (m-1)) xs at h2
  rw [cycleRepeat_run,cycleRepeat_run]
  exact ⟨h1.symm,h2.symm⟩

/-- Inverse action realized by a genuine literal positive-power loop
    (possibly zero copies when the exponent is one). No formal inverse
    letters are inserted. Uses only finite permutation-letter action. -/
theorem paired_action_inverse (R : DFA N) (S : DFA K) (G : DFA L)
    (a : MixedNode N K) (hG : AbelianLetterAction G)
    {f g : Fin L → Fin L} (h : PairedCycleAction R S G a f g) :
    ∃ f' g' : Fin L → Fin L, PairedCycleAction R S G a f' g' ∧
      (∀ s, f' (f s)=s ∧ f (f' s)=s) ∧ (∀ s, g' (g s)=s ∧ g (g' s)=s) := by
  obtain ⟨xs,ys,he,hx,hy⟩ := h
  have hv := exact_segment_alphabet R S he
  obtain ⟨p,hp,hpall⟩ := all_states_action_period (fun z => G.run z xs)
    (valid_word_action_injective G hG xs hv.1)
  obtain ⟨q,hq,hqall⟩ := all_states_action_period (fun z => G.run z ys)
    (valid_word_action_injective G hG ys hv.2)
  let m := p*q
  have hm : 0<m := Nat.mul_pos hp hq
  have hxper : ∀ s, unaryLengthRun (fun z => G.run z xs) s m=s :=
    fun s => unary_period_mul _ _ p q (hpall s)
  have hyper : ∀ s, unaryLengthRun (fun z => G.run z ys) s m=s := by
    intro s
    change unaryLengthRun (fun z => G.run z ys) s (p*q)=s
    rw [Nat.mul_comm]
    exact unary_period_mul _ _ q p (hqall s)
  let f' := fun z => G.run z (cycleRepeat xs (m-1))
  let g' := fun z => G.run z (cycleRepeat ys (m-1))
  refine ⟨f',g',⟨_,_,cycleRepeat_segment R S he (m-1),fun _ => rfl,fun _ => rfl⟩,?_,?_⟩
  · intro s
    dsimp [f']
    rw [←hx s,←hx (G.run s (cycleRepeat xs (m-1)))]
    exact cycleRepeat_inverse_word G xs m hm hxper s
  · intro s
    dsimp [g']
    rw [←hy s,←hy (G.run s (cycleRepeat ys (m-1)))]
    exact cycleRepeat_inverse_word G ys m hm hyper s

def anchorGenIn (i : Fin 4) : List Nat :=
  if i=0 then [3,0] else if i=1 then [4,0] else if i=2 then [1,2,0] else [2,2,0]
def anchorGenOut (i : Fin 4) : List Nat :=
  if i=0 then [3,3] else if i=1 then [4,4] else if i=2 then [1,3,2] else [2,4,2]

theorem anchor_generator_segment (i : Fin 4) :
    ExactPairedSegment hcProfile hcProfile h3iNode12 h3iNode12 (anchorGenIn i) (anchorGenOut i) := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by have := i.isLt; omega
  rcases hi with rfl|rfl|rfl|rfl
  · simpa only [anchorGenIn,anchorGenOut,if_pos rfl,List.nil_append] using
      ExactPairedSegment.snoc (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h3iArc15) h34ArcS3b
  · have he : (1 : Fin 4)≠0 := by decide
    simpa only [anchorGenIn,anchorGenOut,if_neg he,if_pos rfl,List.nil_append] using
      ExactPairedSegment.snoc (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h34ArcS4a) h34ArcS4b
  · have he0 : (2 : Fin 4)≠0 := by decide
    have he1 : (2 : Fin 4)≠1 := by decide
    simpa only [anchorGenIn,anchorGenOut,if_neg he0,if_neg he1,if_pos rfl,List.nil_append] using
      ExactPairedSegment.snoc (ExactPairedSegment.snoc
        (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h34ArcT3a) h34ArcT3b) h34ArcT3c
  · have he0 : (3 : Fin 4)≠0 := by decide
    have he1 : (3 : Fin 4)≠1 := by decide
    have he2 : (3 : Fin 4)≠2 := by decide
    simpa only [anchorGenIn,anchorGenOut,if_neg he0,if_neg he1,if_neg he2,List.nil_append] using
      ExactPairedSegment.snoc (ExactPairedSegment.snoc
        (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h34ArcT4a) h34ArcT4b) h34ArcT3c

/-- Algebraic subgroup generated by the FOUR explicitly checked paired
    cycles; operation is composition of source and target actions. The
    inverse rule requires actual two-sided inverse equations. -/
inductive FourAnchorGenerated (G : DFA L) : (Fin L → Fin L) → (Fin L → Fin L) → Prop
  | one : FourAnchorGenerated G id id
  | generator (i : Fin 4) :
      FourAnchorGenerated G (fun s => G.run s (anchorGenIn i)) (fun s => G.run s (anchorGenOut i))
  | comp {f g h k} : FourAnchorGenerated G f g → FourAnchorGenerated G h k →
      FourAnchorGenerated G (h∘f) (k∘g)
  | inv {f g f' g'} : FourAnchorGenerated G f g →
      (∀ s, f' (f s)=s ∧ f (f' s)=s) → (∀ s, g' (g s)=s ∧ g (g' s)=s) →
      FourAnchorGenerated G f' g'

/-- Every action in the specified generated subgroup is physically
    realizable as a concatenation of literal original paired loops.
    Arbitrary actions outside that generated subgroup are NOT asserted. -/
theorem four_anchor_generated_realized (G : DFA L) (hG : AbelianLetterAction G)
    {f g : Fin L → Fin L} (h : FourAnchorGenerated G f g) :
    PairedCycleAction hcProfile hcProfile G h3iNode12 f g := by
  induction h with
  | one => exact paired_action_identity _ _ _ _
  | generator i =>
    exact ⟨_,_,anchor_generator_segment i,fun _ => rfl,fun _ => rfl⟩
  | comp _ _ ih1 ih2 => exact paired_action_comp _ _ _ _ ih1 ih2
  | @inv f g f' g' _ hf hg ih =>
    obtain ⟨F,H,hr,hF,hH⟩ := paired_action_inverse _ _ G _ hG ih
    have hfe : f'=F := funext (fun s => by
      calc f' s = f' (f (F s)) := by rw [(hF s).2]
           _ = F s := (hf (F s)).1)
    have hge : g'=H := funext (fun s => by
      calc g' s = g' (g (H s)) := by rw [(hH s).2]
           _ = H s := (hg (H s)).1)
    rw [hfe,hge]
    exact hr

/-- Exact returning segment, whatever its length or observer action,
    embeds in the earlier actual-source to alternate family. -/
theorem anchor_segment_family {xs ys : List Nat}
    (h : ExactPairedSegment hcProfile hcProfile h3iNode12 h3iNode12 xs ys) :
    H3RFamily
      (fun n => ⟨(([10,18,0,0]++xs)++List.replicate n 0)++[3],slotCenter 0⟩)
      (fun n => ⟨(([1,10,9,0]++ys)++List.replicate n 0)++[3],slotCenter 4⟩)
      h3iPred h3iAlt := by
  intro n
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc11
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc12
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc13
  have t5 := exact_segment_extend hcProfile hcProfile h t4
  have t6 := h3r_repeat_unit t5 h3iArc14 n
  have t7 := mixed_trace_more hcProfile hcProfile t6 h3iArc15
  have ht : MixedTrace hcProfile hcProfile h3iNode13
    ((([10,18,0,0]++xs)++List.replicate n 0)++[3])
    ((([1,10,9,0]++ys)++List.replicate n 0)++[3]) := by
    simpa only [List.append_assoc,List.append_nil] using t7
  obtain ⟨hl,hx,hy⟩ := h3r_finish ht (0 : Fin 11) h3iRow h3i_finAltOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

/-- For the specified generated subgroup, exact original physical
    cofinal families have a realization of the entire inserted pair
    action, followed by the literal zero pump. The remaining zero
    phase may be selected by the already verified synchronized period
    constructor; no all-state coverage assertion for arbitrary G. -/
theorem four_generated_family_realization (G : DFA L) (hG : AbelianLetterAction G)
    {f g : Fin L → Fin L} (h : FourAnchorGenerated G f g) :
    ∃ xs ys, (∀ s, G.run s xs=f s) ∧ (∀ s, G.run s ys=g s) ∧
      H3RFamily
        (fun n => ⟨(([10,18,0,0]++xs)++List.replicate n 0)++[3],slotCenter 0⟩)
        (fun n => ⟨(([1,10,9,0]++ys)++List.replicate n 0)++[3],slotCenter 4⟩)
        h3iPred h3iAlt := by
  obtain ⟨xs,ys,he,hx,hy⟩ := four_anchor_generated_realized G hG h
  exact ⟨xs,ys,hx,hy,anchor_segment_family he⟩

#print axioms cycleRepeat
#print axioms cycleRepeat_segment
#print axioms cycleRepeat_run
#print axioms valid_word_action_injective
#print axioms all_states_action_period
#print axioms PairedCycleAction
#print axioms paired_action_identity
#print axioms paired_action_comp
#print axioms cycleRepeat_inverse_word
#print axioms paired_action_inverse
#print axioms anchorGenIn
#print axioms anchorGenOut
#print axioms anchor_generator_segment
#print axioms FourAnchorGenerated
#print axioms four_anchor_generated_realized
#print axioms anchor_segment_family
#print axioms four_generated_family_realization
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
