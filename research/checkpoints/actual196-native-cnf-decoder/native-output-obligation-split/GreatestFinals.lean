import TerminalGraph
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N : Nat}
def finalCells (N : Nat) : List (FinalCell N) :=
  (List.finRange N).flatMap fun a => (List.finRange 11).map fun z => (a,z)
theorem all_finalCells (a : FinalCell N) : a ∈ finalCells N :=
  List.mem_flatMap.mpr ⟨a.1,inRange _,List.mem_map.mpr ⟨a.2,inRange _,rfl⟩⟩
def vertices (N : Nat) : List (Option (FinalCell N)) := none :: (finalCells N).map some
theorem all_vertices (a : Option (FinalCell N)) : a ∈ vertices N := by
  cases a with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,all_finalCells _,rfl⟩)
def reverseSucc (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool) :
    Option (FinalCell N) → List (Option (FinalCell N))
  | none => ((finalCells N).filter fun a => !(allowed a)).map some
  | some b => ls.filterMap fun (a,c) => if b=c then some (some a) else none
theorem reverse_none (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : Option (FinalCell N)) : a ∈ reverseSucc ls allowed none ↔
      ∃ x, a = some x ∧ allowed x = false := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    exact ⟨x,he.symm,by simpa using (List.mem_filter.mp hx).2⟩
  · rintro ⟨x,rfl,hx⟩
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨all_finalCells x,by simp [hx]⟩,rfl⟩
theorem reverse_some (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : Option (FinalCell N)) (b : FinalCell N) :
    a ∈ reverseSucc ls allowed (some b) ↔ ∃ x, a = some x ∧ (x,b) ∈ ls := by
  constructor
  · intro h
    obtain ⟨⟨x,c⟩,hm,he⟩ := List.mem_filterMap.mp h
    dsimp at he
    split at he
    next h =>
      subst c
      exact ⟨x,(Option.some.inj he).symm,hm⟩
    next _ => contradiction
  · rintro ⟨x,rfl,hm⟩
    exact List.mem_filterMap.mpr ⟨(x,b),hm,by simp⟩
inductive Blocked (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool) : FinalCell N → Prop
  | bad {a : FinalCell N} : allowed a = false → Blocked ls allowed a
  | predecessor {a b : FinalCell N} : (a,b) ∈ ls → Blocked ls allowed b → Blocked ls allowed a
def blockWalk (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool) :=
  ProductTest.Saturate.Walk (fun a b => decide (b ∈ reverseSucc ls allowed a)) none
theorem walk_blocked (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : Option (FinalCell N)) (h : blockWalk ls allowed a) :
    a = none ∨ ∃ x, a = some x ∧ Blocked ls allowed x := by
  induction h with
  | start => exact Or.inl rfl
  | @more a b _ he ih =>
    have hm := of_decide_eq_true he
    rcases ih with rfl|⟨x,rfl,hx⟩
    · obtain ⟨y,hy,hf⟩ := (reverse_none ls allowed b).1 hm
      exact Or.inr ⟨y,hy,Blocked.bad hf⟩
    · obtain ⟨y,hy,hr⟩ := (reverse_some ls allowed b x).1 hm
      exact Or.inr ⟨y,hy,Blocked.predecessor hr hx⟩
theorem blocked_walk (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : FinalCell N) (h : Blocked ls allowed a) : blockWalk ls allowed (some a) := by
  induction h with
  | bad hf =>
    exact ProductTest.Saturate.Walk.more ProductTest.Saturate.Walk.start (decide_eq_true ((reverse_none ls allowed _).2 ⟨_,rfl,hf⟩))
  | predecessor he _ ih =>
    exact ProductTest.Saturate.Walk.more ih (decide_eq_true ((reverse_some ls allowed _ _).2 ⟨_,rfl,he⟩))
def blockedList (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool) :
    List (Option (FinalCell N)) :=
  ProductTest.Sparse.fast (reverseSucc ls allowed) (vertices N).length [none]
theorem blockedList_iff (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : FinalCell N) : some a ∈ blockedList ls allowed ↔ Blocked ls allowed a := by
  rw [blockedList,ProductTest.Sparse.fast_exact]
  let e := fun a b => decide (b ∈ reverseSucc ls allowed a)
  have h := (ProductTest.Sparse.iterate_iff (vertices N) all_vertices e (reverseSucc ls allowed)
    (fun _ _ => by simp [e]) none (some a) (vertices N).length).trans
    (ProductTest.Saturate.full_iff (vertices N) all_vertices e none (some a))
  rw [h]
  constructor
  · intro hw
    rcases walk_blocked ls allowed _ hw with hf|⟨x,he,hx⟩
    · contradiction
    · have hh := Option.some.inj he
      subst x
      exact hx
  · exact blocked_walk ls allowed a
def greatest (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : FinalCell N) : Bool := !(decide (some a ∈ blockedList ls allowed))
theorem greatest_iff (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : FinalCell N) : greatest ls allowed a = true ↔ ¬ Blocked ls allowed a := by
  simp [greatest,blockedList_iff]
theorem greatest_allowed (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a : FinalCell N) (h : greatest ls allowed a = true) : allowed a = true := by
  cases ha : allowed a with
  | true => rfl
  | false => exact False.elim (((greatest_iff ls allowed a).1 h) (Blocked.bad ha))
theorem greatest_closed (ls : List (FinalCell N × FinalCell N)) (allowed : FinalCell N → Bool)
    (a b : FinalCell N) (he : (a,b) ∈ ls) (ha : greatest ls allowed a = true) :
    greatest ls allowed b = true :=
  (greatest_iff ls allowed b).2 (fun hb => ((greatest_iff ls allowed a).1 ha) (Blocked.predecessor he hb))
theorem greatest_maximal (ls : List (FinalCell N × FinalCell N)) (allowed F : FinalCell N → Bool)
    (hsub : ∀ a, F a = true → allowed a = true)
    (hc : ∀ a b, (a,b) ∈ ls → F a = true → F b = true)
    (a : FinalCell N) (ha : F a = true) : greatest ls allowed a = true := by
  apply (greatest_iff ls allowed a).2
  intro h
  induction h with
  | bad hb => exact Bool.false_ne_true (hb.symm.trans (hsub _ ha))
  | predecessor he _ ih => exact ih (hc _ _ he ha)
def overlay (S : DFA N) (F : FinalCell N → Bool) : DFA N where
  positive := S.positive
  step := S.step
  final a c := if hc : CenterValid c then F (a,⟨centerCode c,centerCode_lt c hc⟩) else false
theorem slot_roundtrip (z : Fin 11) : centerCode (slotCenter z.val) = z.val := by
  by_cases hz : z.val=0
  · simp [slotCenter,hz]
  · simp [slotCenter,hz,centerCode]
    omega
theorem overlay_final (S : DFA N) (F : FinalCell N → Bool) (a : FinalCell N) :
    (overlay S F).final a.1 (slotCenter a.2.val) = F a := by
  have hc : CenterValid (slotCenter a.2.val) := decodeCenter_valid a.2
  simp only [overlay,dif_pos hc]
  congr 1
  exact Prod.ext rfl (Fin.ext (slot_roundtrip a.2))
theorem overlay_links (S : DFA N) (F : FinalCell N → Bool) : links (overlay S F) = links S := rfl
theorem overlay_closed_iff (S : DFA N) (F : FinalCell N → Bool) : Closed (overlay S F) ↔
    ∀ a b, (a,b) ∈ links S → F a = true → F b = true := by
  rw [closed_iff_links,overlay_links]
  simp only [overlay_final]
def allowed (S : DFA N) (a : FinalCell N) : Bool := S.final a.1 (slotCenter a.2.val)
theorem overlay_sub (S : DFA N) (F : FinalCell N → Bool) (h : ∀ a, F a = true → allowed S a = true) :
    Includes (overlay S F) S := by
  intro w hw
  change (overlay S F).final (S.run S.start w.pairs) w.center = true at hw
  change (if hc : CenterValid w.center then F (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt w.center hc⟩) else false) = true at hw
  by_cases hc : CenterValid w.center
  · simp only [dif_pos hc] at hw
    have hh := h (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt w.center hc⟩) hw
    unfold allowed at hh
    simp only [slot_code _ hc] at hh
    exact hh
  · simp [hc] at hw
def greatestRepair (S : DFA N) : DFA N := overlay S (greatest (links S) (allowed S))
theorem greatestRepair_closed (S : DFA N) : Closed (greatestRepair S) :=
  (overlay_closed_iff S _).2 (greatest_closed _ _)
theorem greatestRepair_sub (S : DFA N) : Includes (greatestRepair S) S :=
  overlay_sub S _ (greatest_allowed _ _)
theorem greatestRepair_image_safe (S : DFA N) (h : Safe (image S)) : Safe (image (greatestRepair S)) := by
  intro L q ha hm
  exact h L q ha (image_mono (greatestRepair_sub S) _ hm)
theorem greatestRepair_pass (S : DFA N) (hs : Safe (image S))
    (hseed : (greatestRepair S).accepts ⟨[7],some 18⟩) :
    checkSparseRepair (greatestRepair S) = true := by
  rw [checkSparseRepair_eq,checkRepair_iff]
  exact ⟨greatestRepair_closed S,hseed,greatestRepair_image_safe S hs⟩
theorem greatestRepair_max (S : DFA N) (F : FinalCell N → Bool)
    (hsub : ∀ a, F a = true → allowed S a = true) (hc : Closed (overlay S F)) :
    Includes (overlay S F) (greatestRepair S) := by
  intro w hw
  change (overlay S F).final (S.run S.start w.pairs) w.center = true at hw
  change (if hc : CenterValid w.center then F (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt w.center hc⟩) else false) = true at hw
  change (if hc : CenterValid w.center then greatest (links S) (allowed S)
    (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt w.center hc⟩) else false) = true
  by_cases hv : CenterValid w.center
  · simp only [dif_pos hv] at hw ⊢
    exact greatest_maximal _ _ F hsub ((overlay_closed_iff S F).1 hc) _ hw
  · simp [hv] at hw
#print axioms all_finalCells
#print axioms reverse_none
#print axioms reverse_some
#print axioms blockedList_iff
#print axioms greatest_iff
#print axioms greatest_allowed
#print axioms greatest_closed
#print axioms greatest_maximal
#print axioms overlay_final
#print axioms overlay_links
#print axioms overlay_closed_iff
#print axioms overlay_sub
#print axioms greatestRepair_closed
#print axioms greatestRepair_sub
#print axioms greatestRepair_image_safe
#print axioms greatestRepair_pass
#print axioms greatestRepair_max
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
