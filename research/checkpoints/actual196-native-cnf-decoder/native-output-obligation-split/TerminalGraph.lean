import RepairJoint
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace TerminalGraph
variable {N : Nat}
abbrev JointCell (N : Nat) := Fin 45 × Fin N × Fin N
abbrev FinalCell (N : Nat) := Fin N × Fin 11
def origin (S : DFA N) : JointCell N := (0,S.start,S.start)
def arc (S : DFA N) (a : JointCell N) (q : Nat) (r : Nat × Nat) : Option (JointCell N) :=
  if h : r.1 < 45 then some (⟨r.1,h⟩,S.step a.2.1 q,S.step a.2.2 r.2) else none
def succ (S : DFA N) (a : JointCell N) : List (JointCell N) :=
  (List.finRange 19).flatMap fun q => (stepRows a.1.val q.val).filterMap (arc S a q.val)
theorem succ_iff (S : DFA N) (a b : JointCell N) :
    b ∈ succ S a ↔ ∃ q < 19, ∃ r ∈ stepRows a.1.val q,
      r.1 = b.1.val ∧ S.step a.2.1 q = b.2.1 ∧ S.step a.2.2 r.2 = b.2.2 := by
  constructor
  · intro h
    obtain ⟨q,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hm
    unfold arc at he
    split at he
    next hh =>
      simp only [Option.some.injEq] at he
      subst b
      exact ⟨q.val,q.isLt,r,hr,rfl,rfl,rfl⟩
    next _ => contradiction
  · rintro ⟨q,hq,r,hr,he,ha,hb⟩
    apply List.mem_flatMap.mpr
    refine ⟨⟨q,hq⟩,inRange _,List.mem_filterMap.mpr ⟨r,hr,?_⟩⟩
    have hj : r.1<45 := by rw [he]; exact b.1.isLt
    simp only [arc,dif_pos hj,Option.some.injEq]
    exact Prod.ext (Fin.ext he) (Prod.ext ha hb)
def joints (N : Nat) : List (JointCell N) :=
  (List.finRange 45).flatMap fun i => (List.finRange N).flatMap fun a =>
    (List.finRange N).map fun b => (i,a,b)
theorem all_joints (a : JointCell N) : a ∈ joints N :=
  List.mem_flatMap.mpr ⟨a.1,inRange _,List.mem_flatMap.mpr
    ⟨a.2.1,inRange _,List.mem_map.mpr ⟨a.2.2,inRange _,rfl⟩⟩⟩
def jointsReached (S : DFA N) : List (JointCell N) :=
  ProductTest.Sparse.fast (succ S) (joints N).length [origin S]
abbrev Reach (S : DFA N) := ProductTest.Saturate.Walk (fun a b => decide (b ∈ succ S a)) (origin S)
theorem jointsReached_iff (S : DFA N) (a : JointCell N) :
    a ∈ jointsReached S ↔ Reach S a := by
  rw [jointsReached,ProductTest.Sparse.fast_exact]
  exact (ProductTest.Sparse.iterate_iff (joints N) all_joints
    (fun a b => decide (b ∈ succ S a)) (succ S) (fun _ _ => by simp)
    (origin S) a _).trans (ProductTest.Saturate.full_iff (joints N) all_joints _ _ _)
def terminalArc (S : DFA N) (a : JointCell N) (z : Fin 11) (r : FinishRow) :
    Option (FinalCell N × FinalCell N) :=
  if h : r.slot < 11 then some ((a.2.1,z),(S.run a.2.2 r.extra.toList,⟨r.slot,h⟩)) else none
def termOut (S : DFA N) (a : JointCell N) : List (FinalCell N × FinalCell N) :=
  (List.finRange 11).flatMap fun z => (finishRows a.1.val z.val).filterMap (terminalArc S a z)
def links (S : DFA N) : List (FinalCell N × FinalCell N) :=
  (jointsReached S).flatMap (termOut S)
theorem links_iff (S : DFA N) (x y : FinalCell N) :
    (x,y) ∈ links S ↔ ∃ a : JointCell N, Reach S a ∧
      ∃ r ∈ finishRows a.1.val x.2.val,
        a.2.1 = x.1 ∧ S.run a.2.2 r.extra.toList = y.1 ∧ r.slot = y.2.val := by
  constructor
  · intro h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hz
    unfold terminalArc at he
    split at he
    next hh =>
      simp only [Option.some.injEq] at he
      have hx : (a.2.1,z) = x := congrArg Prod.fst he
      have hy : (S.run a.2.2 r.extra.toList, (⟨r.slot,hh⟩ : Fin 11)) = y := congrArg Prod.snd he
      subst x; subst y
      exact ⟨a,(jointsReached_iff S a).1 ha,r,hr,rfl,rfl,rfl⟩
    next _ => contradiction
  · rintro ⟨a,ha,r,hr,hx,hy,hz⟩
    apply List.mem_flatMap.mpr
    refine ⟨a,(jointsReached_iff S a).2 ha,List.mem_flatMap.mpr ⟨x.2,inRange _,?_⟩⟩
    apply List.mem_filterMap.mpr
    have hb : r.slot < 11 := by rw [hz]; exact y.2.isLt
    exact ⟨r,hr,by simp only [terminalArc,dif_pos hb,Option.some.injEq]; exact Prod.ext (Prod.ext hx rfl) (Prod.ext hy (Fin.ext hz))⟩
theorem native_contains_reach (S : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (x : Nat → Nat → Fin N → Fin N → Prop) (h : NativeClosureRows S rc x)
    (a : JointCell N) (ha : Reach S a) : rc a.1.val a.2.1 a.2.2 := by
  induction ha with
  | start => exact h.initial
  | @more a b _ he ih =>
    obtain ⟨q,hq,r,hr,hi,ha,hb⟩ := (succ_iff S _ _).1 (of_decide_eq_true he)
    have h1 := h.input a.1.val a.1.isLt q hq (List.ne_nil_of_mem hr) _ _ _ ih ha
    have h2 := h.edge a.1.val a.1.isLt q hq r hr _ _ _ h1 hb
    rwa [hi] at h2
theorem closure_links (S : DFA N) (hc : Closed S) :
    ∀ x y : FinalCell N, (x,y) ∈ links S →
      S.final x.1 (slotCenter x.2.val) = true → S.final y.1 (slotCenter y.2.val) = true := by
  obtain ⟨rc,xr,hn⟩ := closed_native_closure_witness S hc
  intro x y he hf
  obtain ⟨a,ha,r,hr,hx,hy,hz⟩ := (links_iff S x y).1 he
  have hr' := native_contains_reach S rc xr hn a ha
  rw [←hx] at hf
  have ht := hn.terminal _ a.1.isLt _ x.2.isLt r hr _ _ hr' hf
  rwa [hy,hz] at ht
theorem links_closure (S : DFA N) (h : ∀ x y : FinalCell N, (x,y) ∈ links S →
    S.final x.1 (slotCenter x.2.val) = true → S.final y.1 (slotCenter y.2.val) = true) : Closed S := by
  apply (closed_iff_native S).2
  let rc : Nat → Fin N → Fin N → Prop := fun i a b => ∃ hi : i<45, Reach S (⟨i,hi⟩,a,b)
  let xr : Nat → Nat → Fin N → Fin N → Prop :=
    fun i q p b => ∃ a, rc i a b ∧ S.step a q = p
  refine ⟨rc,xr,⟨?_,?_,?_,?_⟩⟩
  · exact ⟨by decide,ProductTest.Saturate.Walk.start⟩
  · intro i hi q hq hnon a b p hr hp
    exact ⟨a,hr,hp⟩
  · intro i hi q hq r hr p b p' hx hp
    obtain ⟨a,⟨hi',ha⟩,hd⟩ := hx
    have hj := (native_step_rows_sound i q hi hq r hr).1.2
    refine ⟨hj,ProductTest.Saturate.Walk.more ha ?_⟩
    exact decide_eq_true ((succ_iff S _ _).2 ⟨q,hq,r,hr,rfl,hd,hp⟩)
  · intro i hi z hz r hr a b hrc hf
    obtain ⟨hi',ha⟩ := hrc
    have hr' := (native_finish_rows_sound i z hi hz r hr).1
    let x : FinalCell N := (a,⟨z,hz⟩)
    let y : FinalCell N := (S.run b r.extra.toList,⟨r.slot,hr'⟩)
    exact h x y ((links_iff S x y).2 ⟨(⟨i,hi'⟩,a,b),ha,r,hr,rfl,rfl,rfl⟩) hf
theorem closed_iff_links (S : DFA N) : Closed S ↔
    ∀ x y : FinalCell N, (x,y) ∈ links S →
    S.final x.1 (slotCenter x.2.val) = true → S.final y.1 (slotCenter y.2.val) = true :=
  ⟨closure_links S,links_closure S⟩
#print axioms succ_iff
#print axioms all_joints
#print axioms jointsReached_iff
#print axioms links_iff
#print axioms native_contains_reach
#print axioms closure_links
#print axioms links_closure
#print axioms closed_iff_links
end TerminalGraph
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
