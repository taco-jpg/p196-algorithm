import PrefixCloneObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K J : Nat}

/-- Finite refinement of an arbitrarily-long family has an arbitrarily-long
    fiber, provided the length test is downward closed. -/
theorem finite_cofinal_fiber {A : Type} (L : List A) (P : A → Nat → Prop)
    (mono : ∀ a m n, m≤n → P a n → P a m)
    (h : ∀ B, ∃ a ∈ L, P a B) : ∃ a ∈ L, ∀ B, P a B := by
  classical
  induction L with
  | nil => obtain ⟨a,ha,_⟩ := h 0; simp at ha
  | cons a L ih =>
    by_cases ha : ∀ B, P a B
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨b,hb⟩ := Classical.not_forall.mp ha
      have H : ∀ B, ∃ z ∈ L, P z B := by
        intro B
        obtain ⟨z,hz,hp⟩ := h (max B b)
        simp only [List.mem_cons] at hz
        rcases hz with rfl|hz
        · exact False.elim (hb (mono _ b _ (Nat.le_max_right B b) hp))
        · exact ⟨z,hz,mono z B _ (Nat.le_max_left B b) hp⟩
      obtain ⟨z,hz,hp⟩ := ih H
      exact ⟨z,by simp [hz],hp⟩

/-- Projection depends only on the reachable prefix run (not transition
    labels outside the physical alphabet). Arbitrary finite products are
    covered by taking their exact reachable-state representation. -/
def RunProjects (R : DFA K) (S : DFA N) (f : Fin K → Fin N) : Prop :=
  ∀ xs : List Nat, f (R.run R.start xs) = S.run S.start xs

def cellProject (f : Fin K → Fin N) (a : FinalCell K) : FinalCell N := (f a.1,a.2)

theorem cofinal_project (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (h : RunProjects R S f) (a b : FinalCell K) (he : CofinalLink R a b) :
    CofinalLink S (cellProject f a) (cellProject f b) := by
  intro B
  obtain ⟨u,v,hl,hu,hv,hua,huc,hvb,hvc⟩ := he B
  refine ⟨u,v,hl,hu,hv,?_,huc,?_,hvc⟩
  · rw [←h u.pairs,hua]; rfl
  · rw [←h v.pairs,hvb]; rfl

/-- An old cofinal edge always lifts to SOME refined cofinal edge.
    It need not lift from every old-source fiber. -/
theorem cofinal_refinement_lift (R : DFA K) (S : DFA N) (f : Fin K → Fin N)
    (h : RunProjects R S f) (a b : FinalCell N) (he : CofinalLink S a b) :
    ∃ x y : FinalCell K, cellProject f x=a ∧ cellProject f y=b ∧ CofinalLink R x y := by
  let P (i j : Fin K) (B : Nat) : Prop := ∃ u v : Word,
    Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    R.run R.start u.pairs=i ∧ u.center=slotCenter a.2.val ∧
    R.run R.start v.pairs=j ∧ v.center=slotCenter b.2.val ∧ f i=a.1 ∧ f j=b.1
  have hm : ∀ i j l m, l≤m → P i j m → P i j l := by
    intro i j l m hle hp
    obtain ⟨u,v,hl,hu,hv,hui,huc,hvj,hvc,hi,hj⟩ := hp
    exact ⟨u,v,hl,Nat.le_trans hle hu,Nat.le_trans hle hv,hui,huc,hvj,hvc,hi,hj⟩
  have H : ∀ B, ∃ i ∈ List.finRange K, ∃ j ∈ List.finRange K, P i j B := by
    intro B
    obtain ⟨u,v,hl,hu,hv,hua,huc,hvb,hvc⟩ := he B
    refine ⟨R.run R.start u.pairs,by exact List.mem_ofFn.mpr ⟨_,rfl⟩,R.run R.start v.pairs,by exact List.mem_ofFn.mpr ⟨_,rfl⟩,
      u,v,hl,hu,hv,rfl,huc,rfl,hvc,?_,?_⟩
    · rw [h u.pairs,hua]
    · rw [h v.pairs,hvb]
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber (List.finRange K)
    (fun i B => ∃ j ∈ List.finRange K, P i j B)
    (fun i l m hle hp => by obtain ⟨j,hj,hp⟩ := hp; exact ⟨j,hj,hm i j l m hle hp⟩) H
  obtain ⟨j,_,hj⟩ := finite_cofinal_fiber (List.finRange K) (P i) (hm i) hi
  obtain ⟨_,_,_,_,_,_,_,_,_,hai,hbj⟩ := hj 0
  refine ⟨(i,a.2),(j,b.2),Prod.ext hai rfl,Prod.ext hbj rfl,?_⟩
  intro B
  obtain ⟨u,v,hl,hu,hv,hui,huc,hvj,hvc,_,_⟩ := hj B
  exact ⟨u,v,hl,hu,hv,hui,huc,hvj,hvc⟩

/-- The exact missing condition for reusing an old rank certificate is
    a descending physical cofinal exit from EACH relevant refined cell.
    Extra terminal tests need not be included in the projection itself. -/
theorem cofinal_rank_refinement (R : DFA K) (M : DFA J)
    (f : Fin K → Fin N) (B limit : Nat) (r : FinalCell N → Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M R) (hobs : TailLanguageRefines R M B)
    (hback : ∀ x, r (cellProject f x)<limit → allowed R x=false ∨
      ∃ y, CofinalLink R x y ∧ r (cellProject f y)<r (cellProject f x)) :
    ∀ x, r (cellProject f x)<limit → ¬ LongAccepted R M B x :=
  cofinal_rank_blocks R M B (fun x => r (cellProject f x)) limit hc hs hsub hobs hback

/-- A finite path into a forbidden cell is the semantic notion of rank.
    Nonmembership is the greatest cofinal-closed allowed kernel. -/
inductive CofinalBad (R : DFA K) : FinalCell K → Prop where
  | denied {x} : allowed R x=false → CofinalBad R x
  | prior {x y} : CofinalLink R x y → CofinalBad R y → CofinalBad R x

theorem cofinal_bad_blocks (R : DFA K) (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hsub : Includes M R) (hobs : TailLanguageRefines R M B)
    {x : FinalCell K} (hb : CofinalBad R x) : ¬ LongAccepted R M B x := by
  induction hb with
  | denied h => intro hx; exact Bool.false_ne_true (h.symm.trans (long_allowed R M B _ hsub hx))
  | prior he _ ih => intro hx; exact ih (long_propagate R M B hc hs hobs _ _ he hx)

theorem cofinal_kernel_allowed (R : DFA K) (x : FinalCell K) (h : ¬ CofinalBad R x) :
    allowed R x=true := by
  cases he : allowed R x with
  | true => rfl
  | false => exact False.elim (h (CofinalBad.denied he))

theorem cofinal_kernel_closed (R : DFA K) (x y : FinalCell K)
    (h : ¬ CofinalBad R x) (he : CofinalLink R x y) : ¬ CofinalBad R y :=
  fun hy => h (CofinalBad.prior he hy)

theorem cofinal_kernel_greatest (R : DFA K) (P : FinalCell K → Prop)
    (ha : ∀ x, P x → allowed R x=true)
    (hc : ∀ x y, P x → CofinalLink R x y → P y) : ∀ x, P x → ¬ CofinalBad R x := by
  intro x hx hb
  induction hb with
  | denied hd => exact Bool.false_ne_true (hd.symm.trans (ha _ hx))
  | prior he _ ih => exact ih (hc _ _ hx he)

#print axioms finite_cofinal_fiber
#print axioms cofinal_project
#print axioms cofinal_refinement_lift
#print axioms cofinal_rank_refinement
#print axioms cofinal_bad_blocks
#print axioms cofinal_kernel_allowed
#print axioms cofinal_kernel_closed
#print axioms cofinal_kernel_greatest
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
