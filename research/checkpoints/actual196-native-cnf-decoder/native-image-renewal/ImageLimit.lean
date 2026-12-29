import ImageRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N : Nat}
inductive Reach : Word → Prop
  | seed : Reach ⟨[7],some 18⟩
  | next {u v : Word} : Reach u → Link u v → Reach v
def iterCount (N : Nat) : Nat → Nat
  | 0 => N
  | t+1 => count (iterCount N t)
def iterImage (M : DFA N) : (t : Nat) → DFA (iterCount N t)
  | 0 => M
  | t+1 => image (iterImage M t)
theorem reach_preserved {M : DFA N} (h : Includes (image M) M) {w : Word} (hw : Reach w) :
    M.accepts w := by
  induction hw with
  | seed => exact h _ (seed_image M)
  | next _ hl ih => exact h _ ((exact_image M _).2 (Or.inr ⟨_,ih,hl⟩))
theorem long_image_reachable (M : DFA N) (t : Nat) (w : Word) (hi : rank w < t)
    (hw : (iterImage M t).accepts w) : Reach w := by
  induction t generalizing w with
  | zero => omega
  | succ t ih =>
    change (image (iterImage M t)).accepts w at hw
    rcases (exact_image _ _).1 hw with rfl | ⟨u,hu,hl⟩
    · exact Reach.seed
    · exact Reach.next (ih u (by have h := rank_link hl; omega) hu) hl
theorem reach_every_image (M : DFA N) (h : ∀ w, Reach w → M.accepts w)
    (t : Nat) (w : Word) (hw : Reach w) : (iterImage M t).accepts w := by
  induction t generalizing w with
  | zero => exact h w hw
  | succ t ih =>
    change (image (iterImage M t)).accepts w
    apply (exact_image _ _).2
    cases hw with
    | seed => exact Or.inl rfl
    | next hu hl => exact Or.inr ⟨_,ih _ hu,hl⟩
theorem rank_stabilizes (M : DFA N) (h : ∀ w, Reach w → M.accepts w)
    (t : Nat) (w : Word) (hi : rank w < t) :
    (iterImage M t).accepts w ↔ Reach w :=
  ⟨long_image_reachable M t w hi,reach_every_image M h t w⟩
theorem postfixed_no_spurious (M : DFA N) (h : Includes M (image M)) (w : Word)
    (hw : M.accepts w) : Reach w := by
  have hh (t : Nat) : Includes M (iterImage M t) := by
    induction t with
    | zero => exact fun _ ha => ha
    | succ t ih => exact fun v hv => image_mono ih v (h v hv)
  exact long_image_reachable M (rank w+1) w (by omega) (hh _ w hw)
theorem exact_fixedpoint (M : DFA N) :
    (Includes (image M) M ∧ Includes M (image M)) ↔ ∀ w, M.accepts w ↔ Reach w := by
  constructor
  · rintro ⟨ha,hb⟩ w
    exact ⟨postfixed_no_spurious M hb w,reach_preserved ha⟩
  · intro h
    constructor
    · intro w hw
      rcases (exact_image M w).1 hw with rfl | ⟨u,hu,hl⟩
      · exact (h _).2 Reach.seed
      · exact (h _).2 (Reach.next ((h _).1 hu) hl)
    · intro w hw
      apply (exact_image M w).2
      have hr := (h w).1 hw
      cases hr with
      | seed => exact Or.inl rfl
      | next hu hl => exact Or.inr ⟨_,(h _).2 hu,hl⟩
#print axioms reach_preserved
#print axioms long_image_reachable
#print axioms reach_every_image
#print axioms rank_stabilizes
#print axioms postfixed_no_spurious
#print axioms exact_fixedpoint
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
