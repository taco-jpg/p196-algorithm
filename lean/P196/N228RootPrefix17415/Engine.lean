import P196.N152CarrySeparation.ShortRenewalGate
import P196.N76LiteralBridge.PeriodicAdapter

/-! A proof-only prefix computation. Every branch retains the actual suffix
carry through the existing literal-frame interface. An insufficient prefix
produces the empty prefix, so loss of information cannot become an exclusion.
No missing discovery journal is reconstructed or accepted as proof. -/
namespace N228RootPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def candidates (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P : List Nat) : List (List Nat) :=
  if f.targetLeft.length ≤ P.length then
    [0,1].filterMap (fun b =>
      if prefixOK f P b then
        some ((prefixFrame f P b).drop f.targetLeft.length)
      else none)
  else [[]]

def advance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (S : List (List Nat)) : List (List Nat) :=
  (S.flatMap (candidates f)).eraseDups

theorem prefixFrame_length (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P : List Nat) (b : Nat) :
    (prefixFrame f P b).length = P.length := by
  unfold prefixFrame
  simp only [List.length_zipWith,List.length_append,List.length_reverse,digits_length]
  omega

private theorem actual_prefix_ok (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T Z : List Nat)
    (h : Accept f (P++T) Z) (hl : f.targetLeft.length ≤ P.length) :
    prefixOK f P (exitCarry T.reverse f.highIn) = true := by
  have hg := h.2.1
  rw [List.reverse_append,exit_append] at hg
  have hw := take_window_prefix f P T
  have he := congrArg (List.take f.targetLeft.length) hw
  rw [List.take_take,Nat.min_eq_left hl,h.2.2.1] at he
  have hleft : (f.targetLeft ++ Z ++ f.targetRight).take f.targetLeft.length =
      f.targetLeft := by
    rw [List.append_assoc,List.take_left]
  rw [hleft] at he
  simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hg,he.symm⟩

private theorem eraseDups_loop_preserves_mem
    {α : Type} [BEq α] [LawfulBEq α] (x : α) (as : List α) :
    ∀ bs : List α, x ∈ as ∨ x ∈ bs → x ∈ List.eraseDups.loop as bs := by
  induction as with
  | nil =>
      intro bs h
      have hb : x ∈ bs := by simpa only [List.not_mem_nil, false_or] using h
      simpa only [List.eraseDups.loop, List.mem_reverse] using hb
  | cons a as ih =>
      intro bs h
      cases e : bs.elem a with
      | false =>
          rw [List.eraseDups.loop, e]
          apply ih
          rcases h with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (List.mem_cons.mpr (Or.inl h))
            · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem a h)
      | true =>
          rw [List.eraseDups.loop, e]
          apply ih
          rcases h with h | h
          · rcases List.mem_cons.mp h with h | h
            · subst x
              exact Or.inr (List.elem_iff.mp e)
            · exact Or.inl h
          · exact Or.inr h

private theorem eraseDups_preserves_mem
    {α : Type} [BEq α] [LawfulBEq α] {x : α} {as : List α}
    (h : x ∈ as) : x ∈ as.eraseDups := by
  exact eraseDups_loop_preserves_mem x as [] (Or.inl h)

/-- The computation transports a prefix of the same actual target word. -/
theorem advance_sound (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (S : List (List Nat)) (Q Z : List Nat)
    (geom : Geometry f) (hi : f.highIn ≤ 1)
    (hp : HasPrefix S Q) (h : Accept f Q Z) :
    HasPrefix (advance f S) Z := by
  obtain ⟨P,hP,T,rfl⟩ := hp
  by_cases hn : f.targetLeft.length ≤ P.length
  · let b := exitCarry T.reverse f.highIn
    have hb : b ≤ 1 := exit_bound T.reverse f.highIn hi
      (fun x hx => h.1 x (List.mem_append_right _ (List.mem_reverse.mp hx)))
    have hbm : b ∈ ([0,1] : List Nat) := by simp; omega
    have hok := actual_prefix_ok f P T Z h hn
    change prefixOK f P b = true at hok
    let U := (prefixFrame f P b).drop f.targetLeft.length
    have hsum : f.targetLeft.length + U.length = P.length := by
      simp only [U,List.length_drop,prefixFrame_length]
      omega
    have hleft : (prefixFrame f P b).take f.targetLeft.length = f.targetLeft := by
      have hparts := hok
      simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq] at hparts
      exact hparts.2
    have hcover : (prefixFrame f P b).take (f.targetLeft.length+U.length) =
        f.targetLeft++U := by
      rw [hsum,← prefixFrame_length f P b,List.take_length]
      calc
        prefixFrame f P b =
            (prefixFrame f P b).take f.targetLeft.length ++
            (prefixFrame f P b).drop f.targetLeft.length :=
          (List.take_append_drop _ _).symm
        _ = f.targetLeft++U := by rw [hleft]
    obtain ⟨V,hV⟩ := prefix_transfer f P T Z U geom h (by omega) hcover
    have hc : U ∈ candidates f P := by
      rw [candidates,if_pos hn]
      apply List.mem_filterMap.mpr
      exact ⟨b,hbm,by simp [hok,U]⟩
    have hm : U ∈ advance f S := by
      change U ∈ (S.flatMap (candidates f)).eraseDups
      apply eraseDups_preserves_mem
      exact List.mem_flatMap.mpr ⟨P,hP,hc⟩
    exact ⟨U,hm,V,hV⟩
  · have hc : ([] : List Nat) ∈ candidates f P := by
      simp [candidates,hn]
    have hm : ([] : List Nat) ∈ advance f S := by
      change ([] : List Nat) ∈ (S.flatMap (candidates f)).eraseDups
      apply eraseDups_preserves_mem
      exact List.mem_flatMap.mpr ⟨P,hP,hc⟩
    exact ⟨[],hm,Z,rfl⟩

def layers (S : List (List Nat)) : Nat → List (List Nat)
  | 0 => S
  | n+1 => advance (tableFrame n) (layers S n)

theorem layers_sound (n : Nat) (S : List (List Nat)) (Q : Nat → List Nat)
    (hp : HasPrefix S (Q 0)) :
    (∀ t, t<n → Geometry (tableFrame t)) →
    (∀ t, t<n → (tableFrame t).highIn ≤ 1) →
    (∀ t, t<n → Accept (tableFrame t) (Q t) (Q (t+1))) →
    HasPrefix (layers S n) (Q n) := by
  induction n with
  | zero =>
      intro geom hi hE
      simpa only [layers] using hp
  | succ n ih =>
      intro geom hi hE
      have hn := ih (fun t ht => geom t (by omega))
        (fun t ht => hi t (by omega)) (fun t ht => hE t (by omega))
      exact advance_sound (tableFrame n) (layers S n) (Q n) (Q (n+1))
        (geom n (by omega)) (hi n (by omega)) hn (hE n (by omega))

theorem geometry45 : ∀ t : Fin 45, Geometry (tableFrame t.val) := by
  decide +kernel

theorem high45 : ∀ t : Fin 45, (tableFrame t.val).highIn ≤ 1 := by
  decide +kernel

#print axioms advance_sound
#print axioms layers_sound
#print axioms geometry45
#print axioms high45
end N228RootPrefix17415
