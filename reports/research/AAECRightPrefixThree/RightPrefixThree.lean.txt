import P196.UniformCapPrefixGraph.Physical
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Three free coefficients of a right cap, with one actual omitted-suffix
reverse carry. The existing two-cell predicate and its physical theorem are
reused unchanged. The longer finite window is obtained with the existing
RenewalPrefixBarrier.take_window_prefix theorem; no normalization-prefix
soundness proof is copied here.

This is a necessary prefix relaxation, not an accepted whole-cap predicate.
The moving frame retains the actual fourth source coefficient. All source
and target rows in the physical theorem remain the original words.
-/
namespace N76RightPrefixThree
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Exact raw finite prefix, normalized from both ends. The low inlet and
the artificial high pad are the same ones as in the physical right frame.
For a stationary frame e is absent; for a moving frame it is the actual
fourth free source coefficient. -/
def rawPrefix3 (H m : Bool) (u a b q e beta : Nat) : List Nat :=
  let P := if m then [u,u,a,b,q,e] else [u,u,a,b,q]
  let d := (u+u/10)%10
  List.zipWith (·+·) (digits P (u/10))
    (List.replicate (if H then 1 else 0) d ++ (digits P.reverse beta).reverse)

/-- Three target free coefficients after the actual zero/one-cell crop.
The artificial target collar is checked before extracting the triple. -/
def localStep3 (H m : Bool) (u a b q e beta : Nat) :
    Option (Nat × Nat × Nat) :=
  let d := (u+u/10)%10
  let v := d+d
  let shift := if m then 1 else 0
  let W := rawPrefix3 H m u a b q e beta
  if W.take (shift+2) = List.replicate (shift+2) v then
    match W.drop (shift+2) with
    | [x,y,z] => some (x,y,z)
    | _ => none
  else none

/-- The accepted two-cell relaxation is retained literally. The additional
finite window uses one shared actual suffix carry for all three outputs.
Existential exterior ports are only a necessary relaxation of physical
realizability, not a claim that any suffix or closed cap exists. -/
def LocalEdge3 (H m : Bool) (u a b q x y z : Nat) : Prop :=
  LocalEdge H m u a b x y ∧
    ∃ e beta : Nat, e≤18 ∧ beta≤1 ∧ (m=false → e=0) ∧
      localStep3 H m u a b q e beta=some (x,y,z)

private theorem step_of_raw (H m : Bool) (u a b q e beta x y z : Nat)
    (hraw : rawPrefix3 H m u a b q e beta =
      List.replicate (if m then 1 else 0) ((u+u/10)%10+(u+u/10)%10) ++
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10,x,y,z]) :
    localStep3 H m u a b q e beta=some (x,y,z) := by
  cases m <;> simp [localStep3,hraw]

/-- An actual accepted right edge with at least four free source cells and
three displayed target cells supplies the three-cell relaxation. For the
stationary branch the actual omitted tail is e::T; for the moving branch it
is T. The fourth source cell is never replaced by an arbitrary value. -/
theorem accepted_right_local3_edge (f : CapFrame) (H m : Bool)
    (u a b q e x y z : Nat) (T Z : List Nat)
    (hu : u≤18) (hh : f.highIn≤1)
    (hr : ∀ k, k≤1 → (u+k)/10=u/10)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      (u::u::a::b::q::e::T)
      (((u+u/10)%10+(u+u/10)%10)::((u+u/10)%10+(u+u/10)%10)::x::y::z::Z)) :
    LocalEdge3 H m u a b q x y z := by
  have hpair := accepted_right_local_edge f H m u a b q x y
    (e::T) (z::Z) hu hh hr hH hM hcap
  refine ⟨hpair,?_⟩
  cases m with
  | false =>
    let beta := exitCarry (e::T).reverse f.highIn
    have htail : bounded (e::T).reverse := by
      intro k hk
      exact hcap.1 k (by simp [List.mem_reverse.mp hk])
    have hbeta : beta≤1 := exit_bound (e::T).reverse f.highIn hh htail
    refine ⟨0,beta,(by decide),hbeta,(by intro _; rfl),?_⟩
    apply step_of_raw
    have hp := take_window_prefix
      (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
      [u,u,a,b,q] (e::T)
    have hp' :
        (frameWindow
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          (u::u::a::b::q::e::T)).take 5 =
        prefixFrame
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          [u,u,a,b,q] beta := by
      simpa only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,beta]
        using hp
    have ht := congrArg (fun W : List Nat => W.take 5) hcap.2.2.1
    dsimp only at ht
    rw [hp'] at ht
    simpa [rawPrefix3,prefixFrame,rightFrame,hH,hM,beta] using ht
  | true =>
    let beta := exitCarry T.reverse f.highIn
    have he : e≤18 := hcap.1 e (by simp)
    have htail : bounded T.reverse := by
      intro k hk
      exact hcap.1 k (by simp [List.mem_reverse.mp hk])
    have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh htail
    refine ⟨e,beta,he,hbeta,(by intro h; cases h),?_⟩
    apply step_of_raw
    have hp := take_window_prefix
      (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
      [u,u,a,b,q,e] T
    have hp' :
        (frameWindow
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          (u::u::a::b::q::e::T)).take 6 =
        prefixFrame
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          [u,u,a,b,q,e] beta := by
      simpa only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,beta]
        using hp
    have ht := congrArg (fun W : List Nat => W.take 6) hcap.2.2.1
    dsimp only at ht
    rw [hp'] at ht
    simpa [rawPrefix3,prefixFrame,rightFrame,hH,hM,beta] using ht

#print axioms accepted_right_local3_edge
end N76RightPrefixThree
