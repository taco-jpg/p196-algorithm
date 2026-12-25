import P196.UniformCapGluing.RightPrefixThree

namespace N76RightPrefixFour
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightPrefixThree
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Four free outputs share one actual omitted-suffix carry. -/
def rawPrefix4 (H m : Bool) (u a b q r e beta : Nat) : List Nat :=
  let P := if m then [u,u,a,b,q,r,e] else [u,u,a,b,q,r]
  let d := (u+u/10)%10
  List.zipWith (·+·) (digits P (u/10))
    (List.replicate (if H then 1 else 0) d ++ (digits P.reverse beta).reverse)

def localStep4 (H m : Bool) (u a b q r e beta : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let d := (u+u/10)%10
  let v := d+d
  let shift := if m then 1 else 0
  let W := rawPrefix4 H m u a b q r e beta
  if W.take (shift+2) = List.replicate (shift+2) v then
    match W.drop (shift+2) with
    | [x,y,z,w] => some (x,y,z,w)
    | _ => none
  else none

/-- Retain the exact existing three-cell relation and a longer shared window. -/
def LocalEdge4 (H m : Bool) (u a b q r x y z w : Nat) : Prop :=
  LocalEdge3 H m u a b q x y z ∧
    ∃ e beta : Nat, e≤18 ∧ beta≤1 ∧ (m=false → e=0) ∧
      localStep4 H m u a b q r e beta=some (x,y,z,w)

private theorem step_of_raw (H m : Bool) (u a b q r e beta x y z w : Nat)
    (hraw : rawPrefix4 H m u a b q r e beta =
      List.replicate (if m then 1 else 0) ((u+u/10)%10+(u+u/10)%10) ++
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10,x,y,z,w]) :
    localStep4 H m u a b q r e beta=some (x,y,z,w) := by
  cases m <;> simp [localStep4,hraw]

/-- Actual complete right acceptance supplies a coherent four-cell edge.
The fifth source cell is retained on moving steps; it belongs to the
omitted tail on stationary steps. No physical suffix is invented. -/
theorem accepted_right_local4_edge (f : CapFrame) (H m : Bool)
    (u a b q r e x y z w : Nat) (T Z : List Nat)
    (hu : u≤18) (hh : f.highIn≤1)
    (hr : ∀ k, k≤1 → (u+k)/10=u/10)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      (u::u::a::b::q::r::e::T)
      (((u+u/10)%10+(u+u/10)%10)::((u+u/10)%10+(u+u/10)%10)::x::y::z::w::Z)) :
    LocalEdge4 H m u a b q r x y z w := by
  have htriple := accepted_right_local3_edge f H m u a b q r x y z
    (e::T) (w::Z) hu hh hr hH hM hcap
  refine ⟨htriple,?_⟩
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
      [u,u,a,b,q,r] (e::T)
    have hp' :
        (frameWindow
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          (u::u::a::b::q::r::e::T)).take 6 =
        prefixFrame
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          [u,u,a,b,q,r] beta := by
      simpa only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,beta]
        using hp
    have ht := congrArg (fun W : List Nat => W.take 6) hcap.2.2.1
    dsimp only at ht
    rw [hp'] at ht
    simpa [rawPrefix4,prefixFrame,rightFrame,hH,hM,beta] using ht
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
      [u,u,a,b,q,r,e] T
    have hp' :
        (frameWindow
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          (u::u::a::b::q::r::e::T)).take 7 =
        prefixFrame
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          [u,u,a,b,q,r,e] beta := by
      simpa only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,beta]
        using hp
    have ht := congrArg (fun W : List Nat => W.take 7) hcap.2.2.1
    dsimp only at ht
    rw [hp'] at ht
    simpa [rawPrefix4,prefixFrame,rightFrame,hH,hM,beta] using ht

#print axioms accepted_right_local4_edge
end N76RightPrefixFour

