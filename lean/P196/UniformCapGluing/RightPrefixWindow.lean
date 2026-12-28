import P196.UniformCapGluing.RightPrefixThreeApplication

namespace N76RightPrefixWindow
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawPrefix (H m : Bool) (u : Nat) (A : List Nat) (e beta : Nat) : List Nat :=
  let P := [u,u] ++ A ++ (if m then [e] else [])
  let d := (u+u/10)%10
  List.zipWith (·+·) (digits P (u/10))
    (List.replicate (if H then 1 else 0) d ++ (digits P.reverse beta).reverse)

/-- One shared real reverse carry for an arbitrary finite prefix length. -/
def PrefixEdge (H m : Bool) (u : Nat) (A B : List Nat) : Prop :=
  A.length=B.length ∧ ∃ e beta : Nat, e≤18 ∧ beta≤1 ∧
    (m=false → e=0) ∧
    rawPrefix H m u A e beta =
      List.replicate (if m then 1 else 0) ((u+u/10)%10+(u+u/10)%10) ++
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] ++ B

theorem accepted_right_prefix_edge (f : CapFrame) (H m : Bool)
    (u e : Nat) (A B T Z : List Nat)
    (hlen : A.length=B.length) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      ([u,u]++A++e::T)
      ([(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10]++B++Z)) :
    PrefixEdge H m u A B := by
  refine ⟨hlen,?_⟩
  cases m with
  | false =>
    let beta := exitCarry (e::T).reverse f.highIn
    have htail : bounded (e::T).reverse := by
      intro k hk
      exact hcap.1 k (by simp [List.mem_reverse.mp hk])
    have hbeta : beta≤1 := exit_bound (e::T).reverse f.highIn hh htail
    refine ⟨0,beta,(by decide),hbeta,(by intro _; rfl),?_⟩
    have hp := take_window_prefix
      (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
      ([u,u]++A) (e::T)
    have ht := congrArg (fun W : List Nat => W.take ([u,u]++A).length) hcap.2.2.1
    dsimp only at ht
    rw [hp] at ht
    simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,List.append_assoc,
      List.take_append,hlen] using ht
  | true =>
    let beta := exitCarry T.reverse f.highIn
    have he : e≤18 := hcap.1 e (by simp)
    have htail : bounded T.reverse := by
      intro k hk
      exact hcap.1 k (by simp [List.mem_reverse.mp hk])
    have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh htail
    refine ⟨e,beta,he,hbeta,(by intro h; cases h),?_⟩
    have hp := take_window_prefix
      (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
      ([u,u]++A++[e]) T
    have hp' :
        (frameWindow
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          ([u,u]++A++e::T)).take ([u,u]++A++[e]).length =
        prefixFrame
          (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
          ([u,u]++A++[e]) beta := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append,beta] using hp
    have ht := congrArg (fun W : List Nat => W.take ([u,u]++A++[e]).length) hcap.2.2.1
    dsimp only at ht
    rw [hp'] at ht
    simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,List.append_assoc,
      List.take_append,hlen] using ht

private theorem split_prefix (W : List Nat) (n : Nat) (hn : n<W.length) :
    ∃ e T, W=W.take n++e::T := by
  have hp := List.take_append_drop n W
  cases hd : W.drop n with
  | nil =>
    have hl := congrArg List.length hd
    simp only [List.length_drop,List.length_nil] at hl
    omega
  | cons e T =>
    refine ⟨e,T,?_⟩
    rw [hd] at hp
    exact hp.symm

/-- Arbitrarily long prefixes of the original independent228 cap rows
retain their common actual suffix port. No constant-width premise. -/
theorem right228_prefix_orbit (R : Nat → List Nat) (rotation n : Nat)
    (h : Right228 R rotation)
    (hw : ∀ t : Fin 228, n+1≤(R t).length) :
    ∀ t : Fin 228,
      PrefixEdge (Six.high t) (Six.moving t) (sixValue rotation t.val)
        ((R t).take n) ((R (nextPhase t)).take n) := by
  intro t
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let d := (u+u/10)%10
  let A := (R t).take n
  let B := (R tn).take n
  let Z := (R tn).drop n
  obtain ⟨e,T,hA⟩ := split_prefix (R t) n (by have hh:=hw t; omega)
  change R t=A++e::T at hA
  have hZ : R tn=B++Z := (List.take_append_drop n (R tn)).symm
  have hlen : A.length=B.length := by
    have ha : n≤(R t).length := by have hh:=hw t; omega
    have hb : n≤(R tn).length := by have hh:=hw tn; omega
    simp [A,B,List.length_take,Nat.min_eq_left ha,Nat.min_eq_left hb]
  have edge := h t.val t.isLt
  change Accept (rightFrame f (u/10) d (sixValue rotation tn.val))
    ([u,u]++R t) ([sixValue rotation tn.val,sixValue rotation tn.val]++R tn)
      at edge
  have hn : sixValue rotation tn.val=d+d := six_next228 rotation t.val
  rw [hn,hA,hZ] at edge
  have geometry := original_prefix_geometry t
  exact accepted_right_prefix_edge f (Six.high t) (Six.moving t) u e A B T Z
    hlen (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    geometry.1 geometry.2 (by simpa only [List.append_assoc] using edge)

#print axioms accepted_right_prefix_edge
#print axioms right228_prefix_orbit
end N76RightPrefixWindow

