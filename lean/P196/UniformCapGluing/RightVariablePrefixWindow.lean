import P196.UniformCapGluing.RightPrefixWindow

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Expose the already reviewed shortened-prefix projection without an extra
source coefficient. The omitted tail T may be empty. Its reverse inlet
is the original frame highIn; high-left parity is only a geometric shift.
At a moving edge, n source coefficients provide n-1 target coefficients.
The three exact donor declarations are public here with no new semantic credit.
-/
namespace N76RightVariablePrefixWindow
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightPrefixWindow
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

def ShortPrefixEdge (H m : Bool) (u : Nat)
    (A B : List Nat) : Prop :=
  ∃ beta : Nat, beta≤1 ∧
    rawPrefix H false u A 0 beta =
      List.replicate (if m then 1 else 0) ((u+u/10)%10+(u+u/10)%10) ++
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] ++ B

theorem accepted_short_prefix_edge
    (f : CapFrame) (H m : Bool) (u : Nat) (A B T Z : List Nat)
    (hlen : A.length=B.length+(if m then 1 else 0))
    (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      ([u,u]++A++T)
      ([(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10]++B++Z)) :
    ShortPrefixEdge H m u A B := by
  let beta := exitCarry T.reverse f.highIn
  have htail : bounded T.reverse := by
    intro k hk
    exact hcap.1 k (by simp [List.mem_reverse.mp hk])
  have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh htail
  refine ⟨beta,hbeta,?_⟩
  have hp := take_window_prefix
    (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
    ([u,u]++A) T
  have ht := congrArg (fun W : List Nat => W.take ([u,u]++A).length)
    hcap.2.2.1
  dsimp only at ht
  rw [hp] at ht
  cases m with
  | false =>
      simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,
        List.append_assoc,List.take_append,hlen] using ht
  | true =>
      simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,
        List.append_assoc,List.take_append,hlen,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem right228_short_prefix_edge
    (R : Nat → List Nat) (rotation n : Nat)
    (h : Right228 R rotation)
    (hw : ∀ t : Fin 228,n≤(R t).length) (hn : 1≤n)
    (t : Fin 228) :
    ShortPrefixEdge (Six.high t) (Six.moving t) (sixValue rotation t.val)
      ((R t).take n)
      ((R (nextPhase t)).take (n-(if Six.moving t then 1 else 0))) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let d := (u+u/10)%10
  let s : Nat := if Six.moving t then 1 else 0
  let A := (R t).take n
  let B := (R tn).take (n-s)
  let T := (R t).drop n
  let Z := (R tn).drop (n-s)
  have hs : s≤1 := by
    dsimp only [s]
    split <;> decide
  have hsle : s≤n := Nat.le_trans hs hn
  have hb : n-s≤(R tn).length :=
    Nat.le_trans (Nat.sub_le n s) (hw tn)
  have hlen : A.length=B.length+s := by
    dsimp only [A,B]
    rw [List.length_take,List.length_take,
      Nat.min_eq_left (hw t),Nat.min_eq_left hb]
    exact (Nat.sub_add_cancel hsle).symm
  have hA : R t=A++T := (List.take_append_drop n (R t)).symm
  have hZ : R tn=B++Z := (List.take_append_drop (n-s) (R tn)).symm
  have edge := h t.val t.isLt
  change Accept (rightFrame f (u/10) d (sixValue rotation tn.val))
    ([u,u]++R t) ([sixValue rotation tn.val,sixValue rotation tn.val]++R tn)
      at edge
  have next : sixValue rotation tn.val=d+d := six_next228 rotation t.val
  rw [next,hA,hZ] at edge
  have geometry := original_prefix_geometry t
  exact accepted_short_prefix_edge f (Six.high t) (Six.moving t) u A B T Z
    hlen (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    geometry.1 geometry.2 (by simpa only [List.append_assoc] using edge)

#print axioms accepted_short_prefix_edge
#print axioms right228_short_prefix_edge
end N76RightVariablePrefixWindow
