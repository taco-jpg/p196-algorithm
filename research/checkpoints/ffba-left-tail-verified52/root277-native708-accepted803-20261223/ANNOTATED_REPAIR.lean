import Lean.PrivateName
import P196.UniformCapLeftTailDynamics.RootEightFullPaddedPrefixMembership

/-! Carry-annotated inverse prefixes with exact residual endpoints.
The source and aligned-image reverse inlets remain distinct and fixed.
The empty target stores the current two reverse carries.
Projection preserves the accepted inverse's complete order and multiplicity.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CarryAnnotatedPrefixInverse

macro "annotated_exit_reverse_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
    `UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.exit_reverse_cons))

macro "annotated_bit_mem" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
    `UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.bit_mem))

macro "annotated_seed_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
    `UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.seed_cons))

abbrev EndpointRow := List Nat × Nat × Nat

def prependEndpoint (a : Nat) (e : EndpointRow) : EndpointRow :=
  (a::e.1,e.2.1,e.2.2)

def prefixPreimagesWithPorts :
    List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → List EndpointRow
  | [], _, _, _, r, s, _ => [([],r,s)]
  | y::ys, seed, l, i, r, s, p =>
    (seedHeads seed).flatMap fun a =>
      ([0,1]:List Nat).flatMap fun b =>
        ([0,1]:List Nat).flatMap fun c =>
          let g := (a+l)%10+(a+b)%10
          if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
            (prefixPreimagesWithPorts ys seed.tail ((a+l)/10) ((g+i)/10)
              b c ((g+c)%10)).map (prependEndpoint a)
          else []

def invWithPorts (ys seed : List Nat) (l r p : Nat) : List EndpointRow :=
  prefixPreimagesWithPorts ys seed l 0 r 0 p ++
  prefixPreimagesWithPorts ys seed l 0 r 1 (p+1)

private theorem map_prepend_forget (a : Nat) (es : List EndpointRow) :
    (es.map (prependEndpoint a)).map (fun e => e.1)=
      (es.map (fun e => e.1)).map (a::·) := by
  calc
    (es.map (prependEndpoint a)).map (fun e => e.1)=
        es.map (fun e => a::e.1) := List.map_map
    _=(es.map (fun e => e.1)).map (a::·) := List.map_map.symm

theorem prefix_preimages_with_ports_forget
    (ys seed : List Nat) (l i r s p : Nat) :
    (prefixPreimagesWithPorts ys seed l i r s p).map (fun e => e.1)=
      prefixPreimages ys seed l i r s p := by
  induction ys generalizing seed l i r s p with
  | nil => rfl
  | cons y ys ih =>
    simp only [prefixPreimagesWithPorts,prefixPreimages,List.map_flatMap]
    apply congrArg (fun f : Nat → List (List Nat) => (seedHeads seed).flatMap f)
    funext a
    apply congrArg (fun f : Nat → List (List Nat) => ([0,1]:List Nat).flatMap f)
    funext b
    apply congrArg (fun f : Nat → List (List Nat) => ([0,1]:List Nat).flatMap f)
    funext c
    let g := (a+l)%10+(a+b)%10
    let es := prefixPreimagesWithPorts ys seed.tail ((a+l)/10) ((g+i)/10)
      b c ((g+c)%10)
    let ws := prefixPreimages ys seed.tail ((a+l)/10) ((g+i)/10)
      b c ((g+c)%10)
    have hForget : es.map (fun e => e.1)=ws :=
      ih seed.tail ((a+l)/10) ((g+i)/10) b c ((g+c)%10)
    have hPrepend : (es.map (prependEndpoint a)).map (fun e => e.1)=
        ws.map (a::·) :=
      (map_prepend_forget a es).trans
        (congrArg (fun words : List (List Nat) => words.map (a::·)) hForget)
    change
      (if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
        es.map (prependEndpoint a) else []).map (fun e => e.1)=
      (if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
        ws.map (a::·) else [])
    by_cases h : (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y
    · calc
        (if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
          es.map (prependEndpoint a) else []).map (fun e => e.1)=
            (es.map (prependEndpoint a)).map (fun e => e.1) :=
          congrArg (fun entries : List EndpointRow => entries.map (fun e => e.1))
            (if_pos h)
        _=ws.map (a::·) := hPrepend
        _=(if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
          ws.map (a::·) else []) := (if_pos h).symm
    · calc
        (if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
          es.map (prependEndpoint a) else []).map (fun e => e.1)=
            ([] : List EndpointRow).map (fun e => e.1) :=
          congrArg (fun entries : List EndpointRow => entries.map (fun e => e.1))
            (if_neg h)
        _=[] := rfl
        _=(if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
          ws.map (a::·) else []) := (if_neg h).symm

theorem inv_with_ports_forget (ys seed : List Nat) (l r p : Nat) :
    (invWithPorts ys seed l r p).map (fun e => e.1)=inv ys seed l r p := by
  simp only [invWithPorts,inv,List.map_append,prefix_preimages_with_ports_forget]

theorem prefix_preimages_with_ports_cover
    (X seed ys Z : List Nat) (l h i j p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hi : i≤1) (hj : j≤1)
    (hlen : ys.length≤X.length)
    (hseed : ∃ R, X=seed++R)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) i j p t=ys++Z) :
    (X.take ys.length,exitCarry (X.drop ys.length).reverse h,
      exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned X l h).drop ys.length).reverse j)∈
      prefixPreimagesWithPorts ys seed l i (exitCarry X.reverse h)
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) p := by
  induction ys generalizing X seed l h i j p t Z with
  | nil =>
    simp only [List.length_nil,List.take_zero,List.drop_zero,
      prefixPreimagesWithPorts,List.mem_cons,List.not_mem_nil,or_false]
  | cons y ys ih =>
    cases X with
    | nil =>
      simp only [List.length_nil,List.length_cons] at hlen
      omega
    | cons a A =>
      have ha : a≤18 := hX a List.mem_cons_self
      have hA : bounded A := fun x hx => hX x (List.mem_cons_of_mem a hx)
      let b := exitCarry A.reverse h
      have hb : b≤1 := exit_bound A.reverse h hh
        (fun x hx => hA x (List.mem_reverse.mp hx))
      let g := (a+l)%10+(a+b)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A ((a+l)/10) h
      have hword :
          N152CarrySeparation.NeutralRunInverse.aligned (a::A) l h=g::G :=
        N152CarrySeparation.NeutralRunInverse.aligned_cons a A l h
      have hGtail : bounded G := by
        intro x hx
        apply hG x
        rw [hword]
        exact List.mem_cons_of_mem g hx
      have hg : g≤18 := hG g (by rw [hword]; exact List.mem_cons_self)
      let c := exitCarry G.reverse j
      have hc : c≤1 := exit_bound G.reverse j hj
        (fun x hx => hGtail x (List.mem_reverse.mp hx))
      have hcut := hmap
      rw [hword,padded_scan_cons,List.cons_append] at hcut
      have hhead : (g+i)%10+p=y := (List.cons.inj hcut).1
      have htail : paddedScan G ((g+i)/10) j ((g+c)%10) t=ys++Z :=
        (List.cons.inj hcut).2
      have hr : (a+b)/10=exitCarry (a::A).reverse h :=
        (annotated_exit_reverse_cons a A h).symm
      have hs : (g+c)/10=exitCarry (g::G).reverse j :=
        (annotated_exit_reverse_cons g G j).symm
      obtain ⟨haseed,hseedTail⟩ := annotated_seed_cons a A seed ha hseed
      have hl' : (a+l)/10≤1 := by omega
      have hi' : (g+i)/10≤1 := by omega
      have hlen' : ys.length≤A.length := by
        simp only [List.length_cons] at hlen
        omega
      have hrec :
          (A.take ys.length,exitCarry (A.drop ys.length).reverse h,
            exitCarry (G.drop ys.length).reverse j)∈
          prefixPreimagesWithPorts ys seed.tail
            ((a+l)/10) ((g+i)/10) b c ((g+c)%10) :=
        ih (X := A) (seed := seed.tail) (Z := Z)
          (l := (a+l)/10) (h := h) (i := (g+i)/10) (j := j)
          (p := (g+c)%10) (t := t)
          hA hGtail hl' hh hi' hj hlen' hseedTail htail
      simp only [List.length_cons,List.take_succ_cons,List.drop_succ_cons,
        hword,prefixPreimagesWithPorts]
      apply List.mem_flatMap.mpr
      refine ⟨a,haseed,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b,annotated_bit_mem b hb,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨c,annotated_bit_mem c hc,?_⟩
      change (a::A.take ys.length,exitCarry (A.drop ys.length).reverse h,
          exitCarry (G.drop ys.length).reverse j)∈
        (if (a+b)/10=exitCarry (a::A).reverse h ∧
            (g+c)/10=exitCarry (g::G).reverse j ∧ (g+i)%10+p=y then
          (prefixPreimagesWithPorts ys seed.tail ((a+l)/10) ((g+i)/10)
            b c ((g+c)%10)).map (prependEndpoint a)
        else [])
      rw [if_pos ⟨hr,hs,hhead⟩]
      exact List.mem_map.mpr
        ⟨(A.take ys.length,exitCarry (A.drop ys.length).reverse h,
          exitCarry (G.drop ys.length).reverse j),hrec,rfl⟩

theorem full_padded_prefix_mem_with_ports
    (X seed ys Z : List Nat) (l h j r p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hj : j≤1)
    (hr : exitCarry X.reverse h=r) (hlen : ys.length≤X.length)
    (hseed : ∃ T, X=seed++T)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
      ys++Z) :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
        (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
        ys++Z ∧
      X.take ys.length∈inv ys seed l r p ∧
      (X.take ys.length,exitCarry (X.drop ys.length).reverse h,
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned X l h).drop ys.length).reverse j)∈
        invWithPorts ys seed l r p := by
  have hOld := full_padded_prefix_mem X seed ys Z l h j r p t
    hX hG hl hh hj hr hlen hseed hmap
  have hCover := prefix_preimages_with_ports_cover X seed ys Z l h 0 j
    (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t
    hX hG hl hh (by decide) hj hlen hseed hmap
  have hb : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j≤1 :=
    exit_bound _ j hj (fun a ha => hG a (List.mem_reverse.mp ha))
  have hc : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=1 := by omega
  refine ⟨hmap,hOld,?_⟩
  rcases hc with h0 | h1
  · apply List.mem_append_left
    simpa only [hr,h0,Nat.add_zero] using hCover
  · apply List.mem_append_right
    simpa only [hr,h1] using hCover

theorem complete_cut_endpoint_inlets
    (X : List Nat) (l h j : Nat) :
    exitCarry (X.drop X.length).reverse h=h ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned X l h).drop X.length).reverse j=j := by
  have hSize :
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).length=X.length :=
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length X l h
  have hDrop :
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).drop X.length=[] := by
    rw [←hSize]
    exact List.drop_length
  constructor
  · simp only [List.drop_length,List.reverse_nil,exitCarry]
  · simp only [hDrop,List.reverse_nil,exitCarry]

theorem full_padded_take_mem_with_ports
    (X seed Y : List Nat) (n l h j r p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hj : j≤1)
    (hr : exitCarry X.reverse h=r) (hlen : n≤X.length)
    (hseed : ∃ T, X=seed++T)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=Y) :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
        (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=Y ∧
      X.take n∈inv (Y.take n) seed l r p ∧
      (X.take n,exitCarry (X.drop n).reverse h,
        exitCarry ((N152CarrySeparation.NeutralRunInverse.aligned X l h).drop n).reverse j)∈
        invWithPorts (Y.take n) seed l r p := by
  have hLength := congrArg List.length hmap
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
    at hLength
  have hnY : n≤Y.length := by omega
  have hTake : (Y.take n).length=n := List.length_take_of_le hnY
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
      Y.take n++Y.drop n := by
    calc
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
          (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
          Y := hmap
      _=Y.take n++Y.drop n := (List.take_append_drop n Y).symm
  have hAll := full_padded_prefix_mem_with_ports X seed (Y.take n) (Y.drop n)
    l h j r p t hX hG hl hh hj hr
    (by simpa only [hTake] using hlen) hseed hCut
  refine ⟨hmap,?_,?_⟩
  · simpa only [hTake] using hAll.2.1
  · simpa only [hTake] using hAll.2.2

#print axioms map_prepend_forget
#print axioms prefix_preimages_with_ports_forget
#print axioms inv_with_ports_forget
#print axioms prefix_preimages_with_ports_cover
#print axioms full_padded_prefix_mem_with_ports
#print axioms complete_cut_endpoint_inlets
#print axioms full_padded_take_mem_with_ports
end CarryAnnotatedPrefixInverse
end UniformCapLeftTailDynamics
