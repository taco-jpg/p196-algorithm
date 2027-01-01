import P196.Boundaries.Seam152.CarrySeparation.NeutralRunInverse
import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge

/-! Complete-prefix inverse certificates for the actual second-one lane.
The evaluator enumerates the two reflected suffix ports of each actual cell.
Its cover theorem starts from a complete padded word equality; it does not
assert that an enumerated prefix can be extended to a physical word. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def paddedScan (G : List Nat) (i j p t : Nat) : List Nat :=
  List.zipWith (·+·) (digits G i++[t+exitCarry G i])
    (p::(digits G.reverse j).reverse)

theorem padded_scan_cons (g : Nat) (G : List Nat) (i j p t : Nat) :
    paddedScan (g::G) i j p t =
      ((g+i)%10+p)::paddedScan G ((g+i)/10) j
        ((g+exitCarry G.reverse j)%10) t := by
  simp only [paddedScan,digits,exitCarry,List.reverse_cons,
    N152CarrySeparation.NeutralRunInverse.digits_append,
    List.reverse_append,List.reverse_nil,List.nil_append,List.singleton_append,
    List.cons_append,List.zipWith_cons_cons]

theorem padded_scan_length (G : List Nat) (i j p t : Nat) :
    (paddedScan G i j p t).length=G.length+1 := by
  simp only [paddedScan,List.length_zipWith,List.length_append,
    List.length_cons,List.length_nil,List.length_reverse,digits_length,
    Nat.reduceAdd,Nat.min_self]

theorem aligned_length (X : List Nat) (l h : Nat) :
    (N152CarrySeparation.NeutralRunInverse.aligned X l h).length=X.length := by
  simp only [N152CarrySeparation.NeutralRunInverse.aligned,
    List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]

theorem opposite_zero_exits_length (P : List Nat)
    (hf : exitCarry P 0=0) (hr : exitCarry P.reverse 0=1) :
    2≤P.length := by
  cases P with
  | nil =>
    change (0:Nat)=1 at hr
    omega
  | cons p R =>
    cases R with
    | nil =>
      have hsame : ([p]:List Nat).reverse=[p] := rfl
      rw [hsame] at hr
      omega
    | cons r R =>
      simp only [List.length_cons]
      omega

private theorem exit_reverse_cons (a : Nat) (A : List Nat) (h : Nat) :
    exitCarry (a::A).reverse h=(a+exitCarry A.reverse h)/10 := by
  simp only [List.reverse_cons,
    N152CarrySeparation.NeutralRunInverse.exit_append,exitCarry]

def digitChoices : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def seedHeads : List Nat → List Nat
  | [] => digitChoices
  | a::_ => [a]

private theorem bounded_digit_mem (a : Nat) (ha : a≤18) :
    a∈digitChoices := by
  have hs : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem bit_mem (a : Nat) (ha : a≤1) : a∈([0,1]:List Nat) := by
  have hs : a=0 ∨ a=1 := by omega
  rcases hs with rfl|rfl <;> decide

private theorem seed_cons (a : Nat) (A seed : List Nat)
    (ha : a≤18) (hs : ∃ R, a::A=seed++R) :
    a∈seedHeads seed ∧ ∃ R, A=seed.tail++R := by
  cases seed with
  | nil =>
    exact ⟨bounded_digit_mem a ha, A, rfl⟩
  | cons b B =>
    obtain ⟨R,hR⟩ := hs
    change a::A=b::(B++R) at hR
    have hab : a=b := (List.cons.inj hR).1
    have htail : A=B++R := (List.cons.inj hR).2
    subst b
    exact ⟨by simp only [seedHeads,List.mem_cons,List.not_mem_nil,or_false], R, htail⟩

/-- Each accepted cell carries its actual following reflected ports.
The two forward inlets are advanced independently. -/
def prefixPreimages : List Nat → List Nat → Nat → Nat → Nat → Nat → Nat →
    List (List Nat)
  | [], _, _, _, _, _, _ => [[]]
  | y::ys, seed, l, i, r, s, p =>
    (seedHeads seed).flatMap fun a =>
      ([0,1]:List Nat).flatMap fun b =>
        ([0,1]:List Nat).flatMap fun c =>
          let g := (a+l)%10+(a+b)%10
          if (a+b)/10=r ∧ (g+c)/10=s ∧ (g+i)%10+p=y then
            (prefixPreimages ys seed.tail ((a+l)/10) ((g+i)/10)
              b c ((g+c)%10)).map (a::·)
          else []

/-- The entire padded residual supplies the prefix equation. Both source
and aligned-word reflected inlets stay fixed while the forward inlets move.
The source and remaining target suffix may end exactly at the selected cut. -/
theorem prefix_preimages_cover
    (X seed ys Z : List Nat) (l h i j p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hi : i≤1) (hj : j≤1)
    (hlen : ys.length≤X.length)
    (hseed : ∃ R, X=seed++R)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) i j p t=ys++Z) :
    X.take ys.length∈prefixPreimages ys seed l i
      (exitCarry X.reverse h)
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) p := by
  induction ys generalizing X seed l h i j p t Z with
  | nil =>
    simp only [List.length_nil,List.take_zero,prefixPreimages,
      List.mem_cons,List.not_mem_nil,or_false]
  | cons y ys ih =>
    cases X with
    | nil =>
      simp only [List.length_nil,List.length_cons] at hlen
      omega
    | cons a A =>
      have ha : a≤18 := hX a (by simp)
      have hA : bounded A := fun x hx => hX x (by simp [hx])
      let b := exitCarry A.reverse h
      have hb : b≤1 := exit_bound A.reverse h hh
        (fun x hx => hA x (List.mem_reverse.mp hx))
      let g := (a+l)%10+(a+b)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A ((a+l)/10) h
      have hword :
          N152CarrySeparation.NeutralRunInverse.aligned (a::A) l h=g::G := by
        exact N152CarrySeparation.NeutralRunInverse.aligned_cons a A l h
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
        (exit_reverse_cons a A h).symm
      have hs : (g+c)/10=
          exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (a::A) l h).reverse j := by
        rw [hword]
        exact (exit_reverse_cons g G j).symm
      obtain ⟨haseed,hseedTail⟩ := seed_cons a A seed ha hseed
      have hl' : (a+l)/10≤1 := by omega
      have hi' : (g+i)/10≤1 := by omega
      have hlen' : ys.length≤A.length := by
        simp only [List.length_cons] at hlen
        omega
      have hrec : A.take ys.length∈prefixPreimages ys seed.tail
          ((a+l)/10) ((g+i)/10) b c ((g+c)%10) :=
        ih (X := A) (seed := seed.tail) (Z := Z)
          (l := (a+l)/10) (h := h) (i := (g+i)/10) (j := j)
          (p := (g+c)%10) (t := t)
          hA hGtail hl' hh hi' hj hlen' hseedTail htail
      simp only [List.length_cons,List.take_succ_cons,prefixPreimages]
      apply List.mem_flatMap.mpr
      refine ⟨a,haseed,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b,bit_mem b hb,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨c,bit_mem c hc,?_⟩
      change a::A.take ys.length∈
        (if (a+b)/10=exitCarry (a::A).reverse h ∧
            (g+c)/10=exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned (a::A) l h).reverse j ∧
            (g+i)%10+p=y then
          (prefixPreimages ys seed.tail ((a+l)/10) ((g+i)/10)
            b c ((g+c)%10)).map (a::·)
        else [])
      rw [if_pos ⟨hr,hs,hhead⟩]
      exact List.mem_map.mpr ⟨A.take ys.length,hrec,rfl⟩

#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.padded_scan_cons
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.padded_scan_length
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.aligned_length
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.opposite_zero_exits_length
#print axioms UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse.prefix_preimages_cover
end UniformCapLeftTailDynamics.PhaseFourteenThirtySmallOnePrefixInverse
