import Lean.Elab.Command
import P196.OriginalCountObserver.QuietGapInverseStock

/-!
Complete original inverse grammar for a nonempty cap followed by at least two
zero output pairs and true center none. The n0 nine-to-zero loop is retained.
The accepted inverse-stock finite edge theorem and path machinery are reused
by exact private-name aliases; none of their proof bodies is repeated.
The alias command only changes local name lookup and creates no declaration.
-/
namespace P196.OriginalCountObserver.EvenZeroStockInverse

open Lean Elab
open Lean.Elab.Command (modifyScope)
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.FirstHit89QuietGapFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

elab "use_inverse_stock " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapInverseStock
      (`P196.OriginalCountObserver.QuietGapInverseStock ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_inverse_stock st z0 z1 port PortShape EdgeRow zeroRows
  zero_edge_mem zero_targets_checked path_nil path_cons path_length
  path_overflow path_end_shape path_append repeat_path path_split_output
  ready_pair_path word_eta targetCap

def n0 : State := st 0 1 1 (-1)

private def evenGoodRows : List EdgeRow :=
  [(z0,0,z0),(n0,9,n0),(z1,0,z1)]

private def EvenFinish (e : EdgeRow) (c : Option Nat) : Prop :=
  (e = (z0,0,z0) ∧ c = none) ∨
  (e = (n0,9,n0) ∧ c = none) ∨
  (e = (z1,0,z1) ∧ c = some 0)

private def EvenTail (n : Nat) (s : State) (xs : List Nat)
    (t : State) (c : Option Nat) : Prop :=
  (s = z0 ∧ xs = List.replicate n 0 ∧ t = z0 ∧ c = none) ∨
  (s = n0 ∧ xs = List.replicate n 9 ∧ t = n0 ∧ c = none) ∨
  (s = z1 ∧ xs = List.replicate n 0 ∧ t = z1 ∧ c = some 0)

private theorem even_previous_checked :
    ∀ e ∈ zeroRows, ∀ r ∈ evenGoodRows,
      e.2.2 = r.2.2 → e = r := by
  decide +kernel

private theorem even_terminal_checked :
    ∀ e ∈ zeroRows, ∀ odd : Bool, ∀ v : Fin 19,
      Terminal e.2.2 (if odd then some v.val else none) →
      terminalCenter e.2.2 (if odd then some v.val else none) = none →
      (terminalExtra e.2.2 (if odd then some v.val else none) = none ∨
       terminalExtra e.2.2 (if odd then some v.val else none) = some 0) →
      EvenFinish e (if odd then some v.val else none) := by
  unfold EvenFinish
  decide +kernel

private theorem even_terminal_case {s t : State} {q : Nat}
    (he : (s,q,t) ∈ zeroRows) (c : Option Nat)
    (ht : Terminal t c) (hc : terminalCenter t c = none)
    (hx : terminalExtra t c = none ∨ terminalExtra t c = some 0) :
    EvenFinish (s,q,t) c := by
  cases c with
  | none => exact even_terminal_checked (s,q,t) he false 0 ht hc hx
  | some v =>
    let v' : Fin 19 := ⟨v, by have hv : v ≤ 18 := ht.2.1; omega⟩
    exact even_terminal_checked (s,q,t) he true v' ht hc hx

private theorem even_finish_tail {s t : State} {q : Nat} {c : Option Nat}
    (h : EvenFinish (s,q,t) c) : EvenTail 1 s [q] t c := by
  rcases h with ⟨he,hc⟩ | ⟨he,hc⟩ | ⟨he,hc⟩
  · exact Or.inl ⟨congrArg (fun e : EdgeRow => e.1) he,
      congrArg (fun e : EdgeRow => [e.2.1]) he,
      congrArg (fun e : EdgeRow => e.2.2) he,hc⟩
  · exact Or.inr (Or.inl ⟨congrArg (fun e : EdgeRow => e.1) he,
      congrArg (fun e : EdgeRow => [e.2.1]) he,
      congrArg (fun e : EdgeRow => e.2.2) he,hc⟩)
  · exact Or.inr (Or.inr ⟨congrArg (fun e : EdgeRow => e.1) he,
      congrArg (fun e : EdgeRow => [e.2.1]) he,
      congrArg (fun e : EdgeRow => e.2.2) he,hc⟩)

private theorem even_extend {n : Nat} {s u t : State} {q : Nat}
    {xs : List Nat} {c : Option Nat}
    (he : (s,q,u) ∈ zeroRows) (h : EvenTail n u xs t c) :
    EvenTail (n+1) s (q :: xs) t c := by
  rcases h with ⟨hu,hxs,ht,hc⟩ | ⟨hu,hxs,ht,hc⟩ | ⟨hu,hxs,ht,hc⟩
  · have hr := even_previous_checked (s,q,u) he (z0,0,z0) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 0 at hq
    exact Or.inl ⟨hs,by simp only [List.replicate_succ,hxs,hq],ht,hc⟩
  · have hr := even_previous_checked (s,q,u) he (n0,9,n0) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 9 at hq
    exact Or.inr (Or.inl ⟨hs,by simp only [List.replicate_succ,hxs,hq],ht,hc⟩)
  · have hr := even_previous_checked (s,q,u) he (z1,0,z1) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 0 at hq
    exact Or.inr (Or.inr ⟨hs,by simp only [List.replicate_succ,hxs,hq],ht,hc⟩)

private theorem even_zero_tail (n : Nat) (s t : State)
    (xs : List Nat) (c : Option Nat)
    (hs : PortShape s) (hp : PairPath s xs (List.replicate (n+1) 0) t)
    (ht : Terminal t c) (hc : terminalCenter t c = none)
    (hx : terminalExtra t c = none ∨ terminalExtra t c = some 0) :
    EvenTail (n+1) s xs t c := by
  induction n generalizing s t xs c with
  | zero =>
    obtain ⟨q,zs,u,hxs,he,hz,hrest⟩ := path_cons hp
    have hrow := zero_edge_mem hs he hz
    obtain ⟨hzero,hu⟩ := path_nil hrest
    have ht' : Terminal u c := by rw [hu]; exact ht
    have hc' : terminalCenter u c = none := by rw [hu]; exact hc
    have hx' : terminalExtra u c = none ∨ terminalExtra u c = some 0 := by
      rw [hu]; exact hx
    have hf := even_finish_tail (even_terminal_case hrow c ht' hc' hx')
    rw [hxs,hzero,← hu]
    exact hf
  | succ n ih =>
    rw [List.replicate_succ] at hp
    obtain ⟨q,zs,u,hxs,he,hz,hrest⟩ := path_cons hp
    have hrow := zero_edge_mem hs he hz
    have hu := zero_targets_checked (s,q,u) hrow
    have htail := ih (s := u) (t := t) (xs := zs) (c := c) hu hrest ht hc hx
    rw [hxs]
    exact even_extend hrow htail

/-- Exact three alternatives; the growth alternative consumes one output
zero as terminalExtra and therefore has one fewer input pair. -/
def EvenZeroInverseGrammar (cap : List Nat) (k : Nat) (p : Word) : Prop :=
  ∃ front : List Nat, front.length = cap.length ∧
    ((PairPath (initial 0) front cap z0 ∧
        p = ⟨front ++ List.replicate (k+2) 0,none⟩) ∨
     (PairPath (initial 0) front cap n0 ∧
        p = ⟨front ++ List.replicate (k+2) 9,none⟩) ∨
     (PairPath (initial 1) front cap z1 ∧
        p = ⟨front ++ List.replicate (k+1) 0,some 0⟩))

theorem even_zero_inverse_grammar (cap : List Nat) (hcap : 0 < cap.length)
    (k : Nat) (p : Word) :
    (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+2) 0,none⟩) ↔
      EvenZeroInverseGrammar cap k p := by
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨b,ys,t,hb,hpath,ht,hstep⟩ := ready_pair_path p hr
    have hout := hstep.symm.trans he
    have hc := congrArg Word.center hout
    change terminalCenter t p.center = none at hc
    have hys := congrArg Word.pairs hout
    change ys ++ (terminalExtra t p.center).toList =
      cap ++ List.replicate (k+2) 0 at hys
    cases hextra : terminalExtra t p.center with
    | none =>
      simp only [hextra,Option.toList_none,List.append_nil] at hys
      rw [hys] at hpath
      obtain ⟨front,back,u,hpairs,hfront,hback⟩ :=
        path_split_output cap (List.replicate (k+2) 0) hpath
      have hlen := path_length hfront
      have hne : front ≠ [] := by
        intro hz; simp only [hz,List.length_nil] at hlen; omega
      have hshape := path_end_shape hfront hb (by change 0 ≤ 1; decide) hne
      have hg := path_overflow hfront
      refine ⟨front,hlen,?_⟩
      rcases even_zero_tail (k+1) u t back p.center hshape hback ht hc
        (Or.inl hextra) with
        ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩
      · have hb0 : b = 0 := by simpa only [initial,hu,z0,st] using hg
        exact Or.inl ⟨by simpa only [hb0,hu] using hfront,
          word_eta (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩
      · have hb0 : b = 0 := by simpa only [initial,hu,n0,st] using hg
        exact Or.inr (Or.inl ⟨by simpa only [hb0,hu] using hfront,
          word_eta (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩)
      · simp [ht0,hcenter,terminalExtra,z1,st] at hextra
    | some a =>
      simp only [hextra,Option.toList_some] at hys
      change ys ++ [a] = cap ++ List.replicate ((k+1)+1) 0 at hys
      rw [List.replicate_succ',← List.append_assoc] at hys
      have hs := List.append_inj' hys (by rfl)
      have ha : a = 0 := (List.cons.inj hs.2).1
      have hx : terminalExtra t p.center = some 0 := by
        simpa only [ha] using hextra
      rw [hs.1] at hpath
      obtain ⟨front,back,u,hpairs,hfront,hback⟩ :=
        path_split_output cap (List.replicate (k+1) 0) hpath
      have hlen := path_length hfront
      have hne : front ≠ [] := by
        intro hz; simp only [hz,List.length_nil] at hlen; omega
      have hshape := path_end_shape hfront hb (by change 0 ≤ 1; decide) hne
      have hg := path_overflow hfront
      refine ⟨front,hlen,?_⟩
      rcases even_zero_tail k u t back p.center hshape hback ht hc
        (Or.inr hx) with
        ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩
      · simp [ht0,hcenter,terminalExtra,z0,st] at hx
      · simp [ht0,hcenter,terminalExtra,n0,st] at hx
      · have hb1 : b = 1 := by simpa only [initial,hu,z1,st] using hg
        exact Or.inr (Or.inr ⟨by simpa only [hb1,hu] using hfront,
          word_eta (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩)
  · rintro ⟨front,_,hcases⟩
    rcases hcases with ⟨hp,rfl⟩ | ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · have hs := pairPath_semantics 0 (by decide)
        (front ++ List.replicate (k+2) 0) (cap ++ List.replicate (k+2) 0)
        z0 none (path_append hp (repeat_path z0 0 0 (by decide) (by decide) (k+2)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+2) 0,none⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+2) 0,none⟩ =
        ⟨(cap ++ List.replicate (k+2) 0) ++ [],none⟩ at hs
      simpa only [List.append_nil] using hs
    · have hs := pairPath_semantics 0 (by decide)
        (front ++ List.replicate (k+2) 9) (cap ++ List.replicate (k+2) 0)
        n0 none (path_append hp (repeat_path n0 9 0 (by decide) (by decide) (k+2)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+2) 9,none⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+2) 9,none⟩ =
        ⟨(cap ++ List.replicate (k+2) 0) ++ [],none⟩ at hs
      simpa only [List.append_nil] using hs
    · have hs := pairPath_semantics 1 (by decide)
        (front ++ List.replicate (k+1) 0) (cap ++ List.replicate (k+1) 0)
        z1 (some 0)
        (path_append hp (repeat_path z1 0 0 (by decide) (by decide) (k+1)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+1) 0,some 0⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+1) 0,some 0⟩ =
        ⟨(cap ++ List.replicate (k+1) 0) ++ [0],none⟩ at hs
      simpa only [List.append_assoc,← List.replicate_succ'] using hs

theorem even_zero_parent_normal_form (cap : List Nat) (hcap : 0 < cap.length)
    (k : Nat) (p : Word) (hr : Ready p)
    (he : stepWord p = ⟨cap ++ List.replicate (k+2) 0,none⟩) :
    ∃ front : List Nat, front.length = cap.length ∧
      (p = ⟨front ++ List.replicate (k+2) 0,none⟩ ∨
       p = ⟨front ++ List.replicate (k+2) 9,none⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 0,some 0⟩) := by
  obtain ⟨front,hlen,h⟩ := (even_zero_inverse_grammar cap hcap k p).mp ⟨hr,he⟩
  refine ⟨front,hlen,?_⟩
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

def noneNineCap : List Nat := [8,10,0,1,0,0,0,0,1,5,4,18,9]
def middleCap : List Nat := [17,0,1,2,0,0,0,0,2,10,9,17,0]

def noneNineParent (k : Nat) : Word :=
  ⟨noneNineCap ++ List.replicate k 9,none⟩

def middleParent (k : Nat) : Word :=
  ⟨middleCap ++ List.replicate k 0,none⟩

private theorem none_nine_prefix : PairPath (initial 0) noneNineCap middleCap n0 := by
  apply PairPath.cons (t := ⟨0,0,1,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,1,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,0,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,0,1,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,1,1,-1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨0,1,1,-1,true⟩) (by decide)
  exact PairPath.nil _

private theorem middle_prefix : PairPath (initial 1) middleCap targetCap z1 := by
  apply PairPath.cons (t := ⟨1,1,0,7,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,2,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,1,3,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,1,1,1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,1,1,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,1,0,7,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  exact PairPath.nil _

theorem none_nine_parent_step (k : Nat) :
    Ready (noneNineParent k) ∧
      stepWord (noneNineParent k) = middleParent k := by
  have hs := pairPath_semantics 0 (by decide)
    (noneNineCap ++ List.replicate k 9)
    (middleCap ++ List.replicate k 0) n0 none
    (path_append none_nine_prefix
      (repeat_path n0 9 0 (by decide) (by decide) k)) (by decide)
  change Ready (noneNineParent k) ∧ stepWord (noneNineParent k) =
    ⟨(middleCap ++ List.replicate k 0) ++ [],none⟩ at hs
  simpa only [middleParent,List.append_nil] using hs

private theorem none_nine_safe (k : Nat) :
    ¬ BadWord (width (noneNineParent k)) (columns (noneNineParent k)) := by
  rintro (hlow | hspecial)
  · have hi : 1 < width (noneNineParent k) := by
      simp [width,fullCoefficients,noneNineParent,noneNineCap] <;> omega
    have hh := hlow 1 hi
    have he : columns (noneNineParent k) 1 = 10 := rfl
    omega
  · have hh := hspecial.1
    have he : columns (noneNineParent k) 0 = 8 := rfl
    omega

/-- A genuine safe two-step nine-stock predecessor through the even
zero-stock class. This branch is outside the selected zero-ended graph. -/
theorem nonzero_carry_safe_two_step_predecessor (k : Nat) :
    Ready (noneNineParent (k+1)) ∧
    ¬ BadWord (width (noneNineParent (k+1))) (columns (noneNineParent (k+1))) ∧
    stepWord (noneNineParent (k+1)) = middleParent (k+1) ∧
    stepWord (middleParent (k+1)) = family (k+1) := by
  have hm : P196.OriginalCountObserver.QuietGapInverseStock.InverseGrammar
      (k+1) (middleParent (k+1)) :=
    ⟨middleCap,rfl,Or.inr (Or.inl ⟨middle_prefix,rfl⟩)⟩
  have hm' := (P196.OriginalCountObserver.QuietGapInverseStock.family_inverse_grammar
    k (middleParent (k+1))).mpr hm
  exact ⟨(none_nine_parent_step (k+1)).1,none_nine_safe (k+1),
    (none_nine_parent_step (k+1)).2,hm'.2⟩

#print axioms even_zero_inverse_grammar
#print axioms even_zero_parent_normal_form
#print axioms none_nine_parent_step
#print axioms nonzero_carry_safe_two_step_predecessor

end P196.OriginalCountObserver.EvenZeroStockInverse
