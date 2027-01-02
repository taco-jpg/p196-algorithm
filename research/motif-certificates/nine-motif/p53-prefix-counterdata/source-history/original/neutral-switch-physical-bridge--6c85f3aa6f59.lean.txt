import NeutralSwitchOriginal31
import P196.FoldedCarryTransducer.Input
import P196.FoldedCarryTransducer.Output

/-! Interpret the exact repeated-block Walk certificate in the
original complete accepting relation and actual folded arithmetic.
No changed dynamics or assumed realizability. -/
namespace Fusion196.NeutralSwitchCompleteFamily
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true

def inPairs (m:Nat) (q:Nat→Nat):List Nat:=List.ofFn (fun i:Fin m=>q i.val)
def outPairs (m:Nat) (q:Nat→Nat) (p:Nat→State):List Nat:=
  List.ofFn (fun i:Fin m=>emit (p i.val) (q i.val) (p (i.val+1)).high)

theorem trace_of_walk {s t : State} {xs ys : List Nat} (h : Walk s t xs ys) :
    ∃ q p,p 0=s ∧ p xs.length=t ∧
      (∀ i,i<xs.length→Transition (p i) (q i) (p (i+1))) ∧
      inPairs xs.length q=xs ∧ outPairs xs.length q p=ys := by
  induction h with
  | nil s=>
    refine ⟨fun _=>0,fun _=>s,rfl,rfl,?_,?_,?_⟩
    · intro i hi
      simp at hi
    · simp [inPairs]
    · simp [outPairs]
  | @cons s t u x xs ys ht hw ih =>
    obtain ⟨q,p,h0,hL,hT,hIn,hOut⟩ := ih
    let q' : Nat→Nat := fun i=>if i=0 then x else q (i-1)
    let p' : Nat→State := fun i=>if i=0 then s else p (i-1)
    have hqs (i : Nat) : q' (i+1)=q i := by simp [q']
    have hps (i : Nat) : p' (i+1)=p i := by simp [p']
    refine ⟨q',p',rfl,?_,?_,?_,?_⟩
    · change p' (xs.length+1)=u
      rw [hps,hL]
    · intro i hi
      cases i with
      | zero=>simpa [q',p',h0] using ht
      | succ i=>
        have hii : i<xs.length := by simpa using hi
        simp only [Nat.succ_eq_add_one,hqs,hps]
        exact hT i hii
    · change List.ofFn (fun i : Fin (xs.length+1)=>q' i.val)=x::xs
      rw [List.ofFn_succ]
      have hTail : List.ofFn (fun i : Fin xs.length=>q' i.succ.val)=inPairs xs.length q := by
        unfold inPairs
        congr 1
      rw [hTail,hIn]
      rfl
    · change List.ofFn (fun i : Fin (xs.length+1)=>
        emit (p' i.val) (q' i.val) (p' (i.val+1)).high)=emit s x t.high::ys
      rw [List.ofFn_succ]
      have hTail : List.ofFn (fun i : Fin xs.length=>
          emit (p' i.succ.val) (q' i.succ.val) (p' (i.succ.val+1)).high)=
          outPairs xs.length q p := by
        unfold outPairs
        congr 1
      rw [hTail,hOut]
      simp [p',q',h0]

theorem complete_path {a b:Word} (h:CompleteStep a b)
    (L:Nat) (q:Nat→Nat) (ha:foldPrefix L q=a):
    ∃ p,Accepts L q p ∧ pathOutput L q p=b:=by
  obtain ⟨f,s,ys,hf,hw,ht,hy,hc⟩:=h
  obtain ⟨r,p,h0,hL,htr,hin,hout⟩:=trace_of_walk hw
  have hA:inPairs (L/2) q=a.pairs:=congrArg Word.pairs ha
  have hN:L/2=a.pairs.length:=by
    have e:=congrArg List.length hA
    simpa [inPairs] using e
  have hC:inputCenter L q=a.center:=congrArg Word.center ha
  have hEq:∀i,i<L/2→q i=r i:=by
    intro i hi
    have e:inPairs (L/2) q=inPairs (L/2) r:=by rw [hA,hN,hin]
    have hd:=congrArg (fun xs:List Nat=>xs[i]?) e
    simpa [inPairs,List.getElem?_ofFn,hi] using hd
  refine ⟨p,⟨⟨f,hf,h0⟩,?_,?_⟩,?_⟩
  · intro i hi
    rw [hEq i hi]
    exact htr i (by omega)
  · rw [hN,hL,hC]
    exact ht
  · have he:outPairs (L/2) q p=ys:=by
      have e:outPairs (L/2) q p=outPairs (L/2) r p:=by
        unfold outPairs
        congr 1
        funext i
        rw [hEq i.val i.isLt]
      rw [e,hN,hout]
    unfold pathOutput
    change (⟨outPairs (L/2) q p++(terminalExtra (p (L/2)) (inputCenter L q)).toList,
      terminalCenter (p (L/2)) (inputCenter L q)⟩:Word)=b
    rw [he,hN,hL,hC,hy,hc]

theorem complete_physical {a b:Word} (h:CompleteStep a b)
    (L:Nat) (q:Nat→Nat) (hAd:Admissible L q) (ha:foldPrefix L q=a):
    foldPrefix (nextWidth q L) (nextColumns q L)=b:=by
  obtain ⟨p,hp,he⟩:=complete_path h L q ha
  rw [←accepting_output L q p hAd hp]
  exact he

theorem raw_input_exists (a:Word):
    ∃ L q,foldPrefix L q=a:=by
  let m:=a.pairs.length
  let L:=2*m+a.center.toList.length
  let q:=fun i:Nat=>if i<m then a.pairs.getD i 0 else a.center.getD 0
  have hN:L/2=m:=by
    cases h:a.center <;> simp [L,h] <;> omega
  have hC:inputCenter L q=a.center:=by
    cases h:a.center <;> simp [inputCenter,L,q,h,hN] <;> omega
  have hP:inPairs (L/2) q=a.pairs:=by
    apply List.ext_getElem?
    intro i
    rw [inPairs,List.getElem?_ofFn,hN]
    by_cases hi:i<m
    · have hi':i<a.pairs.length:=hi
      simp [hi,q,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
    · have hi':a.pairs.length≤i:=by dsimp [m] at hi;omega
      simp [hi,List.getElem?_eq_none hi']
  refine ⟨L,q,?_⟩
  unfold foldPrefix
  change (⟨inPairs (L/2) q,inputCenter L q⟩:Word)=a
  rw [hP,hC]

theorem complete_realization {a b:Word} (h:CompleteStep a b):
    ∃ L q,Admissible L q ∧ foldPrefix L q=a:=by
  obtain ⟨L,q,hq⟩:=raw_input_exists a
  obtain ⟨p,hp,_⟩:=complete_path h L q hq
  refine ⟨L,symmetrize L q,reconstructed_admissible L q p hp,?_⟩
  rw [foldPrefix_symmetrize,hq]

#print axioms complete_path
#print axioms complete_physical
#print axioms complete_realization
end Fusion196.NeutralSwitchCompleteFamily
