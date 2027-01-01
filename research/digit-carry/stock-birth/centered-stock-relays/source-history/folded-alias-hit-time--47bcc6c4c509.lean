import NeutralSwitchNumeric
namespace Fusion196.FoldedAliasHitTime
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option warningAsError true

theorem same_next {n m:Nat}{w:Word}(hn:Realizes n w)(hm:Realizes m w):step n=step m:=by
  obtain ⟨L,d,hd,hL⟩:=hn
  obtain ⟨M,e,he,hM⟩:=hm
  have H:foldPrefix L (columnSum d L)=foldPrefix M (columnSum e M):=hL.trans hM.symm
  have hP:=congrArg Word.pairs H
  have hHalf:L/2=M/2:=by simpa [foldPrefix] using congrArg List.length hP
  have hC:=congrArg Word.center H
  have hParity:L%2=M%2:=by
    by_cases a:L%2=0 <;> by_cases b:M%2=0 <;> simp [foldPrefix,inputCenter,a,b] at hC ⊢ <;> omega
  have hW:L=M:=by omega
  subst M
  have hOrd:∀i,i<L/2→columnSum d L i=columnSum e L i:=by
    intro i hi
    have h:=congrArg (fun xs:List Nat=>xs[i]?) hP
    simpa [foldPrefix,List.getElem?_ofFn,hi] using h
  have hMid:L%2=1→columnSum d L (L/2)=columnSum e L (L/2):=by
    intro h
    simp [foldPrefix,inputCenter,h] at hC
    exact hC
  have hAll:∀i,i<L→columnSum d L i=columnSum e L i:=by
    intro i hi
    by_cases ha:i<L/2
    · exact hOrd i ha
    · by_cases hb:i=L/2∧L%2=1
      · rw [hb.1];exact hMid hb.2
      · have hh:L-1-i<L/2:=by omega
        rw [columnSum_symmetric d L i hi,columnSum_symmetric e L i hi]
        exact hOrd _ hh
  have hD:step n=value (columnSum d L) L:=by
    rw [←hd.2.2.2,Lychrel196.step,reverse10_value d L hd.2.1 (Or.inr hd.2.2.1)]
    exact (value_add d (reflected d L) L).symm
  have hE:step m=value (columnSum e L) L:=by
    rw [←he.2.2.2,Lychrel196.step,reverse10_value e L he.2.1 (Or.inr he.2.2.1)]
    exact (value_add e (reflected e L) L).symm
  rw [hD,hE,value_congr _ _ _ hAll]

def FirstHit (n h:Nat):Prop:=Palindrome (orbit n h)∧∀i,i<h→¬Palindrome (orbit n i)

theorem common_future_hit {n m a b h:Nat}
    (hEq:orbit n a=orbit m b)
    (hN:∀i,i<a→¬Palindrome (orbit n i))
    (hM:FirstHit m h)(hb:b≤h):FirstHit n (a+(h-b)):=by
  rcases hM with ⟨hPal,hFree⟩
  constructor
  · rw [LychrelCertificates.orbit_add,hEq,←LychrelCertificates.orbit_add,show b+(h-b)=h by omega]
    exact hPal
  · intro i hi
    by_cases hlt:i<a
    · exact hN i hlt
    · rw [show i=a+(i-a) by omega,LychrelCertificates.orbit_add,hEq,←LychrelCertificates.orbit_add]
      exact hFree _ (by omega)

#print axioms same_next
#print axioms common_future_hit
end Fusion196.FoldedAliasHitTime
