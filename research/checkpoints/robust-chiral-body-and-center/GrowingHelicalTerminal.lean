import GrowingTernaryTail
namespace Fusion196.GrowingHelicalTerminal
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.RunCoverCertificate
open Fusion196.GrowingTernaryTail (clock pairs prefix_walk pairs_snoc)
set_option autoImplicit false
set_option warningAsError true

theorem helical_iter {α:Type} (f:Nat→Nat→α) (K:Nat)
 (h:∀t i,K+t/4≤i→f (t+4) (i+1)=f t i)
 (t i k:Nat) (hi:K+t/4≤i):f (t+4*k) (i+k)=f t i:=by
 induction k with
 |zero=>simp
 |succ k ih=>
   have ht:t+4*(k+1)=t+4*k+4:=by omega
   have hk:i+(k+1)=i+k+1:=by omega
   rw [ht,hk,h _ _ (by omega),ih]

/-- Complete nonperiodic left exterior, with a right region translating
one ordinary column every four clocks. Only the first true terminal
four-clock ledger is required; the actual terminus then follows the
helical translation forever. No stationary exterior or pure periodic
body hypothesis. -/
theorem existence (q:Nat→Nat→Nat) (p:Nat→Nat→State) (K:Nat)
 (m:Nat→Nat) (c:Nat→Option Nat)
 (hHead:∀t,p t 0=initial (clock t))
 (hTr:∀t i,Transition (p t i) (q t i) (p t (i+1)))
 (hE:∀t i,q (t+1) i=emit (p t i) (q t i) (p t (i+1)).high)
 (hQ:∀t i,K+t/4≤i→q (t+4) (i+1)=q t i)
 (hP:∀t i,K+t/4≤i→p (t+4) (i+1)=p t i)
 (hWidth:∀r,r<4→K+1≤m r ∧ 3≤m r)
 (hTerm:∀r,r<4→Terminal (p r (m r)) (c r))
 (hNext:∀r,r<4→m (r+1)=m r+(terminalExtra (p r (m r)) (c r)).toList.length)
 (hExtra:∀r,r<4→∀v,terminalExtra (p r (m r)) (c r)=some v→q (r+1) (m r)=v)
 (hC:∀r,r<4→terminalCenter (p r (m r)) (c r)=c (r+1))
 (hClose:m 4=m 0+1 ∧ c 4=c 0)
 (hSafe:∀t,∃i,i<3∧9<q t i∧q t i≠11):
 Lychrel196.DecimalLychrelExistence:=by
 let M:=fun t=>m (t%4)+t/4
 let C:=fun t=>c (t%4)
 let W:=fun t=>(⟨pairs (M t) (q t),C t⟩:Word)
 have hp:∀t,p t (M t)=p (t%4) (m (t%4)):=by
   intro t
   have ht:t=t%4+4*(t/4):=by omega
   have hw:=hWidth (t%4) (by omega)
   change p t (m (t%4)+t/4)=_
   calc
     p t (m (t%4)+t/4)=p (t%4+4*(t/4)) (m (t%4)+t/4) := congrArg (fun x=>p x (m (t%4)+t/4)) ht
     _ = p (t%4) (m (t%4)) := helical_iter p K hP _ _ _ (by omega)
 have hq:∀t,q (t+1) (M t)=q (t%4+1) (m (t%4)):=by
   intro t
   have ht:t+1=(t%4+1)+4*(t/4):=by omega
   have hw:=hWidth (t%4) (by omega)
   change q (t+1) (m (t%4)+t/4)=_
   calc
     q (t+1) (m (t%4)+t/4)=q ((t%4+1)+4*(t/4)) (m (t%4)+t/4) := congrArg (fun x=>q x (m (t%4)+t/4)) ht
     _ = q (t%4+1) (m (t%4)) := helical_iter q K hQ _ _ _ (by omega)
 have hm:∀t,M (t+1)=m (t%4+1)+t/4:=by
   intro t
   by_cases ht:t%4=3
   · have he:(t+1)%4=0:=by omega
     have hk:(t+1)/4=t/4+1:=by omega
     dsimp [M]
     rw [he,hk,ht,hClose.1]
     omega
   · have he:(t+1)%4=t%4+1:=by omega
     have hk:(t+1)/4=t/4:=by omega
     simp [M,he,hk]
 have hc:∀t,C (t+1)=c (t%4+1):=by
   intro t
   by_cases ht:t%4=3
   · have he:(t+1)%4=0:=by omega
     simp [C,ht,he,hClose.2]
   · have he:(t+1)%4=t%4+1:=by omega
     simp [C,he]
 have hStep:∀t,CompleteStep (W t) (W (t+1)):=by
   intro t
   have hr:t%4<4:=by omega
   have hm2:M (t+1)=M t+(terminalExtra (p t (M t)) (C t)).toList.length:=by
     rw [hm,hp]
     dsimp [M,C]
     rw [hNext _ hr]
     omega
   refine ⟨clock t,p t (M t),pairs (M t) (q (t+1)),by unfold clock;omega,?_,?_,?_,?_⟩
   · rw [←hHead t]
     exact prefix_walk _ _ _ _ (fun i _=>hTr t i) (fun i _=>hE t i)
   · change Terminal (p t (M t)) (C t)
     rw [hp]
     exact hTerm _ hr
   · change pairs (M t) (q (t+1))++(terminalExtra (p t (M t)) (C t)).toList=pairs (M (t+1)) (q (t+1))
     rw [hm2]
     cases h:terminalExtra (p t (M t)) (C t) with
     |none=>simp
     |some v=>
       simp only [Option.toList_some,List.length_cons,List.length_nil,Nat.zero_add]
       have hv:=h
       rw [hp] at hv
       rw [←hExtra _ hr _ hv,←hq t,pairs_snoc]
   · change terminalCenter (p t (M t)) (C t)=C (t+1)
     rw [hp,hc]
     exact hC _ hr
 apply complete_language_exists (fun w=>∃t,w=W t)
 · exact ⟨W 0,0,rfl⟩
 · intro w hw
   obtain ⟨t,rfl⟩:=hw
   exact ⟨W (t+1),⟨t+1,rfl⟩,hStep t⟩
 · intro w hw
   obtain ⟨t,rfl⟩:=hw
   obtain ⟨i,hi,hq,h11⟩:=hSafe t
   have him:i<M t:=by have :=(hWidth (t%4) (by omega)).2;dsimp [M];omega
   have hm:q t i∈(W t).pairs:=List.mem_ofFn.mpr ⟨⟨i,him⟩,rfl⟩
   exact ⟨⟨q t i,hm,hq⟩,q t i,hm,by omega,h11⟩

#print axioms helical_iter
#print axioms existence
end Fusion196.GrowingHelicalTerminal
