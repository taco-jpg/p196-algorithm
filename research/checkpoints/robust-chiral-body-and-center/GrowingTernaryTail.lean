import RunCoverCertificate
import MultiwallRecharge
namespace Fusion196.GrowingTernaryTail
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.RunCoverCertificate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
def clock (t:Nat):Nat:=1-t%2
def bodyQ (t i:Nat):Nat:=
 (match t%6 with
 |0=>[4,10,10]
 |1=>[5,5,2]
 |2=>[10,10,4]
 |3=>[5,2,5]
 |4=>[10,4,10]
 |_=>[2,5,5]).getD (i%3) 0
def bodyP (t i:Nat):State:=
 Fusion196.MultiwallRecharge.decode (clock t) ((match t%6 with
 |0=>[20,15,31]
 |2=>[15,31,20]
 |4=>[31,20,15]
 |_=>[0,0,0]).getD (i%3) 0)
def innerCenter (t:Nat):Option Nat:=
 if t%4=1 then some 2 else if t%4=2 then some 4 else none
def innerWidth (t:Nat):Nat:=2+(t+1)/4
theorem q_red (t i:Nat):bodyQ t i=bodyQ (t%12) (i%3):=by
 have ht:(t%12)%6=t%6:=by omega
 have hi:(i%3)%3=i%3:=by omega
 simp [bodyQ,ht,hi]
theorem p_red (t i:Nat):bodyP t i=bodyP (t%12) (i%3):=by
 have ht:(t%12)%6=t%6:=by omega
 have hk:(t%12)%2=t%2:=by omega
 have hi:(i%3)%3=i%3:=by omega
 simp [bodyP,clock,ht,hk,hi]
theorem center_red (t:Nat):innerCenter t=innerCenter (t%12):=by
 have ht:(t%12)%4=t%4:=by omega
 simp [innerCenter,ht]
theorem width_red (t:Nat):innerWidth t%3=innerWidth (t%12)%3:=by
 unfold innerWidth
 omega
def Gate (t:Nat):Prop:=
 Terminal (bodyP t (innerWidth t)) (innerCenter t) ∧
 terminalCenter (bodyP t (innerWidth t)) (innerCenter t)=innerCenter (t+1) ∧
 (terminalExtra (bodyP t (innerWidth t)) (innerCenter t)).toList.length=(t+2)/4-(t+1)/4 ∧
 (∀v,terminalExtra (bodyP t (innerWidth t)) (innerCenter t)=some v→
      bodyQ (t+1) (innerWidth t)=v)
instance (t:Nat):Decidable (Gate t):=by
 unfold Gate
 infer_instance
theorem small_gate : ∀t:Fin 12,Gate t.val:=by decide
theorem gate (t:Nat):Gate t:=by
 have h:=small_gate ⟨t%12,by omega⟩
 have hP:bodyP t (innerWidth t)=bodyP (t%12) (innerWidth (t%12)):=by
   have ht:(t%12)%6=t%6:=by omega
   have hk:(t%12)%2=t%2:=by omega
   have hw:=width_red t
   simp [bodyP,clock,ht,hk,hw]
 have hQ:bodyQ (t+1) (innerWidth t)=bodyQ (t%12+1) (innerWidth (t%12)):=by
   have ht:(t%12+1)%6=(t+1)%6:=by omega
   have hw:=width_red t
   simp [bodyQ,ht,hw]
 have hC:innerCenter (t+1)=innerCenter (t%12+1):=by
   rw [center_red (t+1),center_red (t%12+1)]
   congr 1
   omega
 have hd:(t+2)/4-(t+1)/4=(t%12+2)/4-(t%12+1)/4:=by omega
 unfold Gate at h ⊢
 rw [hP,center_red t,hC,hd,hQ]
 exact h
def pairs (n:Nat)(q:Nat→Nat):List Nat:=List.ofFn (fun i:Fin n=>q i.val)
theorem prefix_walk (n:Nat)(q r:Nat→Nat)(p:Nat→State)
 (hT:∀i,i<n→Transition (p i) (q i) (p (i+1)))
 (hE:∀i,i<n→r i=emit (p i) (q i) (p (i+1)).high):
 Walk (p 0) (p n) (pairs n q) (pairs n r):=by
 induction n generalizing q r p with
 | zero=>exact Walk.nil _
 | succ n ih=>
   unfold pairs
   rw [List.ofFn_succ,List.ofFn_succ]
   simp only [Fin.val_zero,Fin.val_succ]
   rw [hE 0 (by omega)]
   exact Walk.cons (hT 0 (by omega))
     (ih (fun i=>q (i+1)) (fun i=>r (i+1)) (fun i=>p (i+1))
       (fun i hi=>hT (i+1) (by omega)) (fun i hi=>hE (i+1) (by omega)))
theorem pairs_snoc (q:Nat→Nat)(n:Nat):pairs n q++[q n]=pairs (n+1) q:=by
 apply List.ext_getElem
 · simp [pairs]
 · intro i hi hj
   by_cases h:i<n
   · rw [List.getElem_append_left (by simpa [pairs] using h)]
     simp only [pairs,List.getElem_ofFn]
   · have he:i=n:=by simp [pairs] at hi;omega
     subst i
     rw [List.getElem_append_right (by simp [pairs])]
     simp only [pairs,List.length_ofFn,Nat.sub_self,List.getElem_cons_zero,List.getElem_ofFn]

theorem growing_tail_exists (q:Nat→Nat→Nat)(p:Nat→Nat→State)(R:Nat→Nat)(shift:Fin 3)
 (hHead:∀t,p t 0=initial (clock t))
 (hTr:∀t i,Transition (p t i) (q t i) (p t (i+1)))
 (hE:∀t i,q (t+1) i=emit (p t i) (q t i) (p t (i+1)).high)
 (hTail:∀t i,R t≤i→q t i=bodyQ t (i+shift.val) ∧ p t i=bodyP t (i+shift.val))
 (hSlack:∃B,∀t,R t<B+(t+1)/4)
 (hHigh:∀t,∃i,i<3 ∧ 9<q t i):
 Lychrel196.DecimalLychrelExistence:=by
 obtain ⟨B,hB⟩:=hSlack
 let m:=fun t=>3*(B+2)+2-shift.val+(t+1)/4
 let W:=fun t=> (⟨pairs (m t) (q t),innerCenter t⟩:Word)
 have hR:∀t,R t<m t:=by intro t;have :=hB t;have hs:=shift.isLt;dsimp [m];omega
 have hM:∀t,(m t+shift.val)%3=innerWidth t%3:=by
   intro t
   have hs:=shift.isLt
   dsimp [m,innerWidth]
   omega
 have hP:∀t,p t (m t)=bodyP t (innerWidth t):=by
   intro t
   rw [(hTail t _ (by have:=hR t;omega)).2,p_red t,p_red t,hM]
 have hQ:∀t,q (t+1) (m t)=bodyQ (t+1) (innerWidth t):=by
   intro t
   have ht:=hB (t+1)
   have hs:=shift.isLt
   rw [(hTail (t+1) _ (by dsimp [m];omega)).1,q_red (t+1),q_red (t+1),hM]
 have hStep:∀t,CompleteStep (W t) (W (t+1)):=by
   intro t
   obtain ⟨hT,hC,hLen,hExtra⟩:=gate t
   have hm:m (t+1)=m t+(terminalExtra (p t (m t)) (innerCenter t)).toList.length:=by
     rw [hP,hLen]
     dsimp [m]
     omega
   refine ⟨clock t,p t (m t),pairs (m t) (q (t+1)),by unfold clock;omega,?_,?_,?_,?_⟩
   · rw [←hHead t]
     exact prefix_walk _ _ _ _ (fun i _=>hTr t i) (fun i _=>hE t i)
   · rw [hP];exact hT
   · change pairs (m t) (q (t+1))++(terminalExtra (p t (m t)) (innerCenter t)).toList=pairs (m (t+1)) (q (t+1))
     rw [hm]
     cases h:terminalExtra (p t (m t)) (innerCenter t) with
     |none=>simp
     |some v=>
       simp only [Option.toList_some,List.length_cons,List.length_nil,Nat.zero_add]
       have hv:=h
       rw [hP] at hv
       rw [←hExtra _ hv,←hQ t,pairs_snoc]
   · rw [hP];exact hC
 apply complete_language_exists (fun w=>∃t,w=W t)
 · exact ⟨W 0,0,rfl⟩
 · intro w hw
   obtain ⟨t,rfl⟩:=hw
   exact ⟨W (t+1),⟨t+1,rfl⟩,hStep t⟩
 · intro w hw
   obtain ⟨t,rfl⟩:=hw
   obtain ⟨i,hi,hq⟩:=hHigh t
   have him:i<m t:=by have hs:=shift.isLt;dsimp [m];omega
   let j:=R t
   have hj:j<m t:=hR t
   have hy:q t j=bodyQ t (j+shift.val):=(hTail t j (Nat.le_refl _)).1
   have hb:∀a:Fin 12,∀b:Fin 3,bodyQ a.val b.val≠0 ∧ bodyQ a.val b.val≠11:=by decide
   obtain ⟨h0,h11⟩:=hb ⟨t%12,by omega⟩ ⟨(j+shift.val)%3,by omega⟩
   exact ⟨⟨q t i,List.mem_ofFn.mpr ⟨⟨i,him⟩,rfl⟩,hq⟩,
      bodyQ (t%12) ((j+shift.val)%3),List.mem_ofFn.mpr ⟨⟨j,hj⟩,by rw [hy,q_red]⟩,h0,h11⟩
#print axioms growing_tail_exists
end Fusion196.GrowingTernaryTail
