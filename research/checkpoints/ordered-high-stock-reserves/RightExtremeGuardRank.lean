import SingletonRelay
namespace Fusion196.RightExtremeGuardRank
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
def guard (p x b:Nat):Nat×Nat:=
  let k:=(x+b)/10
  if p=3 then ((x+1)%10+8+k,0)
  else if k=0 then (17,1)
  else ((x+1)%10+(x+b)%10,0)
def rank (p x:Nat):Nat:=([15,15,15,15,15,15,15,15,15,15,11,11,11,11,11,7,7,3,0,14,14,14,14,14,14,14,14,14,14,10,10,10,10,10,2,6,2,0,13,13,13,13,13,13,13,13,13,13,5,5,5,1,9,5,5,1,0,12,8,8,8,8,8,4,4,0,12,8,8,8,8,8,4,4,0,0]:List Nat).getD (p*19+x) 0
theorem rankBoundFinite : ∀ p:Fin 4,∀x:Fin 19,rank p.val x.val≤15:=by decide +kernel
theorem rankStepFinite : ∀ p:Fin 4,∀ x:Fin 19,∀ b:Fin 2,
    (guard p.val x.val b.val).1<19 ∧
    16*(guard p.val x.val b.val).2+
      rank ((p.val+1)%4) (guard p.val x.val b.val).1≤3+rank p.val x.val:=by decide +kernel
def run (p x:Nat) : List (Fin 2)→Nat×Nat
  | [] => (0,x)
  | b::bs =>
    let z:=guard p x b.val
    let R:=run ((p+1)%4) z.1 bs
    (z.2+R.1,R.2)
theorem run_rank (p x:Nat) (bs:List (Fin 2)) (hp:p<4) (hx:x<19):
    (run p x bs).2<19 ∧
    16*(run p x bs).1+rank ((p+bs.length)%4) (run p x bs).2≤
      3*bs.length+rank p x:=by
  induction bs generalizing p x with
  | nil=>
    have hp0:p%4=p:=Nat.mod_eq_of_lt hp
    simp [run,hx,hp0]
  | cons b bs ih=>
    let z:=guard p x b.val
    have hz: z.1<19 ∧ 16*z.2+rank ((p+1)%4) z.1≤3+rank p x:=
      rankStepFinite ⟨p,hp⟩ ⟨x,hx⟩ b
    have hp':(p+1)%4<4:=Nat.mod_lt _ (by decide)
    obtain ⟨hr,hi⟩:=ih ((p+1)%4) z.1 hp' hz.1
    have hPhase:(((p+1)%4)+bs.length)%4=(p+(b::bs).length)%4:=by
      simp only [List.length_cons]
      omega
    simp only [run]
    change (run ((p+1)%4) z.1 bs).2<19 ∧
      16*(z.2+(run ((p+1)%4) z.1 bs).1)+
      rank ((p+(b::bs).length)%4) (run ((p+1)%4) z.1 bs).2≤
        3*(b::bs).length+rank p x
    refine ⟨hr,?_⟩
    rw [←hPhase]
    simp only [List.length_cons]
    omega
theorem run_bound (p x:Nat) (bs:List (Fin 2)) (hp:p<4) (hx:x<19):
    16*(run p x bs).1≤3*bs.length+15:=by
  have h:=run_rank p x bs hp hx
  have hb:=rankBoundFinite ⟨p,hp⟩ ⟨x,hx⟩
  change rank p x≤15 at hb
  omega
theorem twentyfour (p x:Nat) (bs:List (Fin 2)) (hp:p<4) (hx:x<19) (hL:bs.length=24):
    (run p x bs).1≤5:=by
  have h:=run_bound p x bs hp hx
  omega
theorem flat_local (a s t:State) (x:Nat) (h18:Transition a 18 s) (hx:Transition s x t)
    (hg:a.overflow=0) (hl:a.low=1):
    emit a 18 s.high=17+s.high ∧
    emit s x t.high=(x+1)%10+(x+t.high)%10 ∧
    s.high=(x+t.high)/10:=by
  have hL:s.low=(18+a.low)/10:=congrArg State.low h18.2.2.2.2
  have hh:s.high≤1:=h18.2.2.1
  have hs:s.overflow=0:=by
    have h:=congrArg State.overflow h18.2.2.2.2
    exact h.trans hg
  have hsL:s.low=1:=by rw [hl] at hL;omega
  refine ⟨?_,?_,hx.2.2.2.1.symm⟩
  · simp [emit,hg,hl]
    omega
  · simp [emit,hs,hsL]
theorem grow_local (a s t:State) (x:Nat) (h18:Transition a 18 s) (hx:Transition s x t)
    (hg:a.overflow=1) (hl:a.low=1) (hd:a.delay.toNat=9):
    emit a 18 s.high=18 ∧
    emit s x t.high=(x+1)%10+8+s.high ∧
    s.high=(x+t.high)/10:=by
  have hL:s.low=(18+a.low)/10:=congrArg State.low h18.2.2.2.2
  have hh:s.high≤1:=h18.2.2.1
  have hs:s.overflow=1:=by
    have h:=congrArg State.overflow h18.2.2.2.2
    exact h.trans hg
  have hsL:s.low=1:=by rw [hl] at hL;omega
  have hD:=congrArg State.delay h18.2.2.2.2
  have hD0:s.delay=Int.ofNat ((18+s.high)%10):=by simpa [nextState,hg] using hD
  have hD1:s.delay.toNat=(18+s.high)%10:=by rw [hD0,Int.ofNat_eq_coe,Int.toNat_ofNat]
  refine ⟨?_,?_,hx.2.2.2.1.symm⟩
  · simp [emit,hg,hl,hd]
  · simp only [emit,hs,Nat.one_ne_zero,if_false,hsL,hD1]
    omega
#print axioms rankStepFinite
#print axioms run_bound
#print axioms twentyfour
#print axioms flat_local
#print axioms grow_local
end Fusion196.RightExtremeGuardRank
