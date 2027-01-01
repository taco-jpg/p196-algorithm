import StrictGFMaskLanguage
namespace Fusion196.GuardedClockMask
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.StrictGFMaskLanguage Fusion196.RunCoverCertificate
set_option autoImplicit false
set_option warningAsError true

def nextPhase {T:Nat}(p:Fin T):Fin T:=⟨(p.val+1)%T,Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)⟩
def headed {T:Nat}(head:Fin T→List Nat)(p:Fin T)(w:Word):Word :=
  ⟨head p ++ w.pairs,w.center⟩

/-- The same finite mask datatype can carry a single-clock physical state
in its first port; no two-clock or periodic-body assumption. -/
def ClockSound {T:Nat}(head:Fin T→List Nat)(clock:Fin T→Nat)
    (p:Fin T)(M:Mask):Prop :=
  clock p≤1 ∧
  (∀s,s∈M.starts→Walk (initial (clock p)) (M.portOf s).g (head p) (head (nextPhase p))) ∧
  (∀e,e∈M.arcs→Transition (M.portOf e.src).g e.input (M.portOf e.dst).g ∧
    e.output=emit (M.portOf e.src).g e.input (M.portOf e.dst).g.high) ∧
  (∀e,e∈M.ends→Terminal (M.portOf e.src).g e.input ∧
    (terminalExtra (M.portOf e.src).g e.input).toList=e.extra ∧
    terminalCenter (M.portOf e.src).g e.input=e.output)

theorem read_physical {T:Nat}(head:Fin T→List Nat)(clock:Fin T→Nat)(p:Fin T)(M:Mask)
    (h:ClockSound head clock p M){s:Nat}{u v:Word}(hr:Read M s u v):
    ∃t ys,Walk (M.portOf s).g (M.portOf t).g u.pairs ys ∧
      Terminal (M.portOf t).g u.center ∧
      ys++(terminalExtra (M.portOf t).g u.center).toList=v.pairs ∧
      terminalCenter (M.portOf t).g u.center=v.center :=by
  induction hr with
  |stop e he=>
    obtain ⟨hT,hE,hC⟩:=h.2.2.2 e he
    exact ⟨e.src,[],Walk.nil _,hT,by simpa using hE,hC⟩
  |cons e he ht ih=>
    obtain ⟨t,ys,hW,hT,hY,hC⟩:=ih
    obtain ⟨hTr,hOut⟩:=h.2.2.1 e he
    refine ⟨t,e.output::ys,?_,hT,?_,hC⟩
    · rw [hOut]
      exact Walk.cons hTr hW
    · simp [hY]

theorem read_step {T:Nat}(head:Fin T→List Nat)(clock:Fin T→Nat)(p:Fin T)(M:Mask)
    (h:ClockSound head clock p M){s:Nat}{u v:Word}(hs:s∈M.starts)(hr:Read M s u v):
    CompleteStep (headed head p u) (headed head (nextPhase p) v) :=by
  obtain ⟨t,ys,hW,hT,hY,hC⟩:=read_physical head clock p M h hr
  refine ⟨clock p,(M.portOf t).g,head (nextPhase p)++ys,h.1,?_,hT,?_,hC⟩
  · exact appendWalk (h.2.1 s hs) hW
  · change (head (nextPhase p)++ys)++(terminalExtra (M.portOf t).g u.center).toList=
      head (nextPhase p)++v.pairs
    rw [List.append_assoc,hY]

theorem read_width_mono {M:Mask}{s:Nat}{u v:Word}(h:Read M s u v):
    u.pairs.length≤v.pairs.length :=by
  induction h with
  |stop e he=>simp
  |cons e he ht ih=>simp only [List.length_cons];omega

def MinAccept (M:Mask)(K:Nat)(w:Word):Prop:=Accept M w∧K≤w.pairs.length

/-- Inclusion relation with a saturated scanned-width counter. Terminals
shorter than K are excluded; ordinary transitions still exact. -/
def GuardedInclusion (M N:Mask)(K:Nat)(R:Nat→List Nat→Nat→Prop):Prop :=
  (∀s,s∈M.starts→R s N.starts 0) ∧
  (∀e U n,e∈M.arcs→R e.src U n→
    R e.dst (advance N U e.output) (min K (n+1))) ∧
  (∀e U,e∈M.ends→R e.src U K→∃s,s∈U∧∃v,Read N s ⟨e.extra,e.output⟩ v)

theorem guarded_aux (M N:Mask)(K:Nat)(R:Nat→List Nat→Nat→Prop)
    (h:GuardedInclusion M N K R){s:Nat}{u v:Word}(hr:Read M s u v):
    ∀U n,R s U n→n≤K→K≤n+u.pairs.length→
      ∃j,j∈U∧∃w,Read N j v w:=by
  induction hr with
  |stop e he=>
    intro U n hR hn hk
    have hnK:n=K:=by simpa using Nat.le_antisymm hn (by simpa using hk)
    subst n
    exact h.2.2 e U he hR
  |cons e he ht ih=>
    intro U n hR hn hk
    obtain ⟨j,hj,w,hw⟩:=ih (advance N U e.output) (min K (n+1))
      (h.2.1 e U n he hR) (Nat.min_le_left _ _) (by simp only [List.length_cons] at hk;omega)
    obtain ⟨f,hf,hfU,hfd,hfi⟩:=advance_sound N U e.output j hj
    rw [←hfd] at hw
    have hnW:=Read.cons f hf hw
    rw [hfi] at hnW
    exact ⟨f.src,hfU,_,hnW⟩

theorem guarded_inclusion (M N:Mask)(K:Nat)(R:Nat→List Nat→Nat→Prop)
    (h:GuardedInclusion M N K R){s:Nat}{u v:Word}(hs:s∈M.starts)(hr:Read M s u v)
    (hu:K≤u.pairs.length):MinAccept N K v:=by
  have hA:=guarded_aux M N K R h hr N.starts 0 (h.1 s hs) (by omega) (by simpa using hu)
  exact ⟨hA,Nat.le_trans hu (read_width_mono hr)⟩

theorem guarded_clock_exists {T:Nat}(head:Fin T→List Nat)(clock:Fin T→Nat)
    (M:Fin T→Mask)(K:Nat)(R:Fin T→Nat→List Nat→Nat→Prop)
    (hSound:∀p,ClockSound head clock p (M p))
    (hInc:∀p,GuardedInclusion (M p) (M (nextPhase p)) K (R p))
    (hHead:∀p,∃x,x∈head p∧9<x∧x≠11)
    (hNon:∃p u,MinAccept (M p) K u):
    Lychrel196.DecimalLychrelExistence :=by
  let A:Word→Prop:=fun w=>∃p u,MinAccept (M p) K u∧w=headed head p u
  apply complete_language_exists A
  · obtain ⟨p,u,hu⟩:=hNon
    exact ⟨headed head p u,p,u,hu,rfl⟩
  · intro w hw
    obtain ⟨p,u,hu,rfl⟩:=hw
    obtain ⟨⟨s,hs,v,hr⟩,hk⟩:=hu
    have hnext:=guarded_inclusion (M p) (M (nextPhase p)) K (R p) (hInc p) hs hr hk
    exact ⟨headed head (nextPhase p) v,⟨nextPhase p,v,hnext,rfl⟩,
      read_step head clock p (M p) (hSound p) hs hr⟩
  · intro w hw
    obtain ⟨p,u,hu,rfl⟩:=hw
    obtain ⟨x,hx,hx9,hx11⟩:=hHead p
    have hx':x∈(headed head p u).pairs:=List.mem_append_left _ hx
    exact ⟨⟨x,hx',hx9⟩,x,hx',by omega,hx11⟩

#print axioms read_step
#print axioms read_width_mono
#print axioms guarded_inclusion
#print axioms guarded_clock_exists
end Fusion196.GuardedClockMask
