import StrictGFMaskCertificate
namespace Fusion196.StrictGFMaskLanguage
open Agent107.FoldedTransducer Fusion196.StrictGFMaskCertificate
set_option autoImplicit false
set_option warningAsError true

structure Arc where
  src : Nat
  dst : Nat
  input : Nat
  output : Nat
structure Finish where
  src : Nat
  input : Option Nat
  extra : List Nat
  output : Option Nat
structure Mask where
  states : List Nat
  portOf : Nat→Port
  starts : List Nat
  arcs : List Arc
  ends : List Finish

inductive Read (M:Mask) : Nat→Word→Word→Prop
  | stop (e:Finish) : e∈M.ends→Read M e.src ⟨[],e.input⟩ ⟨e.extra,e.output⟩
  | cons (e:Arc) {u v:Word} :
    e∈M.arcs→Read M e.dst u v→
    Read M e.src ⟨e.input::u.pairs,u.center⟩ ⟨e.output::v.pairs,v.center⟩

def Accept (M:Mask) (u:Word):Prop:=∃s,s∈M.starts∧∃v,Read M s u v

def advance (M:Mask) (U:List Nat) (x:Nat):List Nat :=
  M.states.filter fun t=>M.arcs.any fun e=>decide (e.src∈U∧e.dst=t∧e.input=x)

theorem advance_sound (M:Mask) (U:List Nat) (x t:Nat)
    (h:t∈advance M U x):∃e,e∈M.arcs∧e.src∈U∧e.dst=t∧e.input=x:=by
  have h0: M.arcs.any (fun e=>decide (e.src∈U∧e.dst=t∧e.input=x))=true :=
    (List.mem_filter.mp h).2
  obtain ⟨e,he,hb⟩:=List.any_eq_true.mp h0
  exact ⟨e,he,of_decide_eq_true hb⟩

def Inclusion (M N:Mask) (R:Nat→List Nat→Prop):Prop:=
  (∀s,s∈M.starts→R s N.starts) ∧
  (∀e U,e∈M.arcs→R e.src U→R e.dst (advance N U e.output)) ∧
  (∀e U,e∈M.ends→R e.src U→∃s,s∈U∧∃v,Read N s ⟨e.extra,e.output⟩ v)

theorem inclusion_aux (M N:Mask) (R:Nat→List Nat→Prop)
    (h:Inclusion M N R) {s:Nat}{u v:Word} (hr:Read M s u v):
    ∀U,R s U→∃j,j∈U∧∃w,Read N j v w:=by
  induction hr with
  | stop e he=>
    intro U hR
    exact h.2.2 e U he hR
  | cons e he ht ih=>
    intro U hR
    obtain ⟨j,hj,w,hw⟩:=ih (advance N U e.output) (h.2.1 e U he hR)
    obtain ⟨f,hf,hfU,hfd,hfi⟩:=advance_sound N U e.output j hj
    rw [←hfd] at hw
    have hn:=Read.cons f hf hw
    rw [hfi] at hn
    exact ⟨f.src,hfU,_,hn⟩

theorem inclusion (M N:Mask) (R:Nat→List Nat→Prop)
    (h:Inclusion M N R) {s:Nat}{u v:Word} (hs:s∈M.starts)(hr:Read M s u v):
    Accept N v:=inclusion_aux M N R h hr N.starts (h.1 s hs)

def Sound (p:Fin 4) (M:Mask):Prop:=
  (∀s,s∈M.starts→Cap p (M.portOf s)) ∧
  (∀e,e∈M.arcs→Edge (M.portOf e.src) (M.portOf e.dst) e.input e.output) ∧
  (∀e,e∈M.ends→End (M.portOf e.src) e.input e.extra e.output)

theorem read_trace (p:Fin 4)(M:Mask)(h:Sound p M)
    {s:Nat}{u v:Word}(hr:Read M s u v):
    ∃t zs extra,Trace (M.portOf s) (M.portOf t) u.pairs zs∧
      End (M.portOf t) u.center extra v.center∧zs++extra=v.pairs:=by
  induction hr with
  | stop e he=>
    exact ⟨e.src,[],e.extra,Trace.nil _,h.2.2 e he,rfl⟩
  | cons e he ht ih=>
    obtain ⟨t,zs,extra,htr,hend,heq⟩:=ih
    refine ⟨t,e.output::zs,extra,Trace.cons (h.2.1 e he) htr,hend,?_⟩
    simp [heq]

theorem read_macro (p:Fin 4)(M:Mask)(h:Sound p M)
    {s:Nat}{u v:Word}(hs:s∈M.starts)(hr:Read M s u v):
    Macro p u v :=by
  obtain ⟨t,zs,extra,htr,hend,heq⟩:=read_trace p M h hr
  exact ⟨M.portOf s,M.portOf t,zs,extra,h.1 s hs,htr,hend,heq⟩

theorem mask_exists (M:Fin 4→Mask)(R:Fin 4→Nat→List Nat→Prop)
    (hSound:∀p,Sound p (M p))
    (hInc:∀p,Inclusion (M p) (M (next p)) (R p))
    (hNon:∃p u,Accept (M p) u):
    Lychrel196.DecimalLychrelExistence :=by
  apply StrictGFMaskCertificate.existence (fun p u=>Accept (M p) u) hNon
  intro p u hu
  obtain ⟨s,hs,v,hr⟩:=hu
  exact ⟨v,inclusion (M p) (M (next p)) (R p) (hInc p) hs hr,
    read_macro p (M p) (hSound p) hs hr⟩
#print axioms inclusion
#print axioms read_macro
#print axioms mask_exists
end Fusion196.StrictGFMaskLanguage
