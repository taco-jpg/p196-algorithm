import RunCoverCertificate
namespace Fusion196.StrictGFMaskCertificate
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.RunCoverCertificate
set_option autoImplicit false
set_option warningAsError true

structure Port where
  g : State
  f : State

def gHead (p:Fin 4) : List Nat :=
  ([[17,5,0],[17,6,11],[17,8,17],[17,13,14]] : List (List Nat)).getD p.val []
def fHead (p:Fin 4) : List Nat :=
  ([[8,13,5],[8,14,8],[8,16,16],[8,12,9]] : List (List Nat)).getD p.val []
def next (p:Fin 4) : Fin 4 := ⟨(p.val+1)%4,by omega⟩
def gWord (p:Fin 4) (w:Word) : Word := ⟨gHead p ++ w.pairs,w.center⟩
def fWord (p:Fin 4) (w:Word) : Word := ⟨fHead p ++ w.pairs,w.center⟩

def Edge (s t:Port) (x z:Nat) : Prop :=
  Transition s.g x t.g ∧
  Transition s.f (emit s.g x t.g.high) t.f ∧
  z=emit s.f (emit s.g x t.g.high) t.f.high

inductive Trace : Port→Port→List Nat→List Nat→Prop
  | nil (s:Port):Trace s s [] []
  | cons {s t u:Port}{x z:Nat}{xs zs:List Nat}:
    Edge s t x z→Trace t u xs zs→Trace s u (x::xs) (z::zs)

theorem trace_walks {s t:Port}{xs zs:List Nat}(h:Trace s t xs zs):
    ∃ys,Walk s.g t.g xs ys ∧ Walk s.f t.f ys zs := by
  induction h with
  |nil s=>exact ⟨[],Walk.nil s.g,Walk.nil s.f⟩
  |cons he ht ih=>
    rcases ih with ⟨ys,hg,hf⟩
    rcases he with ⟨he,he',rfl⟩
    exact ⟨_,Walk.cons he hg,Walk.cons he' hf⟩

def Cap (p:Fin 4) (s:Port):Prop:=
    Walk (initial 1) s.g (gHead p) (fHead p) ∧
    Walk (initial 0) s.f (fHead p) (gHead (next p))

def End (s:Port) (c:Option Nat) (extra:List Nat) (d:Option Nat):Prop :=
  ∃t e,Terminal s.g c ∧
    Walk s.f t (terminalExtra s.g c).toList e ∧
    Terminal t (terminalCenter s.g c) ∧
    e++(terminalExtra t (terminalCenter s.g c)).toList=extra ∧
    terminalCenter t (terminalCenter s.g c)=d


def port (l h d L H:Nat):Port :=
  ⟨⟨1,l,h,Int.ofNat d,true⟩,⟨0,L,H,-1,true⟩⟩
instance (s t:Port)(x z:Nat):Decidable (Edge s t x z) := by
  unfold Edge
  infer_instance
theorem cap00:Cap (⟨0,by decide⟩:Fin 4) (port 0 0 0 0 0) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,0,0,true⟩:State)) (by decide) (Walk.nil (⟨1,0,0,0,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))⟩
theorem cap01:Cap (⟨0,by decide⟩:Fin 4) (port 0 1 1 0 0) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,0,5,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,1,1,true⟩:State)) (by decide) (Walk.nil (⟨1,0,1,1,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))⟩
theorem cap10:Cap (⟨1,by decide⟩:Fin 4) (port 1 0 1 0 0) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,1,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,0,1,true⟩:State)) (by decide) (Walk.nil (⟨1,1,0,1,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))⟩
theorem cap11:Cap (⟨1,by decide⟩:Fin 4) (port 1 1 2 0 0) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,1,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,1,2,true⟩:State)) (by decide) (Walk.nil (⟨1,1,1,2,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,0,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,0,0,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,0,0,-1,true⟩:State)))))⟩
theorem cap20:Cap (⟨2,by decide⟩:Fin 4) (port 1 0 7 1 1) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,1,9,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.nil (⟨1,1,0,7,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))⟩
theorem cap21:Cap (⟨2,by decide⟩:Fin 4) (port 1 1 8 1 1) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,0,7,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,0,1,9,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,1,8,true⟩:State)) (by decide) (Walk.nil (⟨1,1,1,8,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))⟩
theorem cap30:Cap (⟨3,by decide⟩:Fin 4) (port 1 0 4 1 1) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,1,8,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,1,4,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,0,4,true⟩:State)) (by decide) (Walk.nil (⟨1,1,0,4,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))⟩
theorem cap31:Cap (⟨3,by decide⟩:Fin 4) (port 1 1 5 1 1) := by
  exact ⟨(Walk.cons (t:=(⟨1,1,1,8,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,1,4,true⟩:State)) (by decide) (Walk.cons (t:=(⟨1,1,1,5,true⟩:State)) (by decide) (Walk.nil (⟨1,1,1,5,true⟩:State))))),(Walk.cons (t:=(⟨0,0,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.cons (t:=(⟨0,1,1,-1,true⟩:State)) (by decide) (Walk.nil (⟨0,1,1,-1,true⟩:State)))))⟩

theorem finite_edge (l h d L H x h' H':Nat)
    (hx:x≤18)(h1:h'≤1)(h2:H'≤1)
    (he:(x+h')/10=h)
    (hy:(x+l)%10+d≤18)
    (hf:((x+l)%10+d+H')/10=H):
  let y:=(x+l)%10+d
  Edge (port l h d L H)
    (port ((x+l)/10) h' ((x+h')%10) ((y+L)/10) H') x
    ((y+L)%10+(y+H')%10):=by
  dsimp only
  simp [Edge,port,emit,Transition,nextState,hx,h1,h2,he,hy,hf]

theorem even_end (l h d L H:Nat)(hh:l=h)(hd:d≤9)(hf:(2*d+L)/10=H):
    End (port l h d L H) none [] (some (2*((2*d+L)%10))) :=by
  refine ⟨(port l h d L H).f,[],?_,?_,?_,?_,?_⟩
  · simp [port,Terminal,hh]
  · exact Walk.nil _
  · simp [port,Terminal,terminalCenter,hf]
    omega
  · rfl
  · rfl

theorem odd_end (l h d L H c:Nat)(hc:c≤9)(hg:(2*c+l)/10=h)
    (hy:(2*c+l)%10+d≤18)
    (hL:((2*c+l)%10+d+L)/10≤1)
    (hf:((2*c+l)%10+d+((2*c+l)%10+d+L)/10)/10=H):
    let y:=(2*c+l)%10+d
    let b:=(y+L)/10
    End (port l h d L H) (some (2*c))
      [(y+L)%10+(y+b)%10] none :=by
  dsimp only
  let y:=(2*c+l)%10+d
  let b:=(y+L)/10
  let t:State:=⟨0,b,b,-1,true⟩
  refine ⟨t,[(y+L)%10+(y+b)%10],?_,?_,?_,?_,?_⟩
  · simp [port,Terminal,hg]
    omega
  · change Walk (port l h d L H).f t [y] [(y+L)%10+(y+b)%10]
    have he:Transition (port l h d L H).f y t:=by
      unfold Transition
      simp [port,t,nextState,hy,hL,hf,b,y]
    exact Walk.cons he (Walk.nil t)
  · simp [port,t,Terminal,terminalCenter]
  · rfl
  · rfl

#print axioms finite_edge
#print axioms even_end
#print axioms odd_end

def Macro (p:Fin 4) (u v:Word):Prop :=
  ∃s t zs extra,Cap p s ∧ Trace s t u.pairs zs ∧
    End t u.center extra v.center ∧ zs++extra=v.pairs

theorem macro_complete (p:Fin 4) (u v:Word) (h:Macro p u v):
    ∃w,CompleteStep (gWord p u) (fWord p w) ∧
      CompleteStep (fWord p w) (gWord (next p) v) := by
  obtain ⟨s,t,zs,extra,hcap,htrace,hend,hv⟩:=h
  obtain ⟨ys,hg,hf⟩:=trace_walks htrace
  obtain ⟨r,e,htg,he,htr,heq,hc⟩:=hend
  let w:Word:=⟨ys++(terminalExtra t.g u.center).toList,terminalCenter t.g u.center⟩
  refine ⟨w,?_,?_⟩
  · refine ⟨1,t.g,fHead p++ys,by decide,appendWalk hcap.1 hg,htg,?_,rfl⟩
    simp [gWord,fWord,w,List.append_assoc]
  · refine ⟨0,r,gHead (next p)++zs++e,by decide,?_,htr,?_,hc⟩
    · change Walk (initial 0) r (fHead p++(ys++(terminalExtra t.g u.center).toList)) (gHead (next p)++zs++e)
      rw [←List.append_assoc]
      exact appendWalk (appendWalk hcap.2 hf) he
    · change (gHead (next p)++zs++e)++(terminalExtra r (terminalCenter t.g u.center)).toList=gHead (next p)++v.pairs
      simp only [List.append_assoc]
      rw [heq,hv]

theorem gGood (p:Fin 4) (u:Word):Good (gWord p u):=by
  have h:17∈(gWord p u).pairs:=by
    have hp:p.val=0∨p.val=1∨p.val=2∨p.val=3:=by omega
    rcases hp with hp|hp|hp|hp <;> simp [gWord,gHead,hp]
  exact ⟨⟨17,h,by decide⟩,17,h,by decide,by decide⟩

theorem fGood (p:Fin 4) (u:Word):Good (fWord p u):=by
  have hp:p.val=0∨p.val=1∨p.val=2∨p.val=3:=by omega
  rcases hp with hp|hp|hp|hp
  · have h:13∈(fWord p u).pairs:=by simp [fWord,fHead,hp]
    exact ⟨⟨13,h,by decide⟩,13,h,by decide,by decide⟩
  · have h:14∈(fWord p u).pairs:=by simp [fWord,fHead,hp]
    exact ⟨⟨14,h,by decide⟩,14,h,by decide,by decide⟩
  · have h:16∈(fWord p u).pairs:=by simp [fWord,fHead,hp]
    exact ⟨⟨16,h,by decide⟩,16,h,by decide,by decide⟩
  · have h:12∈(fWord p u).pairs:=by simp [fWord,fHead,hp]
    exact ⟨⟨12,h,by decide⟩,12,h,by decide,by decide⟩

/-- Any nonempty inductive language of true finite GF macros with the known
four-phase head cycle is a genuine decimal Lychrel existence certificate.
No restriction on body width, periodicity, or number of masks. -/
theorem existence (A:Fin 4→Word→Prop)
    (hNon:∃p u,A p u)
    (hNext:∀p u,A p u→∃v,A (next p) v∧Macro p u v):
    Lychrel196.DecimalLychrelExistence := by
  let B : Word→Prop:=fun x=>
    (∃p u,A p u∧x=gWord p u) ∨
    (∃p u v w,A p u∧A (next p) v∧
      CompleteStep (gWord p u) (fWord p w)∧
      CompleteStep (fWord p w) (gWord (next p) v)∧x=fWord p w)
  apply complete_language_exists B
  · obtain ⟨p,u,hu⟩:=hNon
    exact ⟨gWord p u,Or.inl ⟨p,u,hu,rfl⟩⟩
  · intro x hx
    rcases hx with ⟨p,u,hu,rfl⟩|⟨p,u,v,w,hu,hv,h1,h2,rfl⟩
    · obtain ⟨v,hv,hm⟩:=hNext p u hu
      obtain ⟨w,h1,h2⟩:=macro_complete p u v hm
      exact ⟨fWord p w,Or.inr ⟨p,u,v,w,hu,hv,h1,h2,rfl⟩,h1⟩
    · exact ⟨gWord (next p) v,Or.inl ⟨next p,v,hv,rfl⟩,h2⟩
  · intro x hx
    rcases hx with ⟨p,u,_,rfl⟩|⟨p,u,v,w,_,_,_,_,rfl⟩
    · exact gGood p u
    · exact fGood p w

#print axioms macro_complete
#print axioms existence
end Fusion196.StrictGFMaskCertificate
