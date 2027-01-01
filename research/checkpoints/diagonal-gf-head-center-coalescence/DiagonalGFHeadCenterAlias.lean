import RunCoverCertificate
namespace Fusion196.DiagonalGFHeadCenterAlias
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def ok (s t:State) : List Nat → List Nat → Bool
  | [],[] => decide (s=t)
  | x::xs,y::ys => [0,1].any (fun b =>
      let u:=nextState s x b
      decide (Transition s x u) && decide (emit s x b=y) && ok u t xs ys)
  | _,_=>false

theorem ok_sound (s t:State)(xs ys:List Nat)(h:ok s t xs ys=true):
    Walk s t xs ys:=by
  induction xs generalizing s ys with
  |nil=>
    cases ys with
    |nil=>
      have he:s=t:=of_decide_eq_true h
      subst t
      exact Walk.nil s
    |cons y ys=>simp [ok] at h
  |cons x xs ih=>
    cases ys with
    |nil=>simp [ok] at h
    |cons y ys=>
      rw [ok,List.any_eq_true] at h
      obtain ⟨b,_,hb⟩:=h
      dsimp only at hb
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      obtain ⟨⟨hT,hY⟩,hW⟩:=hb
      have hw:=ih (nextState s x b) ys hW
      have hB:(nextState s x b).high=b:=rfl
      exact hY ▸ (show Walk s t (x::xs) (emit s x b::ys) from by simpa only [hB] using Walk.cons hT hw)

structure Ports where
  a:State
  b:State
  c:State

def start:Ports:=⟨initial 1,initial 0,initial 1⟩
def X:Ports:=⟨⟨1,0,0,5,true⟩,⟨0,1,0,-1,true⟩,⟨1,0,1,2,true⟩⟩
def Y:Ports:=⟨⟨1,0,0,1,true⟩,⟨0,0,0,-1,true⟩,⟨1,1,0,0,true⟩⟩
def Z:Ports:=⟨⟨1,0,0,1,true⟩,⟨0,0,0,-1,true⟩,⟨1,1,1,1,true⟩⟩

def Trace (s t:Ports)(xs ws:List Nat):Prop:=
  ∃ys zs,Walk s.a t.a xs ys ∧ Walk s.b t.b ys zs ∧ Walk s.c t.c zs ws

theorem append_trace {s t u:Ports}{xs ws as bs:List Nat}
    (h:Trace s t xs ws)(g:Trace t u as bs):Trace s u (xs++as) (ws++bs):=by
  obtain ⟨ys,zs,h0,h1,h2⟩:=h
  obtain ⟨ys',zs',g0,g1,g2⟩:=g
  exact ⟨ys++ys',zs++zs',appendWalk h0 g0,appendWalk h1 g1,appendWalk h2 g2⟩

def P:List Nat:=[17,13,14,5]
def Q:List Nat:=[8,13,5,1]
def A:List Nat:=[1,4,1]
def M:List Nat:=[5,5,5]
def O:List Nat:=[5,5,2]

theorem head:Trace start X P Q:=by
  refine ⟨[8,12,9,10],[17,5,0,1],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

theorem aXY:Trace X Y A O:=by
  refine ⟨[6,5,5],[13,10,10],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

theorem aXZ:Trace X Z A O:=by
  refine ⟨[6,5,5],[13,10,10],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

theorem aYY:Trace Y Y A O:=by
  refine ⟨[2,5,5],[4,10,10],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

theorem aYZ:Trace Y Z A O:=by
  refine ⟨[2,5,5],[4,10,10],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

theorem mZX:Trace Z X M O:=by
  refine ⟨[6,10,10],[13,1,1],?_,?_,?_⟩
  all_goals apply ok_sound <;> decide +kernel

def body : List Bool → List Nat
  | []=>[]
  | false::bs=>A++body bs
  | true::bs=>A++M++body bs

def image : List Bool → List Nat
  | []=>[]
  | false::bs=>O++image bs
  | true::bs=>O++O++image bs

theorem tiles (bs:List Bool)(s:Ports)(hs:s=X∨s=Y):
    ∃t,(t=X∨t=Y)∧Trace s t (body bs) (image bs):=by
  induction bs generalizing s with
  |nil=>exact ⟨s,hs,[],[],Walk.nil _,Walk.nil _,Walk.nil _⟩
  |cons b bs ih=>
    cases b with
    |false=>
      obtain ⟨t,ht,hW⟩:=ih Y (Or.inr rfl)
      have hA:Trace s Y A O:=by
        rcases hs with rfl|rfl
        · exact aXY
        · exact aYY
      exact ⟨t,ht,by simpa only [body,image] using append_trace hA hW⟩
    |true=>
      obtain ⟨t,ht,hW⟩:=ih X (Or.inl rfl)
      have hA:Trace s Z A O:=by
        rcases hs with rfl|rfl
        · exact aXZ
        · exact aYZ
      exact ⟨t,ht,by simpa only [body,image,List.append_assoc] using append_trace (append_trace hA mZX) hW⟩

def end0:State:=⟨1,0,0,1,true⟩
def end1:State:=⟨0,0,0,-1,true⟩
def end2:State:=⟨1,1,1,1,true⟩

theorem close_exact {s:Ports}{xs ys zs ws:List Nat}
    (hy:Walk start.a s.a xs ys)(hz:Walk start.b s.b ys zs)(hw:Walk start.c s.c zs ws)(d e:Nat)
    (h0:Walk s.a end0 [1] [d])
    (h1:Walk s.b end1 [d,5] [e,10])
    (h2:Walk s.c end2 [e,10] [5,5]):
    CompleteStep ⟨xs++[1],some 4⟩ ⟨ys++[d,5],none⟩ ∧
      CompleteStep ⟨ys++[d,5],none⟩ ⟨zs++[e,10],none⟩ ∧
      CompleteStep ⟨zs++[e,10],none⟩ ⟨ws++[5,5],some 2⟩:=by
  refine ⟨?_,?_,?_⟩
  · refine ⟨1,end0,ys++[d],by decide,appendWalk hy h0,?_,?_,?_⟩
    · change Terminal end0 (some 4);decide
    · have he:(terminalExtra end0 (some 4)).toList=[5]:=by decide
      rw [he,List.append_assoc]
      rfl
    · change terminalCenter end0 (some 4)=none;decide
  · refine ⟨0,end1,zs++[e,10],by decide,appendWalk hz h1,?_,?_,?_⟩
    · change Terminal end1 none;decide
    · have he:(terminalExtra end1 none).toList=[]:=by decide
      rw [he,List.append_nil]
    · change terminalCenter end1 none=none;decide
  · refine ⟨1,end2,ws++[5,5],by decide,appendWalk hw h2,?_,?_,?_⟩
    · change Terminal end2 none;decide
    · have he:(terminalExtra end2 none).toList=[]:=by decide
      rw [he,List.append_nil]
    · change terminalCenter end2 none=some 2;decide

theorem close_aux {s:Ports}{xs ws:List Nat}
    (h:Trace start s xs ws)(d e:Nat)
    (h0:Walk s.a end0 [1] [d])
    (h1:Walk s.b end1 [d,5] [e,10])
    (h2:Walk s.c end2 [e,10] [5,5]):
    ∃b c:Word,CompleteStep ⟨xs++[1],some 4⟩ b ∧ CompleteStep b c ∧
        CompleteStep c ⟨ws++[5,5],some 2⟩:=by
  obtain ⟨ys,zs,hy,hz,hw⟩:=h
  refine ⟨⟨ys++[d,5],none⟩,⟨zs++[e,10],none⟩,?_,?_,?_⟩
  · refine ⟨1,end0,ys++[d],by decide,appendWalk hy h0,?_,?_,?_⟩
    · change Terminal end0 (some 4);decide
    · have he:(terminalExtra end0 (some 4)).toList=[5]:=by decide
      rw [he,List.append_assoc]
      rfl
    · change terminalCenter end0 (some 4)=none;decide
  · refine ⟨0,end1,zs++[e,10],by decide,appendWalk hz h1,?_,?_,?_⟩
    · change Terminal end1 none;decide
    · have he:(terminalExtra end1 none).toList=[]:=by decide
      rw [he,List.append_nil]
    · change terminalCenter end1 none=none;decide
  · refine ⟨1,end2,ws++[5,5],by decide,appendWalk hw h2,?_,?_,?_⟩
    · change Terminal end2 none;decide
    · have he:(terminalExtra end2 none).toList=[]:=by decide
      rw [he,List.append_nil]
    · change terminalCenter end2 none=some 2;decide

theorem close {s:Ports}{xs ws:List Nat}(hs:s=X∨s=Y)(h:Trace start s xs ws):
    ∃b c:Word,CompleteStep ⟨xs++[1],some 4⟩ b ∧ CompleteStep b c ∧
      CompleteStep c ⟨ws++[5,5],some 2⟩:=by
  rcases hs with rfl|rfl
  · apply close_aux h 6 13 <;> apply ok_sound <;> decide +kernel
  · apply close_aux h 2 4 <;> apply ok_sound <;> decide +kernel

def source (bs:List Bool):Word:=⟨P++body bs++[1],some 4⟩
def target (bs:List Bool):Word:=⟨Q++image bs++[5,5],some 2⟩

theorem actual_gfg (bs:List Bool):
    ∃b c:Word,CompleteStep (source bs) b ∧ CompleteStep b c ∧
      CompleteStep c (target bs):=by
  obtain ⟨t,ht,hT⟩:=tiles bs X (Or.inl rfl)
  exact close ht (append_trace head hT)

def tileCount : List Bool→Nat
  | []=>0
  | false::bs=>1+tileCount bs
  | true::bs=>2+tileCount bs

theorem image_count (bs:List Bool):image bs=copies O (tileCount bs):=by
  induction bs with
  |nil=>rfl
  |cons b bs ih=>
    cases b <;> simp only [image,tileCount,ih] <;>
      rw [Nat.add_comm] <;> simp only [copies,List.append_assoc]

theorem target_count (bs cs:List Bool)(h:tileCount bs=tileCount cs):target bs=target cs:=by
  unfold target
  rw [image_count,image_count,h]

open Fusion196.RunCoverCertificate

theorem good_prefix (x:Nat)(xs ys:List Nat)(hx:x∈xs)(h:9<x∧x≠11)(c:Option Nat):
    Good ⟨xs++ys,c⟩:=by
  have hm:x∈xs++ys:=List.mem_append_left _ hx
  exact ⟨⟨x,hm,h.1⟩,⟨x,hm,by omega,h.2⟩⟩

theorem actual_gfg_safe (bs:List Bool):
    ∃b c:Word,CompleteStep (source bs) b ∧ CompleteStep b c ∧
      CompleteStep c (target bs) ∧ Good (source bs) ∧ Good b ∧ Good c ∧ Good (target bs):=by
  obtain ⟨t,ht,y,z,hY,hZ,hW⟩:=tiles bs X (Or.inl rfl)
  have h0:Walk start.a X.a P [8,12,9,10]:=by apply ok_sound;decide +kernel
  have h1:Walk start.b X.b [8,12,9,10] [17,5,0,1]:=by apply ok_sound;decide +kernel
  have h2:Walk start.c X.c [17,5,0,1] Q:=by apply ok_sound;decide +kernel
  have hs:Good (source bs):=by
    simpa only [source,List.append_assoc] using good_prefix 17 P (body bs++[1]) (by decide) (by decide) (some 4)
  have ht':Good (target bs):=by
    simpa only [target,List.append_assoc] using good_prefix 13 Q (image bs++[5,5]) (by decide) (by decide) (some 2)
  rcases ht with rfl|rfl
  · have hA:Walk X.a end0 [1] [6]:=by apply ok_sound;decide +kernel
    have hB:Walk X.b end1 [6,5] [13,10]:=by apply ok_sound;decide +kernel
    have hC:Walk X.c end2 [13,10] [5,5]:=by apply ok_sound;decide +kernel
    obtain ⟨u,v,w⟩:=close_exact (appendWalk h0 hY) (appendWalk h1 hZ) (appendWalk h2 hW) 6 13 hA hB hC
    refine ⟨_,_,u,v,w,hs,?_,?_,ht'⟩
    · simpa only [List.append_assoc] using good_prefix 12 [8,12,9,10] (y++[6,5]) (by decide) (by decide) none
    · simpa only [List.append_assoc] using good_prefix 17 [17,5,0,1] (z++[13,10]) (by decide) (by decide) none
  · have hA:Walk Y.a end0 [1] [2]:=by apply ok_sound;decide +kernel
    have hB:Walk Y.b end1 [2,5] [4,10]:=by apply ok_sound;decide +kernel
    have hC:Walk Y.c end2 [4,10] [5,5]:=by apply ok_sound;decide +kernel
    obtain ⟨u,v,w⟩:=close_exact (appendWalk h0 hY) (appendWalk h1 hZ) (appendWalk h2 hW) 2 4 hA hB hC
    refine ⟨_,_,u,v,w,hs,?_,?_,ht'⟩
    · simpa only [List.append_assoc] using good_prefix 12 [8,12,9,10] (y++[2,5]) (by decide) (by decide) none
    · simpa only [List.append_assoc] using good_prefix 17 [17,5,0,1] (z++[4,10]) (by decide) (by decide) none

open DecimalDigits FoldedDecimal
theorem actual_realized (bs:List Bool):
    ∃L q,Admissible L q ∧ foldPrefix L q=source bs ∧
      foldPrefix (nextWidth (nextColumns (nextColumns q L) (nextWidth q L))
          (nextWidth (nextColumns q L) (nextWidth q L)))
        (nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
          (nextWidth (nextColumns q L) (nextWidth q L)))=target bs:=by
  obtain ⟨b,c,h0,h1,h2⟩:=actual_gfg bs
  obtain ⟨L,q,ha,hq⟩:=complete_realization h0
  have hb:=complete_physical h0 L q ha hq
  have ab:=NormalizationBridge.admissible_next q L ha
  have hc:=complete_physical h1 (nextWidth q L) (nextColumns q L) ab hb
  have ac:=NormalizationBridge.admissible_next (nextColumns q L) (nextWidth q L) ab
  exact ⟨L,q,ha,hq,complete_physical h2 _ _ ac hc⟩

#print axioms actual_gfg_safe
#print axioms actual_realized
#print axioms actual_gfg
#print axioms target_count
end Fusion196.DiagonalGFHeadCenterAlias
