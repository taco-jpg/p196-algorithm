from pathlib import Path
import json
root=Path(__file__).resolve().parent.parent
p=root/'ten_ancestor_research'
data=json.loads((p/'ten_family_probe.json').read_text())['rows']
def ls(a):return '['+','.join(map(str,a))+']'
def cen(c):return 'none' if c is None else 'some '+str(c)
def st(s):return '⟨'+','.join('true' if x is True else 'false' if x is False else str(x) for x in s)+'⟩'
def actual(w):
 q=w['pairs']+([] if w['center'] is None else [w['center']])+w['pairs'][::-1]
 cs=[0];out=[]
 for x in q:
  v=x+cs[-1];out.append(v%10);cs.append(v//10)
 L=len(q);ext=out+[cs[-1]]
 return [(cs[-1],cs[i],cs[L-i],-1 if cs[-1]==0 else ext[L-i],i>0) for i in range(len(w['pairs'])+1)]
def emit(s,q,b):return (q+s[1])%10+((q+b)%10 if s[0]==0 else max(0,s[3]))
body='''import U18WidthProof

/-! Alternative unbounded-width incoming histories for U18. Six new exact
block steps join the already accepted stage4; all later edges are reused. -/
namespace P196.Direct196Nongrowth.U18TenAncestor599
open DecimalDigits FoldedDecimal Lychrel196
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.OrbitCuts Fusion196.Loops Fusion196.ArithmeticConflict622
open P196.Direct196Nongrowth.U18WidthFamily599
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private structure BlockStrip where
  pre : List Nat
  block : List Nat
  post : List Nat
  cen : Option Nat

private def BlockStrip.word (a : BlockStrip) (n : Nat) : Word :=
  ⟨a.pre ++ (copies a.block n ++ a.post),a.cen⟩

private structure BlockWitness where
  flag : Nat
  mid : State
  last : State
  left : List Nat
  loopHigh : List Nat
  right : List Nat
  emitted : List Nat

private def blockLegal (a b : BlockStrip) (v : BlockWitness) : Bool :=
  decide (v.flag≤1) &&
  walk (initial v.flag) v.mid a.pre b.pre v.left &&
  walk v.mid v.mid a.block b.block v.loopHigh &&
  walk v.mid v.last a.post v.emitted v.right &&
  decide (Terminal v.last a.cen) &&
  decide (b.post=v.emitted ++ (terminalExtra v.last a.cen).toList) &&
  decide (b.cen=terminalCenter v.last a.cen)

private theorem block_step (a b : BlockStrip) (v : BlockWitness)
    (h : blockLegal a b v=true) (n : Nat) : Step (a.word n) (b.word n) := by
  simp only [blockLegal,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hg,hl,hm,hr,ht,hp,hc⟩ := h
  have left := walk_segment _ _ _ _ _ hl
  have middle := walk_segment _ _ _ _ _ hm
  have right := walk_segment _ _ _ _ _ hr
  have path := left.join ((middle.pump n).join right)
  have result := path.finish ⟨v.flag,hg,rfl⟩ a.cen ht
  simpa only [BlockStrip.word,hp,hc,List.append_assoc] using result

'''
for t in range(7):
 w=data[1]['orbit'][t]
 body+=f'private def b{t} : BlockStrip := ⟨{ls(w["pairs"][:10])},{ls(w["pairs"][10:12])},{ls(w["pairs"][12:])},{cen(w["center"])}⟩\n'
for t in range(6):
 w=data[1]['orbit'][t];s=actual(w)
 emitted=[emit(s[i],w['pairs'][i],s[i+1][2]) for i in range(12,len(w['pairs']))]
 body+=f'private def e{t} : BlockWitness := ⟨{s[0][0]},{st(s[10])},{st(s[-1])},{ls([a[2] for a in s[1:11]])},{ls([a[2] for a in s[11:13]])},{ls([a[2] for a in s[13:]])},{ls(emitted)}⟩\n'
 body+=f'private theorem edge{t} : blockLegal b{t} b{t+1} e{t}=true := by decide\n'
(root/'U18TenAncestor.lean').write_text(body)
print('data source bytes',len(body.encode()))
print('join row',data[0]['orbit'][6])
