"""Exact positive selected dual mixed graph gates, no full combined graph.
Marked predecessor sharing identical reach-parent tuple is checked once and
reused in the construction of original MixedGraphCert. All other arcs have
independent exact finite gates. Source data split, proof range aggregates.
"""
from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'combined-hc-rank-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(ims):return ''.join('import '+m+'\n' for m in ims)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def write(n,s):(p/(n+'.lean')).write_text(s+f'end {ns}\n')
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
def tup(z):return '('+','.join(map(str,z))+')'
def bfmt(z):return str(z).lower()
mods=[]
for kind,R,S,key in [('H','(223*29)','fullProfile','graphH'),('C','(223*145)','center2Profile','graphC')]:
 P='HCGraph'+kind;V='hcGraph'+kind;g=D[key];L=len(g['nodes']);parts=[]
 for i in range(0,L,256):
  j=i//256+1;m=P+'Blocks'+str(j);parts.append(m);mods.append(m)
  # L is literal in parts, proof definitions use abbrev count in assembly.
  s=header(['CombinedPhysicalEligible','MixedGraphCertificate'])+f'''def {V}NodePart{j} : List (List (MixedNode HCStates {R})) := {block(g['nodes'][i:i+256],tup,(0,0,0))}
def {V}ParentPart{j} : List (List (Fin {L} × Nat × Nat)) := {block(g['parents'][i:i+256],tup,(0,0,0))}
def {V}MarkedPart{j} : List (List Bool) := {block(g['marks'][i:i+256],bfmt,False)}
def {V}PredPart{j} : List (List (Fin {L} × Nat × Nat)) := {block(g['pred'][i:i+256],tup,(0,0,0))}
def {V}MaskPart{j} : List (List Nat) := {block(g['nodeMasks'][i:i+256],str,0)}
''';write(m,s)
 s=header(parts+['HCMinRank'])+f'''abbrev {P}Count := {L}
def {V}NodeBlocks : List (List (MixedNode HCStates {R})) := {' ++ '.join(V+'NodePart'+str(j+1) for j in range(len(parts)))}
def {V}ParentBlocks : List (List (Fin {P}Count × Nat × Nat)) := {' ++ '.join(V+'ParentPart'+str(j+1) for j in range(len(parts)))}
def {V}MarkedBlocks : List (List Bool) := {' ++ '.join(V+'MarkedPart'+str(j+1) for j in range(len(parts)))}
def {V}PredBlocks : List (List (Fin {P}Count × Nat × Nat)) := {' ++ '.join(V+'PredPart'+str(j+1) for j in range(len(parts)))}
def {V}MaskBlocks : List (List Nat) := {' ++ '.join(V+'MaskPart'+str(j+1) for j in range(len(parts)))}
def {V}Node (i : Fin {P}Count) := fastLookup 16 {V}NodeBlocks i.val
def {V}Parent (i : Fin {P}Count) := fastLookup 16 {V}ParentBlocks i.val
def {V}Marked (i : Fin {P}Count) := fastLookup 16 {V}MarkedBlocks i.val
def {V}Pred (i : Fin {P}Count) := fastLookup 16 {V}PredBlocks i.val
def {V}Mask (i : Fin {P}Count) := fastLookup 16 {V}MaskBlocks i.val
instance {V}DecArc (a b : MixedNode HCStates {R}) (q o : Nat) : Decidable (MixedArc hcProfile {S} a b q o) := inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ hcProfile.step a.2.1 q=b.2.1 ∧ {S}.step a.2.2 o=b.2.2))
def {V}ReachCheck (i : Fin {P}Count) : Prop := i.val=0 ∨ (({V}Parent i).1.val<i.val ∧ MixedArc hcProfile {S} ({V}Node ({V}Parent i).1) ({V}Node i) ({V}Parent i).2.1 ({V}Parent i).2.2)
instance {V}DecReach (i : Fin {P}Count) : Decidable ({V}ReachCheck i) := inferInstanceAs (Decidable (i.val=0 ∨ (({V}Parent i).1.val<i.val ∧ MixedArc hcProfile {S} ({V}Node ({V}Parent i).1) ({V}Node i) ({V}Parent i).2.1 ({V}Parent i).2.2)))
/-- If the marked predecessor is exactly the already checked nonorigin
    reach parent (same vertex AND input/output labels), reuse that arc. -/
def {V}PredCheck (i : Fin {P}Count) : Prop := {V}Marked i=true → {V}Marked ({V}Pred i).1=true ∧
    (({V}Pred i={V}Parent i ∧ i.val≠0) ∨ MixedArc hcProfile {S} ({V}Node ({V}Pred i).1) ({V}Node i) ({V}Pred i).2.1 ({V}Pred i).2.2)
instance {V}DecPred (i : Fin {P}Count) : Decidable ({V}PredCheck i) := inferInstanceAs (Decidable ({V}Marked i=true → {V}Marked ({V}Pred i).1=true ∧ (({V}Pred i={V}Parent i ∧ i.val≠0) ∨ MixedArc hcProfile {S} ({V}Node ({V}Pred i).1) ({V}Node i) ({V}Pred i).2.1 ({V}Pred i).2.2)))
/-- A bit is certified only when an original finish row has a legal
    terminal slot and strictly decreases the min projection rank. -/
def {V}LowerRow (i : Fin {P}Count) (z : Fin 11) (r : FinishRow) : Bool :=
  if hs : r.slot<11 then decide (hcRank{kind} ({S}.run ({V}Node i).2.2 r.extra.toList,⟨r.slot,hs⟩)<hcMinRank (({V}Node i).2.1,z)) else false

def {V}MaskGate (i : Fin {P}Count) : Prop := {V}Mask i=0 ∨ {V}Marked i=true ∧
  (List.finRange 11).all (fun z => if ({V}Mask i).testBit z.val then (finishRows ({V}Node i).1.val z.val).any ({V}LowerRow i z) else true)=true
instance {V}DecMaskGate (i : Fin {P}Count) : Decidable ({V}MaskGate i) := inferInstanceAs (Decidable ({V}Mask i=0 ∨ {V}Marked i=true ∧ (List.finRange 11).all (fun z => if ({V}Mask i).testBit z.val then (finishRows ({V}Node i).1.val z.val).any ({V}LowerRow i z) else true)=true))

theorem {V}_origin : {V}Node 0=mixedOrigin hcProfile {S} := by decide +kernel
#print axioms {V}_origin
''';data=P+'Data';mods.append(data);write(data,s)
 ck=16;batch=3;ranges=[];checks=[]
 for start in range(0,L,ck*batch):
  fin=min(start+ck*batch,L);ss=header([data]);names=[]
  for i in range(start,fin,ck):
   k=min(ck,fin-i);n=f'{V}_check_chunk{i}';names.append((i,k,n));ss+=f'theorem {n} : ∀ (a : Fin {k}), let i : Fin {P}Count := ⟨a.val+{i},by change a.val+{i}<{L}; have := a.isLt; omega⟩; {V}ReachCheck i ∧ {V}PredCheck i ∧ {V}MaskGate i := by decide +kernel\n#print axioms {n}\n'
  rn=f'{V}_range{start}';ranges.append((start,fin,rn));ss+=f'theorem {rn} (i : Fin {P}Count) (hlo : {start}≤i.val) (hhi : i.val<{fin}) : {V}ReachCheck i ∧ {V}PredCheck i ∧ {V}MaskGate i := by\n'
  for j,(i,k,n) in enumerate(names):
   ind='  '+'  '*j
   if i+k<fin:ss+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';ss+=ind[:-2]+'· '
   else:ss+=ind
   ss+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by change (i.val-{i})+{i}<{L}; omega⟩ : Fin {P}Count)=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({n} ⟨i.val-{i},hh⟩)\n'
   if i+k<fin:ss+=ind[:-2]+'·\n'
  ss+=f'#print axioms {rn}\n';m=P+'Checks'+str(start//(ck*batch)+1);mods.append(m);checks.append(m);write(m,ss)
 ss=header(checks)+f'theorem {V}_check : ∀ (i : Fin {P}Count), {V}ReachCheck i ∧ {V}PredCheck i ∧ {V}MaskGate i := by\n  intro i\n  have hbound : i.val<{L} := i.isLt\n'
 for j,(start,fin,rn) in enumerate(ranges):
  ind='  '+'  '*j
  if fin<L:ss+=f'{ind}by_cases hh{start} : i.val<{fin}\n';ind+='  ';ss+=ind[:-2]+'· '
  else:ss+=ind
  ss+=f'exact {rn} i (by omega) (by omega)\n'
  if fin<L:ss+=ind[:-2]+'·\n'
 ss+=f'''#print axioms {V}_check
def {V}Cert : MixedGraphCert hcProfile {S} {P}Count where
  pos := by decide
  node := {V}Node
  parent := {V}Parent
  mark := {V}Marked
  pred := {V}Pred
  origin := {V}_origin
  reach i := ({V}_check i).1
  cofinal i := by
    intro hm
    have hp := ({V}_check i).2.1 hm
    refine ⟨hp.1,?_⟩
    rcases hp.2 with ⟨he,hne⟩|ha
    · rcases ({V}_check i).1 with hz|⟨_,ha⟩
      · exact False.elim (hne hz)
      · rw [he]
        exact ha
    · exact ha

/-- Exact assigned bit at a selected source node: one physical mixed link
    to a coarse target with rank strictly below BOTH source projections. -/
theorem {V}_mask_sound (i : Fin {P}Count) (z : Fin 11)
    (hb : ({V}Mask i).testBit z.val=true) :
    ∃ b, CofinalBetween hcProfile {S} (({V}Node i).2.1,z) b ∧
      hcRank{kind} b<hcMinRank (({V}Node i).2.1,z) := by
  rcases ({V}_check i).2.2 with h0|⟨hm,hall⟩
  · rw [h0] at hb; simp at hb
  · have hz := (List.all_eq_true.mp hall) z (List.mem_ofFn.mpr ⟨_,rfl⟩)
    rw [if_pos hb] at hz
    obtain ⟨r,hr,hl⟩ := List.any_eq_true.mp hz
    unfold {V}LowerRow at hl
    split at hl
    next hs =>
      have hc := mixed_cert_cofinal hcProfile {S} {V}Cert i hm
      exact ⟨_,mixed_cofinal_terminal hcProfile {S} ({V}Node i) hc z r hr hs,of_decide_eq_true hl⟩
    next _ => contradiction
#print axioms {V}_mask_sound
''';m=P+'Exact';mods.append(m);write(m,ss)
(p/'combined-hc-graph-modules.txt').write_text('\n'.join(mods)+'\n');print('graph modules',len(mods))
