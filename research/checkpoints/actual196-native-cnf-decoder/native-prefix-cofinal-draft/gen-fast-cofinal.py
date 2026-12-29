import json,gzip,base64,re
from pathlib import Path
D=json.loads(gzip.decompress(base64.b64decode(Path('cofinal-data.json.gz.b64').read_text())))
B=16;C=len(D['nodes']);pad=(-C)%B
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
header=Path('CofinalNodeData.lean').read_text().split('abbrev CNodes')[0].replace('import TailRefinement','import FastLookup')
def t(v):return '('+','.join(map(str,v))+')'
def b(v):return str(v).lower()
def blockstr(data,fmt,padding):
 vals=list(data)+[padding]*((-len(data))%B)
 return '[\n'+',\n'.join('['+','.join(fmt(v) for v in vals[i:i+B])+']' for i in range(0,len(vals),B))+'\n]'
s=header
for prefix,ty,data,fmt,padding,old in [
 ('Node','JointCell 223',D['nodes'],t,[0,0,0],'nodeData'),
 ('Pred','Fin CNodes × Nat × Nat',D['markedParents'],t,[0,0,0],'predData'),
 ('Mark','Bool',D['marked'],b,False,'markData')]:
 low=prefix.lower();oldfun={'Node':'node','Pred':'pred','Mark':'marked'}[prefix]
 s+=f'''def fast{prefix}Blocks : List (List ({ty})) := {blockstr(data,fmt,padding)}
theorem fast{prefix}Lengths : ∀ l∈fast{prefix}Blocks, l.length=16 := by
  have H : fast{prefix}Blocks.all (fun l => decide (l.length=16)) = true := by decide +kernel
  intro l hl
  exact of_decide_eq_true (List.all_eq_true.mp H l hl)
theorem fast{prefix}Flatten : fast{prefix}Blocks.flatten = {old}.toList ++ List.replicate {pad} {fmt(padding)} := by decide +kernel
theorem old{prefix}Size : {old}.size = CNodes := by decide +kernel
def fast{prefix} (i : Fin CNodes) : {ty} := fastLookup 16 fast{prefix}Blocks i.val
theorem fast{prefix}_eq (i : Fin CNodes) : fast{prefix} i = {oldfun} i := by
  unfold fast{prefix} {oldfun}
  exact fastLookup_old_array 16 (by decide) fast{prefix}Blocks fast{prefix}Lengths
    {old} _ fast{prefix}Flatten i.val (by rw [old{prefix}Size]; exact i.isLt)
#print axioms fast{prefix}Lengths
#print axioms fast{prefix}Flatten
#print axioms old{prefix}Size
#print axioms fast{prefix}_eq
'''
s+='''def fastPredCheck (i : Fin CNodes) : Prop :=
  fastMark i = true → fastMark (fastPred i).1 = true ∧
    certArc (fastNode (fastPred i).1) (fastNode i) (fastPred i).2.1 (fastPred i).2.2
instance decFastPredCheck (i : Fin CNodes) : Decidable (fastPredCheck i) :=
  inferInstanceAs (Decidable (fastMark i = true → fastMark (fastPred i).1 = true ∧
    certArc (fastNode (fastPred i).1) (fastNode i) (fastPred i).2.1 (fastPred i).2.2))
theorem fast_pred_check_iff (i : Fin CNodes) : fastPredCheck i ↔ predCheck i := by
  unfold fastPredCheck predCheck
  simp only [fastMark_eq,fastPred_eq,fastNode_eq]
#print axioms fast_pred_check_iff
end '''+ns+'\n'
Path('FastNodeData.lean').write_text(s)
# Replace only the two unbuilt predecessor check modules. Retain all
# previously audited old predCheck chunks and their exact identities.
for name in ['CofinalNodeChecks4B','CofinalNodeChecks4']:
 p=Path(name+'.lean');s=p.read_text()
 Path(name+'.slow-block.txt').write_text(s)
 s=re.sub(r'^import \S+','import FastNodeData',s,count=1,flags=re.M)
 pattern=r'(theorem (pred_cert_chunk(\d+)) : ∀ \(a : Fin (\d+)\),\n    let i : Fin (\d+) := ⟨a.val\+\3,by have := a.isLt; omega⟩\n    predCheck i :=) by decide \+kernel'
 def rewrite(m):
  nm,off,k,C=m[2],m[3],m[4],m[5]
  return m[1]+f''' by
  have hf : ∀ (a : Fin {k}), let i : Fin {C} := ⟨a.val+{off},by have := a.isLt; omega⟩
      fastPredCheck i := by decide +kernel
  intro a
  exact (fast_pred_check_iff ⟨a.val+{off},by have := a.isLt; omega⟩).1 (hf a)'''
 s,n=re.subn(pattern,rewrite,s);assert n>0,(name,n)
 p.write_text(s)
# Change only unbuilt rank data lookups to small blocks; use bridge for
# selected node lookup/marked proofs. Exact source draft retained remotely.
p=Path('CofinalRankData.lean');s=p.read_text()
Path('CofinalRankData.slow-block.txt').write_text(s)
s=re.sub(r'^import \S+','import FastNodeData',s,count=1,flags=re.M)
def ary(r):return '#['+','.join(map(str,r))+']'
def wrow(r):return '#['+','.join(f'({n},{"none" if e is None else "some "+str(e)},{c})' for n,e,c in r)+']'
i=s.index('def rankData');j=s.index('def witRow')
s=s[:i]+f'''def rankBlocks : List (List (Array Nat)) := {blockstr(D['rank'],ary,[D['limit']]*11)}
def witnessBlocks : List (List (Array (Fin CNodes × Option Nat × Nat))) := {blockstr(D['witness'],wrow,[(0,None,0)]*11)}
def rankCell (x : FinalCell 223) : Nat := (fastLookup 16 rankBlocks x.1.val)[x.2.val]!
def wit (x : FinalCell 223) : Fin CNodes × Option Nat × Nat := (fastLookup 16 witnessBlocks x.1.val)[x.2.val]!
'''+s[j:]
s=s.replace('(node (wit x).1)','(fastNode (wit x).1)').replace('marked (wit x).1','fastMark (wit x).1')
p.write_text(s)
p=Path('CofinalRankExact.lean');s=p.read_text()
s=s.replace('  · refine Or.inr ⟨witTarget x,?_,hl⟩','  · refine Or.inr ⟨witTarget x,?_,hl⟩\n    rw [fastMark_eq] at hm\n    rw [fastNode_eq] at hi hr')
s=s.replace('    unfold witTarget\n    rw [he]','    unfold witTarget\n    rw [fastNode_eq,he]')
p.write_text(s)
print('Generated equivalent fast blocked lookup proposal, not compiled.')
