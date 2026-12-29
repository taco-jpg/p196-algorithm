from pathlib import Path
m='HybridProfileRankChecks6Part4';s=Path(m+'.lean').read_text();h=s[:s.index('theorem ')];end=s[s.rfind('\nend '):];parts=[];wrap=''
for a in range(92,96):
 offsets=[(0,11)] if a==92 else [(0,6),(6,5)];names=[]
 for off,k in offsets:
  mod=f'HybridRankDense{a}Center{off}';name=f'full_rank_dense_{a}_{off}';parts.append(mod);names.append(name)
  txt=f'theorem {name} : ∀ (q : Fin {k}), let z : Fin 11 := ⟨q.val+{off},by have := q.isLt; omega⟩; fullIndividualCheck {a} z=true ∧ FullGroupEvidence {a} z := by decide +kernel\n#print axioms {name}\n';Path(mod+'.lean').write_text(h+txt+end)
 wrap+=f'theorem full_rank_dense_{a} (z : Fin 11) : fullIndividualCheck {a} z=true ∧ FullGroupEvidence {a} z := by\n'
 if a==92:wrap+=f'  simpa only [Nat.add_zero] using ({names[0]} z)\n'
 else:
  wrap+=f'''  by_cases h : z.val<6
  · have he : (⟨z.val+0,by omega⟩ : Fin 11)=z := Fin.ext (by change z.val+0=z.val; omega)
    simpa only [he] using ({names[0]} ⟨z.val,h⟩)
  · have ht : z.val-6<5 := by have := z.isLt; omega
    have he : (⟨z.val-6+6,by have := z.isLt; omega⟩ : Fin 11)=z := Fin.ext (by change z.val-6+6=z.val; omega)
    simpa only [he] using ({names[1]} ⟨z.val-6,ht⟩)
'''
 wrap+=f'#print axioms full_rank_dense_{a}\n'
wrap+='''theorem full_hybrid_rank_chunk92 : ∀ (a : Fin 4) (z : Fin 11), let i : Fin 223 := ⟨a.val+92,by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by
  intro a z
  have ha : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 := by have := a.isLt; omega
'''
for i,a in enumerate(range(92,96)):
 pref='  rcases ha with ha|ha\n  · ' if i==0 else ('  · rcases ha with ha|ha\n    · ' if i==1 else ('    · rcases ha with ha|ha\n      · ' if i==2 else '      · '))
 indent='  '*(i+2 if i<3 else 4)
 wrap+=pref+f'have he : (⟨a.val+92,by have := a.isLt; omega⟩ : Fin 223)={a} := Fin.ext (by change a.val+92={a}; omega)\n{indent}simpa only [he] using full_rank_dense_{a} z\n'
wrap+='#print axioms full_hybrid_rank_chunk92\n'
# indentation is fixed by nested bullets above; wrapper keeps original endpoint name.
Path(m+'.lean').write_text(''.join('import '+n+'\n' for n in parts)+h[h.index('namespace '):]+wrap+end)
order=Path('full-hybrid-rank-modules.txt');xs=order.read_text().split();i=xs.index(m);xs[i:i+1]=parts+[m];order.write_text('\n'.join(xs)+'\n');print('split dense chunk',parts)
