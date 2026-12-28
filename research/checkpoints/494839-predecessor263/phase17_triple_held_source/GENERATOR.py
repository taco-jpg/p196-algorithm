from pathlib import Path
import hashlib
import json

R = Path('/workspace/scratch/494839441414')
D = R/'semantic_pending/phase17_three_future'
old_path = D/'source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean'
new_path = D/'split/source/P196/W20ScalarT240/Terminal17ThreeFutureAlgebra.lean'

def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

allowed={0:{(11,1),(16,0)},2:{(12,0),(14,0),(9,1),(14,1),(16,1),(18,1)},
         5:{(1,1),(6,0)},7:{(2,0),(4,0),(9,0),(6,1),(8,1)}}
old=old_path.read_text()
new=old
regions=[]
for k in [0,2,5,7]:
    before=f'theorem future_at_{k} : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,\n    FutureGate {k} r a b c d e f g h := by decide +kernel'
    lines=[f'theorem future_at_{k} : ∀ r : Fin 19, ∀ a b c d e f g h : Fin 2,',
           f'    FutureGate {k} r a b c d e f g h := by',
           '  intro r',
           '  have bound : r.val<19 := r.isLt',
           '  have values : '+' ∨ '.join(f'r.val={j}' for j in range(19))+' := by omega',
           '  have choices : '+' ∨ '.join(f'r=({j} : Fin 19)' for j in range(19))+' := by',
           '    rcases values with '+' | '.join('v'+str(j) for j in range(19))]
    for j in range(19):
        term=f'(Fin.ext v{j})'
        if j<18: term='(Or.inl '+term+')'
        for _ in range(j): term='(Or.inr '+term+')'
        lines.append('    · exact '+term)
    lines.append('  rcases choices with '+' | '.join('hr'+str(j) for j in range(19)))
    for r in range(19):
        lines.extend(['  · subst r','    intro a','    have hbound : a.val<2 := a.isLt',
                      '    have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by',
                      '      by_cases hz : a.val=0',
                      '      · exact Or.inl (Fin.ext hz)',
                      '      · exact Or.inr (Fin.ext (by omega))',
                      '    rcases ha with ha | ha'])
        for a in [0,1]:
            lines.append('    · subst a')
            if (r,a) in allowed[k]:
                lines.extend(['      intro b c d e f g h _ _ _ _',
                              f'      change TripleProfile {k} {r} {a}',
                              '      unfold TripleProfile SevenProfile',
                              '      decide'])
            else:
                lines.append('      decide +kernel')
    after='\n'.join(lines)
    assert new.count(before)==1
    new=new.replace(before,after)
    regions.append({'name':f'future_at_{k}','before':before,'after':after,
                    'before_pin':pin(before),'after_pin':pin(after)})
assert old.count('#print axioms')==new.count('#print axioms')==6
new_path.parent.mkdir(parents=True,exist_ok=True)
new_path.write_text(new)
inverse={'schema':'P196_PHASE17_TRIPLE_FINITE_SPLIT_INVERSE_V1',
         'basis':'Source-inferred preventive proof organization following Root retained fourth10 exit-9; no phase17 source has been invoked.',
         'baseline':pin(old),'current':pin(new),'regions':regions,
         'public_statements_preserved':True,'imports_options_and_audits_preserved':True,
         'actual_source_unchanged':'fe12d68fcf22442b0f2ab67a2b58607b9737a791',
         'native_invocations':0,'finite_predicate_evaluations':0}
path=D/'split/INVERSE.json';path.write_text(json.dumps(inverse,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':pin(new),'inverse':pin(path.read_bytes()),'path':str(new_path)},ensure_ascii=False))
