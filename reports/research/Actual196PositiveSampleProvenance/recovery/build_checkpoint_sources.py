"""Generate literal folded-checkpoint acceptance proofs from already verified values.
No trajectory is computed. Exact source/object/receipt pins are required.
"""
from pathlib import Path
import hashlib
import json
ROOT=Path('/workspace/scratch/41adaf5a294f')
OUT=ROOT/'research/lean/P196/FoldedDFAMonitor/ActualPositiveSamples'
DATA=ROOT/'defect_research/verified_positive_checkpoint_supplement.json'
EXPECTED='86a4c83cbf00f4ae365fe6b8cf850ae7af4f14160885a7b29eac4326505323ac'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def nlist(xs): return '['+', '.join(map(str,xs))+']'
def word(f): return '⟨'+nlist(f[0])+', '+('none' if f[1] is None else 'some '+str(2*f[1]))+'⟩'
def main():
    if sha(DATA)!=EXPECTED: raise ValueError('Checkpoint input changed')
    rows=json.loads(DATA.read_text())['rows']
    if [r['time'] for r in rows]!=[105,155,205,255,305,355,405,455,505,555,602]:
        raise ValueError('Checkpoint times changed')
    for r in rows:
        for field,pin in [('source','source_sha256'),('compiled_olean','compiled_olean_sha256'),('receipt','receipt_sha256')]:
            if sha(ROOT/r[field])!=r[pin]: raise ValueError('Existing proof pin changed: '+str(r['time'])+' '+field)
        if not json.loads((ROOT/r['receipt']).read_text())['passed']:
            raise ValueError('Existing numeric checkpoint not verified')
        ds=list(map(int,r['integer'][::-1]))
        f=[[ds[i]+ds[-1-i] for i in range(len(ds)//2)],None if len(ds)%2==0 else ds[len(ds)//2]]
        if f!=r['fold']: raise ValueError('Saved finite digit projection mismatch')
    modules=[]
    for name,rs in [('EarlyCheckpoints',rows[:4]),('MiddleCheckpoints',rows[4:8]),('LateCheckpoints',rows[8:])]:
        imports=['P196.FoldedDFAMonitor.ActualPositiveSamples.Soundness',rs[-1]['module']]
        parts=['\n'.join('import '+m for m in imports),'',
          '/-! Full folded-word acceptance at saved, already proved numerical checkpoints.\nOnly literal digits, their canonical value, and their fold are checked here.\nNo decimal trajectory is repeated; original Closed and actual seed acceptance are retained. -/',
          'namespace Agent104.DFASafety.ActualPositiveSamples',
          'open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate',
          'set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000','']
        endpoints=[]
        for r in rs:
            t=r['time'];ds=list(map(int,r['integer'][::-1]));nv=r['integer'];w=word(r['fold'])
            numeric=('Orbit196N228Separation.' if t==105 else 'Orbit196N228Separation.Orbit602Checkpoints.')+r['theorem']
            parts += [f'def digits{t} : List Nat := '+nlist(ds),'',f'def word{t} : Word := '+w,'',
              f'theorem digits{t}_canonical : Agent101.canonicalDigits digits{t} := by',
              '  unfold Agent101.canonicalDigits Agent101.digitsBounded','  decide +kernel','',
              f'theorem digits{t}_value : Agent101.natValue digits{t} = {nv} := by','  decide +kernel','',
              f'theorem digits{t}_fold : literalWord digits{t} = word{t} := by','  decide +kernel','',
              f'theorem word{t}_accepted {{N : Nat}} (M : DFA N) (hc : Closed M)',
              '    (hseed : M.accepts ⟨[7], some 18⟩) :',f'    M.accepts word{t} := by',
              f'  rw [← digits{t}_fold]',
              f'  exact accepted_literal_digits M hc hseed {t} digits{t}',
              f'    digits{t}_canonical ({numeric}.trans digits{t}_value.symm)','']
            endpoints.extend(f'digits{t}_{suffix}' for suffix in ['canonical','value','fold'])
            endpoints.append(f'word{t}_accepted')
        parts += ['#print axioms '+e for e in endpoints]+['end Agent104.DFASafety.ActualPositiveSamples','']
        target=OUT/(name+'.lean')
        if target.exists(): raise FileExistsError(target)
        target.write_text('\n'.join(parts))
        modules.append({'module':'P196.FoldedDFAMonitor.ActualPositiveSamples.'+name,'path':str(target.relative_to(ROOT)),'sha256':sha(target),'imports':imports,'endpoints':['Agent104.DFASafety.ActualPositiveSamples.'+e for e in endpoints]})
    parts=['import P196.FoldedDFAMonitor.ActualPositiveSamples.EarlyCheckpoints',
           'import P196.FoldedDFAMonitor.ActualPositiveSamples.MiddleCheckpoints',
           'import P196.FoldedDFAMonitor.ActualPositiveSamples.LateCheckpoints',
           'import P196.FoldedDFAMonitor.ActualPositiveSamples.ShortExtension19','',
           '/-! Exact acceptance provenance for the saved 22-positive dataset and its 31-positive extension.\nThe only hypotheses are original folded closure and acceptance of the actual 196 seed. -/',
           'namespace Agent104.DFASafety.ActualPositiveSamples',
           'open Agent107.FoldedTransducer Agent107.FoldedDFA',
           'open FinitePrefixCertificate TwentyStateLowerBound',
           'set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000','',
           'def checkpointWords : List Word :=',
           '  ['+', '.join('word'+str(r['time']) for r in rows)+']','',
           'theorem checkpointWords_accepted {N : Nat} (M : DFA N) (hc : Closed M)',
           '    (hseed : M.accepts ⟨[7], some 18⟩) :',
           '    ∀ w ∈ checkpointWords, M.accepts w := by',
           '  intro w hw',
           '  simp only [checkpointWords, List.mem_cons, List.mem_singleton] at hw',
           '  rcases hw with '+' | '.join(['rfl']*len(rows))]
    for r in rows: parts += ['  · exact word'+str(r['time'])+'_accepted M hc hseed']
    parts += ['',
       'def saved22Words : List Word := positiveWords certificate ++ checkpointWords','',
       'theorem saved22Words_accepted {N : Nat} (M : DFA N) (hc : Closed M)',
       '    (hseed : M.accepts ⟨[7], some 18⟩) :',
       '    ∀ w ∈ saved22Words, M.accepts w := by',
       '  intro w hw',
       '  rcases List.mem_append.mp hw with h | h',
       '  · exact checked_positive_words certificate certificate_checked M hc hseed w h',
       '  · exact checkpointWords_accepted M hc hseed w h','',
       'def saved31Words : List Word := saved22Words ++ ShortExtension19.newWords','',
       'theorem saved31Words_accepted {N : Nat} (M : DFA N) (hc : Closed M)',
       '    (hseed : M.accepts ⟨[7], some 18⟩) :',
       '    ∀ w ∈ saved31Words, M.accepts w := by',
       '  intro w hw',
       '  rcases List.mem_append.mp hw with h | h',
       '  · exact saved22Words_accepted M hc hseed w h',
       '  · exact ShortExtension19.new_words_accepted M hc hseed w h','',
       '#print axioms checkpointWords_accepted','#print axioms saved22Words_accepted','#print axioms saved31Words_accepted',
       'end Agent104.DFASafety.ActualPositiveSamples','']
    target=OUT/'Collection.lean'
    if target.exists(): raise FileExistsError(target)
    target.write_text('\n'.join(parts))
    modules.append({'module':'P196.FoldedDFAMonitor.ActualPositiveSamples.Collection','path':str(target.relative_to(ROOT)),'sha256':sha(target),'endpoints':['Agent104.DFASafety.ActualPositiveSamples.'+x for x in ['checkpointWords_accepted','saved22Words_accepted','saved31Words_accepted']]})
    manifest={'schema':'p196-positive-checkpoint-proof-generation-v1','input_path':str(DATA.relative_to(ROOT)),'input_sha256':EXPECTED,'generator_sha256':sha(Path(__file__)),'modules':modules,'numeric_trajectory_recomputed':False,'status':'UNCOMPILED_SOURCE_GENERATED','scope':'Exact saved numerical checkpoint proofs reused; only finite canonical digit/value/fold and original-Closed acceptance bridge are new.'}
    target=ROOT/'defect_research/short_positive_extension19/checkpoint_sources_manifest.json'
    target.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'modules':[(x['module'],x['sha256']) for x in modules],'endpoints':sum(len(x['endpoints']) for x in modules)},indent=2))
if __name__=='__main__': main()
