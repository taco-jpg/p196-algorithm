"""Emit bounded ordinary-kernel checks of retained rank data; no graph search."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
LEAN=ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
OUT=LEAN/'P196/X07AdaptiveZeros/CoupledRankCertificate'
LOCAL_CHUNK=48
SIMP=['    simp only [List.range_succ,List.range_zero,List.mem_append,',
      '      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi']
def header():
    return ['import P196.X07AdaptiveZeros.CoupledRankChecks',
      'import P196.Agent104P620Witness.PrefixCertificate','',
      '/-! Complete bounded checks reduced by the ordinary kernel. -/',
      'namespace X07AdaptiveZeros.CoupledRank','set_option Elab.async false',
      'set_option maxRecDepth 100000','set_option maxHeartbeats 20000000','']
def cases(n):
    return SIMP+['    rcases hi with '+' | '.join(['rfl']*n)]
def main():
    OUT.mkdir(parents=True,exist_ok=True)
    sources={}
    for a in range(1,19):
        ls=header()
        for p in range(19):
            ls += [f'private theorem base_row_{a}_{p} : baseLineCheck {a} {p}=true := by',
                   '  decide +kernel','']
        name=f'base_slice_{a}'
        ls += [f'theorem {name} (p f t : Nat) (hp : p≤18) (hf : f≤18) (ht : t≤18) :',
               f'    BaseAt {a} p f t := by',
               f'  have h : baseLineCheck {a} p=true := by',
               '    have hi : p∈List.range 19 := List.mem_range.mpr (by omega)']
        ls += cases(19)
        ls += [f'    · exact base_row_{a}_{p}' for p in range(19)]
        ls += [f'  exact base_line_sound {a} p h f t (by omega) (by omega)',
               '',f'#print axioms {name}','end X07AdaptiveZeros.CoupledRank','']
        sources[OUT/f'Base{a}.lean']='\n'.join(ls)
    blocks=[]
    for start in range(0,1761,LOCAL_CHUNK):
        stop=min(start+LOCAL_CHUNK,1761)
        chunk=len(blocks);blocks.append((chunk,start,stop))
        ls=header()
        for i in range(start,stop):
            ls += [f'private theorem local_row_{i} : localLineCheck {i}=true := by',
                   '  decide +kernel','']
        name=f'local_slice_{chunk}'
        ls += [f'theorem {name} : ∀ i : Nat, {start}≤i → i<{stop} →',
               '    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by',
               f'  have hh : ∀ j∈List.range {stop-start}, localLineCheck ({start}+j)=true := by',
               '    intro j hi']
        ls += cases(stop-start)
        ls += [f'    · exact local_row_{i}' for i in range(start,stop)]
        ls += ['  intro i hlo hhi',
               '  refine SevenColumn.Certificate.checked_range',
               '    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)',
               f'    {start} {stop-start} ?_ i hlo hhi',
               '  intro k b v hb hv',
               f'  exact local_line_sound ({start}+k.val)',
               '    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)',
               '',f'#print axioms {name}','end X07AdaptiveZeros.CoupledRank','']
        sources[OUT/f'Local{chunk}.lean']='\n'.join(ls)
    ls=[f'import P196.X07AdaptiveZeros.CoupledRankCertificate.Base{a}' for a in range(1,19)]
    ls += [f'import P196.X07AdaptiveZeros.CoupledRankCertificate.Local{i}' for i,_,_ in blocks]
    ls += ['import P196.X07AdaptiveZeros.CoupledRankSoundness','',
           '/-! Pending complete finite proof assembly; no computational oracle. -/',
           'namespace X07AdaptiveZeros.CoupledRank','',
           'theorem base_checks : BaseChecks := by',
           '  intro a p f t ha ha18 hp hf ht',
           '  have hi : a∈List.range 19 := List.mem_range.mpr (by omega)']
    ls += [x[2:] for x in SIMP]
    ls += ['  rcases hi with '+' | '.join(['rfl']*19),'  · omega']
    ls += [f'  · exact base_slice_{a} p f t hp hf ht' for a in range(1,19)]
    prop='(fun i => ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v)'
    def combine(items,depth=0):
        if len(items)==1:return f'local_slice_{items[0][0]}'
        m=len(items)//2;left,right=items[:m],items[m:]
        return (f'(SevenColumn.Certificate.join_ranges {prop} '
                f'{items[0][1]} {right[0][1]} {items[-1][2]}\n'
                +'  '*(depth+3)+combine(left,depth+1)+'\n'
                +'  '*(depth+3)+combine(right,depth+1)+')')
    ls += ['', 'theorem local_checks : LocalChecks := by',
           '  intro i b v hi hb hv',f'  have h := {combine(blocks)}',
           '  exact h i (Nat.zero_le i) hi b v hb hv','',
           '#print axioms base_checks','#print axioms local_checks',
           'end X07AdaptiveZeros.CoupledRank','']
    sources[OUT.parent/'CoupledRankCertificate.lean']='\n'.join(ls)
    reg={'status':'SOURCE_GENERATED_PENDING_COMPILE_FRESH_REPLAY_AND_AUDIT',
         'base_states':123462,'base_edges':493848,
         'local_states':635721,'local_edges':2542884,
         'local_chunk_size':LOCAL_CHUNK,'modules':{}}
    for path,text in sources.items():
        path.write_text(text)
        module='.'.join(path.relative_to(LEAN).with_suffix('').parts)
        endpoints=['X07AdaptiveZeros.CoupledRank.'+x.removeprefix('#print axioms ')
                   for x in text.splitlines() if x.startswith('#print axioms ')]
        reg['modules'][module]={'path':str(path),'bytes':path.stat().st_size,
              'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'endpoints':endpoints}
    reg['generator_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/'coupled_rank_checks_registration.json').write_text(json.dumps(reg,indent=2)+'\n')
    print(json.dumps({'files':len(sources),
          'endpoints':sum(len(x['endpoints']) for x in reg['modules'].values()),
          'bytes':sum(x['bytes'] for x in reg['modules'].values())}))
if __name__=='__main__':main()

