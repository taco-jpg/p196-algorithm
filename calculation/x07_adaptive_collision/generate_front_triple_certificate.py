"""Generate ordinary-kernel certificates from the exact (3,7) candidate.

Packed integers are data, never axioms. Six independent bounded modules
check every finite transition; the public theorem composes their actual
proofs. The named cycle provides the separate matching lower bound.
"""
from pathlib import Path
import hashlib, json, struct

ROOT=Path(__file__).resolve().parent
LEAN=ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
OUT=LEAN/'P196/X07AdaptiveZeros'
dic=json.loads((ROOT/'front_three_exact_potential_dictionary.json').read_text())

def pack(xs,base): return sum(x*base**i for i,x in enumerate(xs))

def binary_fun(name,values):
    lines=[f'private def {name} (i : Nat) : Nat :=']
    def go(lo,hi,depth):
        pad='  '*depth
        if hi-lo==1:lines.append(pad+str(values[lo]));return
        mid=(lo+hi)//2
        lines.append(pad+f'if i < {mid} then')
        go(lo,mid,depth+1)
        lines.append(pad+'else')
        go(mid,hi,depth+1)
    go(0,len(values),1)
    return lines


def main():
    rows=dic['rows'];mats=dic['matrices'];slices=dic['slices'];outer=dic['outer_ids']
    rc=[pack(row,7) for row in rows]
    mc=[pack(row,512) for row in mats]
    sc=[pack(row,256) for row in slices]
    oc=pack(outer,16)
    decoded=[]
    for a in range(1,19):
      for p in range(19):
       for f in range(19):
        for t in range(19):
         si=(oc//16**(a-1))%16
         mi=(sc[si]//256**p)%256
         ri=(mc[mi]//512**f)%512
         h=2*((rc[ri]//7**t)%7)
         assert h==2*rows[mats[slices[outer[a-1]][p]][f]][t]
         decoded.append(h)
    raw=struct.pack('<'+'Q'*len(decoded),*decoded)
    assert hashlib.sha256(raw).hexdigest()=='bf7f45efc5d23736b57270d9f28b130b50eb01bcecc054a7e099615d81c8dc60'
    lines=[
      'import P196.X07AdaptiveZeros.FrontTripleModel',
      'import P196.X07AdaptiveZeros.FrontPairJoint','',
      '/-! Exact finite-potential data. Every use of this candidate as a',
      'budget is justified by the separate ordinary-kernel certificates.',
      'Rows encode H/2 in base7; indexes use bases16,256,512. -/',
      'namespace X07AdaptiveZeros','',
      f'private def tripleOuterCode : Nat := {oc}','']
    lines+=binary_fun('tripleSliceCode',sc)+['']
    lines+=binary_fun('tripleMatrixCode',mc)+['']
    lines+=binary_fun('tripleRowCode',rc)+['',
      'def frontTripleWidthPotential (a p f t : Nat) : Nat :=',
      '  let si := (tripleOuterCode / 16^(a-1)) % 16',
      '  let mi := (tripleSliceCode si / 256^p) % 256',
      '  let ri := (tripleMatrixCode mi / 512^f) % 512',
      '  2*((tripleRowCode ri / 7^t) % 7)','',
      'def FrontTripleBudgetAt (a : Nat) : Prop :=',
      '  ∀ p ∈ List.range 19, ∀ f ∈ List.range 19, ∀ t ∈ List.range 19,',
      '    ∀ d ∈ [0,1], ∀ u ∈ [0,1],',
      '      let g := frontPairOuterCarry a d',
      '      let v := frontTripleStep g p f t u',
      '      3*frontPairErosion g p f ((t+u)/10)+',
      '          frontTripleWidthPotential (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤',
      '        frontTripleWidthPotential a p f t+7*g','',
      'theorem front_triple_width_potential_bounded (a p f t : Nat) :',
      '    frontTripleWidthPotential a p f t≤12 := by',
      '  unfold frontTripleWidthPotential',
      '  dsimp only',
      '  omega','',
      'theorem front_triple_width_initial_values :',
      '    frontTripleWidthPotential 8 3 8 11=0 ∧',
      '      frontTripleWidthPotential 8 5 13 13=0 := by decide','',
      '#print axioms front_triple_width_potential_bounded',
      '#print axioms front_triple_width_initial_values',
      'end X07AdaptiveZeros','']
    files={OUT/'FrontTriplePotentialData.lean':'\n'.join(lines),
           OUT/'FrontTripleChecks.lean':(OUT/'FrontTripleChecks.lean').read_text()}
    for chunk in range(6):
      ls=['import P196.X07AdaptiveZeros.FrontTripleChecks','',
          '/-! Complete slice assembled from small ordinary-kernel Boolean rows. -/',
          'namespace X07AdaptiveZeros','set_option Elab.async false','set_option maxRecDepth 100000',
          'set_option maxHeartbeats 20000000','']
      for a in range(3*chunk+1,3*chunk+4):
        for p in range(19):
          ls += [f'private theorem checked_row_{a}_{p} : frontTripleCheckRow {a} {p}=true := by',
                 '  decide +kernel','']
        ls += [f'theorem front_triple_budget_at_{a} : FrontTripleBudgetAt {a} := by',
               '  unfold FrontTripleBudgetAt','  intro p hp',
               f'  have h : frontTripleCheckRow {a} p=true := by',
               '    simp only [List.range_succ,List.range_zero,List.mem_append,',
               '      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hp',
               '    rcases hp with '+' | '.join(['rfl']*19)]
        ls += [f'    · exact checked_row_{a}_{p}' for p in range(19)]
        ls += [f'  exact front_triple_check_row_sound {a} p h',
               f'#print axioms front_triple_budget_at_{a}','']
      ls+=['end X07AdaptiveZeros','']
      files[OUT/'FrontTripleCertificate'/f'Chunk{chunk}.lean']='\n'.join(ls)
    ls=[f'import P196.X07AdaptiveZeros.FrontTripleCertificate.Chunk{i}' for i in range(6)]
    ls+=['','/-! Complete exact natural-valued (3,7) frontier potential.',
         'The 493848 finite edge inequalities are kernel-reduced by six',
         'bounded proof modules. No optimizer output is trusted as a proof. -/',
         'namespace X07AdaptiveZeros','',
         'private theorem front_triple_budget_finite :',
         '    ∀ a ∈ List.range 19, 0<a → FrontTripleBudgetAt a := by',
         '  intro a ha hpos',
         '  simp only [List.range_succ,List.range_zero,List.mem_append,',
         '    List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at ha',
         '  rcases ha with '+' | '.join(['rfl']*19),'  · omega']
    ls += [f'  · exact front_triple_budget_at_{a}' for a in range(1,19)]
    ls += ['',
      'theorem front_triple_width_potential_step (a p f t d u : Nat)',
      '    (ha : 0<a) (ha18 : a≤18) (hp : p≤18) (hf : f≤18) (ht : t≤18)',
      '    (hd : d≤1) (hu : u≤1) :',
      '    let g := frontPairOuterCarry a d',
      '    let v := frontTripleStep g p f t u',
      '    3*frontPairErosion g p f ((t+u)/10)+',
      '        frontTripleWidthPotential (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤',
      '      frontTripleWidthPotential a p f t+7*g := by',
      '  exact front_triple_budget_finite a (by simp; omega) ha',
      '    p (by simp; omega) f (by simp; omega) t (by simp; omega)',
      '    d (by simp; omega) u (by simp; omega)','',
      'theorem front_triple_width_consuming_potential (a p f t u : Nat)',
      '    (ha : 0<a) (ha9 : a≤9) (hp : p≤18) (hf : f≤18) (ht : t≤18)',
      '    (hu : u≤1) (hc : (p+(f+(t+u)/10)/10)/10=1) :',
      '    6≤frontTripleWidthPotential a p f t := by',
      '  have hh := front_triple_width_potential_step a p f t 0 u',
      '    ha (by omega) hp hf ht (by decide) hu',
      '  have hg : frontPairOuterCarry a 0=0 := by',
      '    unfold frontPairOuterCarry',
      '    omega',
      '  dsimp only at hh',
      '  rw [hg] at hh',
      '  simp only [frontPairErosion,hc,Nat.sub_zero,Nat.mul_zero,Nat.zero_add,',
      '    Nat.mul_one,Nat.add_zero,Nat.reduceMul] at hh',
      '  omega','',
      '#print axioms front_triple_width_potential_step',
      '#print axioms front_triple_width_consuming_potential',
      'end X07AdaptiveZeros','']
    files[OUT/'FrontTriplePotential.lean']='\n'.join(ls)
    # Exact matching cycle, independently checked before source generation.
    cyc=json.loads((ROOT/'front_three_exact_potential_tight.json').read_text())['cycle']
    assert len(cyc)==22 and sum(e['growth'] for e in cyc)==6 and sum(e['erosion'] for e in cyc)==14
    def tup(x):return '('+','.join(map(str,x))+')'
    states='['+','.join(tup(e['source']) for e in cyc)+']'
    controls='['+','.join(tup((e['outer_input'],e['deep_input'])) for e in cyc)+']'
    er='['+','.join(str(e['erosion']) for e in cyc)+']'
    gr='['+','.join(str(e['growth']) for e in cyc)+']'
    ls=['import P196.X07AdaptiveZeros.FrontTripleModel',
        'import P196.X07AdaptiveZeros.FrontPairJoint','',
        '/-! Matching exact cycle for the three-cell finite relaxation.',
        'The 22 edges have erosion14 and growth6. No ordinary realization',
        'or initial reachability is asserted by this finite certificate. -/',
        'namespace X07AdaptiveZeros.FrontTripleOptimal','',
        f'def states : List (Nat×Nat×Nat×Nat) := {states}',
        f'def controls : List (Nat×Nat) := {controls}',
        f'def erosions : List Nat := {er}',f'def growths : List Nat := {gr}',
        'def stateAt (i : Nat) := states.getD (i%22) (1,0,0,0)',
        'def controlAt (i : Nat) := controls.getD (i%22) (0,0)',
        'def erosionAt (i : Nat) := erosions.getD (i%22) 0',
        'def growthAt (i : Nat) := growths.getD (i%22) 0','',
        'theorem critical_triple_domains : ∀ i : Fin 22,',
        '    let s := stateAt i.val', '    let u := controlAt i.val',
        '    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2.1≤18 ∧ s.2.2.2≤18 ∧',
        '      u.1≤1 ∧ u.2≤1 := by decide','',
        'theorem critical_triple_edges : ∀ i : Fin 22,',
        '    let s := stateAt i.val', '    let u := controlAt i.val',
        '    let t := stateAt (i.val+1)',
        '    let g := frontPairOuterCarry s.1 u.1',
        '    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧',
        '      frontTripleStep g s.2.1 s.2.2.1 s.2.2.2 u.2=',
        '        (t.2.1,t.2.2.1,t.2.2.2) ∧',
        '      frontPairErosion g s.2.1 s.2.2.1 ((s.2.2.2+u.2)/10)=erosionAt i.val := by decide','',
        'theorem critical_triple_totals :',
        '    states.length=22 ∧ controls.length=22 ∧ erosions.sum=14 ∧ growths.sum=6 := by decide','',
        'theorem triple_potential_rate_lower_bound (weight allowance : Int)',
        '    (H : Nat→Nat→Nat→Nat→Int)',
        '    (hb : ∀ a p f t d u : Nat, 0<a → a≤18 → p≤18 → f≤18 → t≤18 → d≤1 → u≤1 →',
        '      let g := frontPairOuterCarry a d',
        '      let v := frontTripleStep g p f t u',
        '      weight*(frontPairErosion g p f ((t+u)/10) : Int)+',
        '        H (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤H a p f t+allowance*(g : Int)) :',
        '    7*weight≤3*allowance := by']
    for i,e in enumerate(cyc):
      args=list(e['source'])+[e['outer_input'],e['deep_input']]
      ls.append(f'  have h{i} := hb '+ ' '.join(map(str,args))+' '+' '.join(['(by decide)']*7))
      old=' '.join(map(str,e['source']));new=' '.join(map(str,e['target']))
      ls.append(f"  change weight*{e['erosion']}+H {new}≤H {old}+allowance*{e['growth']} at h{i}")
    ls+=['  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at '+' '.join(f'h{i}' for i in range(22)),
         '  omega','',
         '#print axioms critical_triple_domains','#print axioms critical_triple_edges',
         '#print axioms critical_triple_totals','#print axioms triple_potential_rate_lower_bound',
         'end X07AdaptiveZeros.FrontTripleOptimal','']
    files[OUT/'FrontTripleOptimal.lean']='\n'.join(ls)
    manifest={'status':'GENERATED_SOURCE_PENDING_COMPILATION_AND_REPLAY',
      'table_sha256':hashlib.sha256(raw).hexdigest(),
      'dictionary_sha256':hashlib.sha256((ROOT/'front_three_exact_potential_dictionary.json').read_bytes()).hexdigest(),
      'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      'modules':{}}
    for path,text in files.items():
      path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
      module='.'.join(path.relative_to(LEAN).with_suffix('').parts)
      endpoints=[]
      for line in text.splitlines():
        if line.startswith('#print axioms '):
          name=line.removeprefix('#print axioms ')
          ns='X07AdaptiveZeros.FrontTripleOptimal.' if path.stem=='FrontTripleOptimal' else 'X07AdaptiveZeros.'
          endpoints.append(ns+name)
      manifest['modules'][module]={'path':str(path),'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size,'endpoints':endpoints}
    (ROOT/'front_triple_certificate_registration.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'files':len(files),'bytes':sum(x['bytes'] for x in manifest['modules'].values()),'endpoints':sum(len(x['endpoints']) for x in manifest['modules'].values()),'table_sha256':manifest['table_sha256']}))

if __name__=='__main__':main()
