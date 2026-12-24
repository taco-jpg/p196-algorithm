"""Kernel certificate preparation over immutable saved818 families; no new search."""
from pathlib import Path
import hashlib,json,sys
ROOT=Path('/workspace/scratch/d64b00a14a2d')
HERE=Path(__file__).resolve().parent
OUT=HERE/'P196/N228RootPrefix818'
SAVED=ROOT/'prefix_cycle/three_cells/opening_pair_images.json'
TABLE=ROOT/'closure_audit/canonical/P196/N76WidthFourExclusion/WidthFourFrames.lean'
OLD_TABLE=Path('/workspace/scratch/3bf3583add39/p196_work/P196/N76WidthFourExclusion/WidthFourFrames.lean')
UTIL=Path('/workspace/scratch/3bf3583add39/p196_alternate_entry/prefix_table.py')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(SAVED)=='b922f14304baa2936f1336ff77d6d1bc05de0e2ab4a2fc68c062763b952bd090'
assert sha(UTIL)=='2032b15775cd7fcfb8f449168d17fa6407ff348967358a21c2be6da0225a91b5'
sys.path.insert(0,str(UTIL.parent))
from prefix_table import load_frames,prefix_step
frames=load_frames(TABLE)
assert frames==load_frames(OLD_TABLE)
record=next(x for x in json.loads(SAVED.read_text())['records'] if x['pair']==[8,18])
assert record['first_empty_after_edges']==23
families={r['phase']:[tuple(p) for p in r['prefixes']] for r in record['layers']}
assert set(families)==set(range(24)) and families[23]==[]
original_counts=[len(families[t]) for t in range(24)]
families[22]=list(dict.fromkeys(p[:2] for p in families[22]))
assert families[0]==[(8,18,a) for a in range(19)]
assert not OUT.exists(),'Use a separate repair directory for any later changes.'
OUT.mkdir(parents=True)
ns='N228RootPrefix818'
header='''namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

'''
natlist=lambda rows:json.dumps(rows,separators=(',',':'))
pairlist=lambda rows:'['+','.join('('+str(a)+','+str(b)+')' for a,b in rows)+']'
data='import P196.N228IndexedPrefixCertificate.Basic\nimport P196.N228RootPrefix1817.Refresh\nimport P196.N76LiteralBridge.Adapter\n\n'+header
for t in range(24):
    data+=f'def prefixes{t} : List (List Nat) := {natlist(families[t])}\n\n'
data+='theorem initial_mem : ∀ a : Fin 19, [8,18,a.val] ∈ prefixes0 := by\n  decide +kernel\n\n#print axioms initial_mem\nend '+ns+'\n'
(OUT/'Data.lean').write_text(data)
records=[]
for t in range(23):
    moving=t in (7,15)
    assert len(frames[t]['targetLeft'])==(1 if t in (7,15,22) else 0)
    target=families[t+1]
    blocks=[]
    if moving:
        for j,p in enumerate(families[t]):
            blocks.append({'j':j,'base':[p],'rows':[p+(a,) for a in range(19)]})
    else:
        for off in range(0,len(families[t]),32):
            blocks.append({'j':len(blocks),'rows':families[t][off:off+32]})
    total_enabled=0
    for block in blocks:
        indices=[]
        for p in block['rows']:
            ix=[]
            for b in (0,1):
                q=prefix_step(p,frames[t],b)
                if q is None:
                    ix.append(0)
                    continue
                total_enabled+=1
                candidates=[i for i,z in enumerate(target) if len(z)<=len(q) and q[:len(z)]==z]
                assert candidates,(t,p,b,q)
                ix.append(candidates[0])
            indices.append(ix)
        block['indices']=indices
    groups=[];pending=[];count=0
    for block in blocks:
        n=len(block['rows'])
        if pending and count+n>128:
            groups.append(pending);pending=[];count=0
        pending.append(block);count+=n
    if pending:groups.append(pending)
    part_names=[]
    for gi,group in enumerate(groups):
        part=f'Phase{t:02d}Part{gi:02d}';part_names.append(part)
        s='import P196.N228RootPrefix818.Data\n\n'+header
        for block in group:
            j=block['j'];sn=f'source{t}_{j}';ix=f'indices{t}_{j}';ck=f'checked{t}_{j}'
            rhs='N228RootPrefix1817.extendOne '+natlist(block['base']) if moving else natlist(block['rows'])
            s+=f'def {sn} : List (List Nat) := {rhs}\n\n'
            s+=f'def {ix} : List (Nat × Nat) := {pairlist(block["indices"])}\n\n'
            s+=f'theorem {ck} : stepCheck (tableFrame {t}) {sn} prefixes{t+1} = true :=\n'
            s+=f'  N228IndexedPrefixCertificate.sound (tableFrame {t}) prefixes{t+1}\n    {sn} {ix} (by decide +kernel)\n\n'
            s+=f'#print axioms {ck}\n\n'
        s+='end '+ns+'\n'
        (OUT/(part+'.lean')).write_text(s)
    s=''.join(f'import P196.N228RootPrefix818.{part}\n' for part in part_names)+'\n'+header
    checked=f'N228RootPrefix1817.extendOne prefixes{t}' if moving else f'prefixes{t}'
    names=[f'source{t}_{b["j"]}' for b in blocks]
    s+=f'theorem check{t} : stepCheck (tableFrame {t}) ({checked}) prefixes{t+1} = true := by\n'
    s+=f'  have hs : ({checked}) = '+' ++ '.join(names)+' := by rfl\n  rw [hs]\n'
    proofs=[f'checked{t}_{b["j"]}' for b in blocks]
    if len(proofs)==1:
        s+=f'  exact {proofs[0]}\n\n'
    else:
        proof='('+proofs[0]+')'
        for name in proofs[1:]:proof='(And.intro '+proof+' '+name+')'
        s+='  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using\n    '+proof+'\n\n'
    s+=f'theorem step{t} (Q Z : List Nat) (hE : Accept (tableFrame {t}) Q Z)\n'
    s+=f'    (hp : HasPrefix prefixes{t} Q)'
    if moving:s+=' (hw : 4≤Q.length)'
    s+=f' : HasPrefix prefixes{t+1} Z :=\n'
    s+=f'  transfer (tableFrame {t}) ({checked}) prefixes{t+1} Q Z (by decide)\n'
    s+=f'    (by decide) (by decide) check{t} '
    if moving:
        s+=f'(N228RootPrefix1817.refresh prefixes{t} Q 4 hp (by decide) hw hE.1) hE\n\n'
    else:s+='hp hE\n\n'
    s+=f'#print axioms step{t}\nend '+ns+'\n'
    (OUT/f'Phase{t:02d}.lean').write_text(s)
    records.append({'phase':t,'source_family_rows':len(families[t]),'target_family_rows':len(target),
        'refreshed_from_same_actual_word':moving,'effective_source_rows':sum(len(x['rows']) for x in blocks),
        'certificate_blocks':len(blocks),'leaf_modules':len(groups),
        'max_leaf_effective_rows':max(sum(len(x['rows']) for x in g) for g in groups),
        'enabled_cases':total_enabled,'parts':part_names})

s=''.join(f'import P196.N228RootPrefix818.Phase{t:02d}\n' for t in range(23))
s+='import P196.N76LiteralBridge.PeriodicAdapter\n\n'+header
s+='''theorem no_literal_twenty_three (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[8,18]++T) (hwidth : 4≤(Q 0).length)
    (hE : ∀ t, t<23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix prefixes0 (Q 0) := by
    cases T with
    | nil => simp [hroot] at hwidth
    | cons a T =>
      have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      exact ⟨[8,18,a],initial_mem ⟨a,by omega⟩,T,by simpa using hroot⟩
'''
for t in range(15):
    s+=f'  have len{t+1} := accepted_length (tableFrame {t}) (Q {t}) (Q {t+1}) (by decide) (hE {t} (by decide))\n'
s+='  have hw7 : 4≤(Q 7).length := by omega\n  have hw15 : 4≤(Q 15).length := by omega\n'
for t in range(23):
    s+=f'  have h{t+1} := step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}'
    if t in (7,15):s+=f' hw{t}'
    s+='\n'
s+='''  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- Width is required only at this explicit intermediate interface. -/
theorem first228_no_prefix818_width_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hw : 4≤(Q (76*k.val)).length) : Q (76*k.val)≠[8,18]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_twenty_three (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
    (by simpa only [Nat.add_zero] using hw)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_twenty_three
#print axioms first228_no_prefix818_width_four
end N228RootPrefix818
'''
(OUT/'Exclusion.lean').write_text(s)
manifest={'status':'PREPARED_FROM_SAVED_FAMILIES_NOT_COMPILED','owner':'dedup_and_closure',
    'saved_path':str(SAVED),'saved_sha256':sha(SAVED),
    'saved_transition_cursor_sha256':json.loads(SAVED.read_text())['transition_cursor_sha256'],
    'table_source':str(TABLE),'table_source_sha256':sha(TABLE),
    'table_frames_equal_original_saved_input':True,
    'old_counts':original_counts,'selected_counts':[len(families[t]) for t in range(24)],
    'only_projection':'Saved phase22 rows projected to first two coefficients; no new reachable states',
    'actual_refresh_phases':[7,15],
    'late_projection_attempt':'Two-cell projection after15 fails exact checks17 and21; the selected proof retains those three-cell correlations.',
    'source_records':records,
    'source_modules':{str(p.relative_to(HERE)):{'sha256':sha(p),'bytes':p.stat().st_size} for p in sorted(OUT.glob('*.lean'))},
    'maximum_leaf_effective_source_rows':max(r['max_leaf_effective_rows'] for r in records),
    'same_word_and_actual_suffix_carries':True,
    'new_original_queries':0,'new_reachable_family_generation':False,'Lean_launches':0,
    'all_width_completion':'A separate actual incoming-edge MinimumWidth module is prepared next.'}
(HERE/'prepared_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':manifest['status'],'source_modules':len(manifest['source_modules']),
    'certificate_blocks':sum(x['certificate_blocks'] for x in records),
    'effective_source_rows':sum(x['effective_source_rows'] for x in records),
    'max_leaf_rows':manifest['maximum_leaf_effective_source_rows'],
    'manifest_sha256':sha(HERE/'prepared_manifest.json')}))
