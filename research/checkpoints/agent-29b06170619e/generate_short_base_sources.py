"""Freeze the existing graph-retained short-cap bases as exact Lean data.

This reads the completed graphs; it never regenerates graph edges or
asserts that domain membership has already been proved in Lean.
"""
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parent
DATA=ROOT.parent/'periodic_bulk'
OUT=ROOT/'lean/P196/N228SpatialEightB/ShortBases'
OUT.mkdir(parents=True,exist_ok=True)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def digits19(code,k):
    original=code
    word=[]
    for _ in range(k):
        word.append(code%19)
        code//=19
    assert code==0,(original,k)
    word.reverse()
    assert sum(x*19**(k-i-1) for i,x in enumerate(word))==original
    return word

records=[]
conversion_checks=[]
lines=['import P196.N228SpatialEightB.BaseData','',
       '/-! Literal root-prefix domains from the frozen computational graphs.',
       'Domain necessity is a separate theorem; no graph fact is assumed here. -/',
       'namespace N228SpatialEightB.ShortBases','',
       'set_option Elab.async false','']
for cut in range(4):
    for k in range(3,7):
        p=DATA/f'spatial8_head_c{cut}'/f'prefix{k}.json'
        obj=json.loads(p.read_text())
        assert obj['arc']['domains']==obj['exact']['domains']
        ids=obj['arc']['domains'][0]
        assert len(ids)==len(set(ids))
        words=[digits19(n,k) for n in ids]
        conversion_checks.extend({'code':n,'depth':k,'word':w} for n,w in zip(ids,words))
        name=f'cut{cut}Depth{k}'
        lines.append(f'-- Source graph SHA256 {digest(p)}')
        lines.append(f'def {name} : List (List Nat) := [')
        lines.extend('  ['+','.join(map(str,w))+']'+(',' if i+1<len(words) else '')
                     for i,w in enumerate(words))
        lines.extend([']',''])
        records.append({'cut':cut,'depth':k,'width':k+1,'source':str(p),
                        'source_sha256':digest(p),'domain_size':len(ids),
                        'root_words':len(ids)*19,'definition':name})
        del obj
lines.extend(['end N228SpatialEightB.ShortBases',''])
(OUT/'Data.lean').write_text('\n'.join(lines))
for cut in range(4):
    lines=['import P196.N228SpatialEightB.ShortBases.Data','',
           '/-! Finite complete-acceptance base checks. Prefix-domain necessity',
           'must be supplied by the independent physical graph certificate. -/',
           'namespace N228SpatialEightB.ShortBases',
           'set_option Elab.async false','set_option maxRecDepth 100000',
           'set_option maxHeartbeats 16000000','']
    for k in range(3,7):
        name=f'cut{cut}_width{k+1}_check'
        lines.extend([f'theorem {name} :',
          f'    cut{cut}Depth{k}.all (fun p => (List.range 19).all',
          f'      (fun z => decide (rightRunB 8 0 {cut} (p++[z])=false)))=true := by',
          '  decide +kernel',''])
    lines.extend([f'#print axioms cut{cut}_width{k+1}_check' for k in range(3,7)])
    lines.extend(['end N228SpatialEightB.ShortBases',''])
    (OUT/f'Cut{cut}.lean').write_text('\n'.join(lines))
    third=['import P196.N228SpatialEightB.BaseData','',
           'namespace N228SpatialEightB.ShortBases',
           'set_option Elab.async false','set_option maxRecDepth 100000',
           'set_option maxHeartbeats 16000000','',
           f'private theorem cut{cut}_width3_all :',
           '    (List.range 19).all (fun a => (List.range 19).all (fun b =>',
           f'      (List.range 19).all (fun c => decide (rightRunB 8 0 {cut} [a,b,c]=false))))=true := by',
           '  decide +kernel','',
           f'theorem cut{cut}_width3_check : ∀ a b c : Fin 19,',
           f'    rightRunB 8 0 {cut} [a.val,b.val,c.val]=false := by',
           '  intro a b c',
           f'  have h1 := List.all_eq_true.mp cut{cut}_width3_all a.val (List.mem_range.mpr a.isLt)',
           '  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)',
           '  exact of_decide_eq_true (List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt))',
           '',f'#print axioms cut{cut}_width3_check',
           'end N228SpatialEightB.ShortBases','']
    (OUT/f'Width3Cut{cut}.lean').write_text('\n'.join(third))
manifest={'status':'ACTUAL_GENERATED_SOURCES; ALL_NEW_FINITE_CHECKS_PENDING',
          'p196_status':'UNDECIDED','producer_sha256':digest(Path(__file__)),
          'records':records,
          'generated_files':[{ 'path':str(p),'sha256':digest(p),'bytes':p.stat().st_size}
                              for p in sorted(OUT.glob('*.lean'))]}
(ROOT/'short_base_source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
(ROOT/'short_base_conversion_inputs.json').write_text(json.dumps(conversion_checks)+'\n')
print(json.dumps({'domains':len(records),'candidate_words':sum(r['root_words'] for r in records),
                  'files':len(manifest['generated_files']),
                  'bytes':sum(r['bytes'] for r in manifest['generated_files'])}))
