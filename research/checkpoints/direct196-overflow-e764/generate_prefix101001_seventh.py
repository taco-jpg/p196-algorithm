"""Serialize supplied5536 rows; existing CodeCert checks complete inverses."""
import hashlib
import json
from pathlib import Path
HERE=Path(__file__).parent
NS='Direct196Overflow.Prefix101001Seventh'
PFX='P196.Direct196Overflow.'
B='Prefix101001Seventh'
rows=json.loads((HERE/'prefix101001_seventh_certificate.json').read_text())['rows']
assert len(rows)==5536 and rows==sorted(rows,key=lambda r:r['code'])
assert len({r['code'] for r in rows})==len(rows)
leaves=[];branches=[];defs=[]
def literal(rs):
    if not rs:return '.empty'
    m=len(rs)//2;r=rs[m]
    return f"(.node {r['code']} {r['rank']} {literal(rs[:m])} {literal(rs[m+1:])})"
def build(rs):
    if len(rs)<=48:
        name=f'leaf{len(leaves):03d}';leaves.append(name)
        defs.append(f'def {name} : CodeTree := {literal(rs)}')
        return name,f'{name}_checked'
    m=len(rs)//2;r=rs[m]
    l,lp=build(rs[:m]);rt,rp=build(rs[m+1:])
    name=f'branch{len(branches):03d}';branches.append((name,r))
    defs.append(f"def {name} : CodeTree := .node {r['code']} {r['rank']} {l} {rt}")
    return name,f'⟨{lp}, {name}_checked, {rp}⟩'
root,proof=build(rows)
batch_count=(len(leaves)+7)//8
common=f'namespace {NS}\nopen Agent124.CodeCert Agent124.PrefixK Agent124.PrefixR\nopen SevenColumn.Certificate\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n'
files={}
files[B+'Data.lean']='import P196.Agent117P2641.Agent124CodeCert\n\n'+common+'\n\n'.join(defs)+f'\n\ndef tree : CodeTree := {root}\n\ndef target (c : Fin 3) : List Nat :=\n  if c.val=0 then [11,0,11,0,0,0,11] else if c.val=1 then [11,0,11,0,0,11,0] else [11,0,11,0,0,11,11]\n\nend {NS}\n'
for batch in range(batch_count):
    text=f'import {PFX}{B}Data\n\n'+common+'\n'
    for j,name in enumerate(leaves):
        if j%batch_count==batch:
            text+=f'theorem {name}_checked : {name}.All (fun c r => rowOK tree 7 c r=true) :=\n  allRowsC_sound (by decide +kernel)\n\n'
    for j,(name,r) in enumerate(branches):
        if j%batch_count==batch:
            text+=f"theorem {name}_checked : rowOK tree 7 {r['code']} {r['rank']}=true := by\n  decide +kernel\n\n"
    files[B+f'Rows{batch}.lean']=text+f'end {NS}\n'
shortbase=HERE/(B+'ShortBase.lean')
if not shortbase.exists():
    shortbase=next(p/('lean/P196/Direct196Overflow/'+B+'ShortBase.lean')
        for p in HERE.parents
        if (p/('lean/P196/Direct196Overflow/'+B+'ShortBase.lean')).exists())
files[B+'ShortBase.lean']=shortbase.read_text()
for batch in range(10):
    sliced=f'import {PFX}{B}ShortBase\n\n'+common+'\n'
    for a in range(2*batch,min(2*batch+2,19)):
        for n in (5,6):
            sliced+=f'theorem short{n}_slice{a:02d} : (shortSlice {n} {a}).all (shortOKC tree)=true := by\n  decide +kernel\n\n'
    files[B+f'ShortSlices{batch}.lean']=sliced+f'end {NS}\n'
short='\n'.join(f'import {PFX}{B}ShortSlices{i}' for i in range(10))+'\n\n'+common+'\n'
for n in range(5):
    short+=f'theorem short{n}_checked : (symWords {n}).all (shortOKC tree)=true := by\n  decide +kernel\n\n'
for n in (5,6):
    short+=f'theorem short{n}_checked : (symWords {n}).all (shortOKC tree)=true := by\n  apply all_short_of_slices {n} (by decide)\n  intro a ha\n'
    short+='  have hc : '+' ∨ '.join(f'a={a}' for a in range(19))+' := by omega\n'
    short+='  rcases hc with '+' | '.join('rfl' for _ in range(19))+'\n'
    for a in range(19):short+=f'  · exact short{n}_slice{a:02d}\n'
    short+='\n'
short+='theorem short_closed : ShortClosed 7 (R tree) := by\n  apply shortClosed_of_widths\n  intro n hn\n  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega\n  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl\n'
for n in range(7):short+=f'  · exact short{n}_checked\n'
short+=f'\n#print axioms short_closed\nend {NS}\n'
files[B+'Short.lean']=short
imports='\n'.join(f'import {PFX}{B}Rows{i}' for i in range(batch_count))+f'\nimport {PFX}{B}Short\n'
main=imports+'\n'+common+'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen NormalizationBridge SevenColumnProjection SevenColumn.ShortBoundary\n\n'
main+=f'theorem rows_checked : tree.All (fun c r => rowOK tree 7 c r=true) :=\n  {proof}\n\n'
main+='theorem rows_closed : RowsClosed 7 (R tree) :=\n  rowsClosed_of_all (by decide) rows_checked\n\n'
main+='theorem targets_checked : ∀ c : Fin 3, R tree (target c)=some 27 := by\n  decide +kernel\n\n'
main+='theorem certificate_checked : RowsClosed 7 (R tree) ∧ ShortClosed 7 (R tree) ∧\n    ∀ c : Fin 3, R tree (target c)=some 27 :=\n  ⟨rows_closed,short_closed,targets_checked⟩\n\n'
template=HERE/'Prefix1011Fifth.lean'
if not template.exists():
    template=next(p/'lean/P196/Direct196Overflow/Prefix1011Fifth.lean'
        for p in HERE.parents
        if (p/'lean/P196/Direct196Overflow/Prefix1011Fifth.lean').exists())
old=template.read_text()
start=old.index('/-- All actual admissible ancestries')
end=old.index('/-- The uniform ancestry bound is sharp.')
consumer=old[start:end].replace('Fin 2','Fin 3')
consumer=consumer.replace('≤8','≤27').replace('some 8','some 27')
consumer=consumer.replace('width5','width7').replace('lookup tree','R tree').replace('projectK 5','projectK 7').replace('(k:=5)','(k:=7)')
consumer=consumer.replace('projectK_congr 5','projectK_congr 7')
consumer=consumer.replace('either target','any of the three targets').replace('Neither target','None of the three targets')
main+=consumer
for name in ['rows_checked','rows_closed','targets_checked','certificate_checked','iterated_prefix_ancestry','ordinary_prefix_ancestry','no_196_palindrome_after_prefix']:
    main+=f'\n#print axioms {name}'
main+=f'\nend {NS}\n'
files[B+'.lean']=main
manifest=[]
for name,text in files.items():
    path=HERE/name;path.write_text(text);raw=text.encode()
    manifest.append(dict(path='lean/P196/Direct196Overflow/'+name,local=str(path),
        bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest()))
(HERE/'prefix101001_seventh_source_manifest.json').write_text(json.dumps(dict(
    status='LEAN_SOURCE_PENDING_COMPILATION',rows=len(rows),leaf_max_rows=48,
    leaves=len(leaves),branch_checks=len(branches),files=manifest),indent=2)+'\n')
print(json.dumps(dict(files=len(files),rows=len(rows),leaves=len(leaves),branches=len(branches))))
