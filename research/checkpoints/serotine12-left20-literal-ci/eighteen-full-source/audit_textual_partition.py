#!/usr/bin/env python3
"""Independent source/hash audit; never import the generator or evaluate Lean."""
from pathlib import Path
import ast,hashlib,json,re,sys
ROOT=Path('/workspace/scratch/a43c7950c7f3');WORK=ROOT/'lean-work';LEAN=WORK/'lean'
HERE=Path(__file__).resolve().parent;STAGE=ROOT/'certificate-ci-stage'
PREFIX='P196.NeutralNineBoundaryClock.EighteenLiteral';NS='NeutralNineBoundaryClock.EighteenLiteral'
PRED='NeutralNineBoundaryClock.NineteenLiteral.originalFollows'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
path=lambda m:LEAN/Path(*m.split('.')).with_suffix('.lean')
sys.path.insert(0,str(STAGE/'tools'))
from lean_source import imports,strip,banned_matches,meta_matches

def main():
    manifest=json.loads((HERE/'manifest.json').read_text())
    registry=json.loads((HERE/'registry-fragment.json').read_text())['NeutralNineEighteenLiteralSplit']
    records=manifest['modules'];bs=set(range(19))-{9}
    expected={(a,b) for a in range(19) for b in bs};observed={};module_names=set()
    for f in sorted((LEAN/'P196/NeutralNineBoundaryClock/EighteenLiteral/Cases').glob('*.lean')):
        match=re.fullmatch(r'A(\d{2})B(\d{2})\.lean',f.name);assert match,f
        a,b=map(int,match.groups());pair=(a,b);assert pair in expected and pair not in observed
        m=PREFIX+'.Cases.'+f.stem;module_names.add(m)
        text=strip(f.read_text());compact=re.sub(r'\s+','',text)
        name=f'case_a{a:02d}_b{b:02d}_follows_228_eq_false'
        exact=f'theorem{name}:∀t:Fin76,{PRED}228t.val([{a},{b}]++List.replicate189)=false:=bydecide+kernel'
        assert exact in compact,(m,'statement')
        assert re.findall(r'\btheorem\s+(\w+)',text)==[name]
        assert len(re.findall(r'\bdecide\s*\+kernel\b',text))==1
        assert imports(text)==['P196.NeutralNineBoundaryClock.NineteenLiteral.Domain']
        assert records[m]['coefficient_a']==a and records[m]['coefficient_b']==b
        assert records[m]['endpoints']==[NS+'.'+name];observed[pair]=m
    assert set(observed)==expected and len(observed)==342
    row_names=[]
    for f in sorted((LEAN/'P196/NeutralNineBoundaryClock/EighteenLiteral/Rows').glob('*.lean')):
        match=re.fullmatch(r'A(\d{2})\.lean',f.name);assert match,f
        a=int(match.group(1));assert a in range(19)
        m=PREFIX+'.Rows.'+f.stem;module_names.add(m);row_names.append(a)
        text=strip(f.read_text());compact=re.sub(r'\s+','',text)
        assert f'theoremfresh_row{a:02d}_rejects(bt:Nat)(hb:b<19)(hbnine:b≠9)(ht:t<76):{PRED}228t([{a},b]++List.replicate189)=false:=by' in compact
        assert imports(text)==[observed[a,b] for b in sorted(bs)]
        declaration=re.search(r'have hcases : (.*?) := by omega',text,re.S).group(1)
        assert re.findall(r'b\s*=\s*(\d+)',declaration)==[str(b) for b in sorted(bs)]
        calls=re.findall(r'exact case_a(\d{2})_b(\d{2})_follows_228_eq_false ⟨t,ht⟩',text)
        assert [(int(x),int(y)) for x,y in calls]==[(a,b) for b in sorted(bs)]
        assert not re.search(r'\bdecide\b',text)
    assert row_names==list(range(19))
    original=(HERE/'monolithic-uncompiled/Certificate.lean.txt').read_text()
    certificate=path(PREFIX+'.Certificate').read_text();clean=strip(certificate)
    tail_marker='private theorem rejects (a b t : Nat)'
    assert original[original.index(tail_marker):]==certificate[certificate.index(tail_marker):]
    marker='private theorem fresh_rejects :'
    signature=lambda t:t[t.index(marker):t.index(' := by',t.index(marker))]
    assert signature(original)==signature(certificate)
    assert imports(clean)==[PREFIX+'.Domain','P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate']+[f'{PREFIX}.Rows.A{a:02d}' for a in range(19)]
    declaration=re.search(r'have hcases : (.*?) := by omega',clean,re.S).group(1)
    assert re.findall(r'a\s*=\s*(\d+)',declaration)==[str(a) for a in range(19)]
    assert re.findall(r'exact fresh_row(\d{2})_rejects b t hb hbnine ht',clean)==[f'{a:02d}' for a in range(19)]
    assert not re.search(r'\bdecide\b',clean)
    assert 'NeutralNineBoundaryClock.NineteenLiteral.follows_228_eq_false a t ha ht' in certificate
    for n,h in manifest['unchanged_checkpoint7_sources'].items():assert sha(path(PREFIX+'.'+n))==h
    module_names.update(PREFIX+'.'+n for n in ['Domain','Certificate','Actual','Exclusion'])
    assert module_names==set(records)==set(registry['modules'])==set(registry['roots'])
    endpoints=[e for m in records.values() for e in m['endpoints']]
    assert len(endpoints)==len(set(endpoints))==367 and set(endpoints)==set(registry['endpoints'])
    for m,e in records.items():
        assert sha(path(m))==e['source_sha256']==sha(HERE/e['snapshot']),m
        text=strip(path(m).read_text());assert not list(banned_matches(text)) and not list(meta_matches(text)),m
        for endpoint in e['endpoints']:assert registry['endpoint_modules'][endpoint]==m
    closure=json.loads((HERE/'source-closure.json').read_text());actual={};todo=list(module_names)
    while todo:
        m=todo.pop()
        if m in actual:continue
        deps=sorted(imports(strip(path(m).read_text())))
        actual[m]={'source_sha256':sha(path(m)),'imports':deps}
        assert actual[m]['source_sha256']==closure[m]['source_sha256'] and deps==closure[m]['imports']
        todo.extend(d for d in deps if d.startswith('P196.'))
    assert set(actual)==set(closure) and len(actual)==505
    available=set(actual)-module_names
    for m in manifest['module_order']:
        assert {d for d in actual[m]['imports'] if d.startswith('P196.')}<=available,m
        available.add(m)
    assert available==set(actual)
    frozen=json.loads((STAGE/'research/checkpoints/serotine12-left20-literal-ci/inputs.json').read_text())
    for m,h in manifest['active_nineteen_source_hashes_unchanged'].items():
        assert sha(path(m))==h==sha(STAGE/frozen['source_closure'][m]['path'])
    assert not list(HERE.rglob('*.lean'))
    ast.parse((HERE/'generate_split.py').read_text());ast.parse(Path(__file__).read_text())
    result={'status':'TEXTUAL_PARTITION_INTERFACE_AND_RULES_PASS_NO_LEAN','generator_imported_or_executed_by_audit':False,'fresh_pairs_exactly_once':342,'fresh_starts':342*76,'reused_b9_starts':19*76,'full_starts':19*19*76,'full_phase_binder':'Fin76','horizon':228,'case_modules':342,'symbolic_rows':19,'all_eighteen_modules':365,'registered_endpoints':367,'source_closure':505,'public_statement_and_original_b9_consumer_body_byte_identical':True,'original_private_fresh_signature_byte_identical':True,'active_nineteen_source_hashes_unchanged':21,'unchanged_original_domain_actual_exclusion':3,'compile_invocations':0,'checker_invocations':0,'trajectory_evaluations':0,'manifest_sha256':sha(HERE/'manifest.json'),'certificate_sha256':sha(path(PREFIX+'.Certificate')),'audit_script_sha256':sha(Path(__file__))}
    (HERE/'textual-partition-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':main()
