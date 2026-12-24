#!/usr/bin/env python3
"""Generate disjoint Lean sources only; never evaluate trajectories or invoke Lean."""
from pathlib import Path
import hashlib,json,sys
ROOT=Path('/workspace/scratch/a43c7950c7f3')
WORK=ROOT/'lean-work';LEAN=WORK/'lean';OUT=WORK/'evidence/EighteenLiteralSplit'
STAGE=ROOT/'certificate-ci-stage'
PREFIX='P196.NeutralNineBoundaryClock.EighteenLiteral'
NS='NeutralNineBoundaryClock.EighteenLiteral'
PRED='NeutralNineBoundaryClock.NineteenLiteral.originalFollows'
ORIGINAL='3098520ee8eaadcca8b6a02e0f63098743efd7642d59c758ad50862f02fce0d3'
UNTOUCHED={'Domain':'c46e9792db65d2a9a8e36261acdc42b11cc6dff93a3061194a352485b40ce076','Actual':'37bd1d68e98d533cb05255094b6131eb7425bc47b2802be8182bfead74830bfc','Exclusion':'dc93a0a26df2da1e4891b66b0f74b28d014545c56880986191faf22d6d849478'}
OPTIONS='''set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
'''
def sha(data):return hashlib.sha256(data).hexdigest()
def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(data if isinstance(data,bytes) else data.encode())
def save(path,data):write(path,json.dumps(data,indent=2,sort_keys=True)+'\n')
def source(module):return LEAN/Path(*module.split('.')).with_suffix('.lean')

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    inputs=json.loads((STAGE/'research/checkpoints/serotine12-left20-literal-ci/inputs.json').read_text())
    active={m:inputs['source_closure'][m]['sha256'] for m in inputs['target_modules']}
    def check_frozen():
        for m,h in active.items():
            assert sha(source(m).read_bytes())==h,m
            assert sha((STAGE/inputs['source_closure'][m]['path']).read_bytes())==h
        for n,h in UNTOUCHED.items():assert sha(source(PREFIX+'.'+n).read_bytes())==h,n
    check_frozen()
    old=OUT/'monolithic-uncompiled/Certificate.lean.txt'
    if not old.exists():
        assert sha(source(PREFIX+'.Certificate').read_bytes())==ORIGINAL
        write(old,source(PREFIX+'.Certificate').read_bytes())
    assert sha(old.read_bytes())==ORIGINAL
    original=old.read_text()
    for n in UNTOUCHED:write(OUT/'checkpoint7-unchanged'/(n+'.lean.txt'),source(PREFIX+'.'+n).read_bytes())
    records={};bs=[b for b in range(19) if b!=9]
    def emit(module,text,endpoints,role,**metadata):
        path=source(module);data=text.encode()
        if path.exists() and module!=PREFIX+'.Certificate':assert path.read_bytes()==data,('existing source differs',module)
        write(path,data)
        snapshot=Path('source')/Path(*module.split('.')[3:]).with_suffix('.lean.txt')
        write(OUT/snapshot,data)
        records[module]={'path':str(path),'relative_path':str(path.relative_to(WORK)),'snapshot':str(snapshot),'source_sha256':sha(data),'bytes':len(data),'role':role,'endpoints':endpoints,**metadata}
    for a in range(19):
        for b in bs:
            module=f'{PREFIX}.Cases.A{a:02d}B{b:02d}';name=f'case_a{a:02d}_b{b:02d}_follows_228_eq_false'
            text=f'''import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain

/-! Fixed fresh pair({a},{b}), second coefficient different from nine.
All76 original phases and horizon228 remain. Source-only until strict
build, official replay and axiom audit. No nineteen-tail case is evaluated. -/
namespace {NS}

{OPTIONS}
/-- All76 phases for this exact fresh eighteen-tail literal word. -/
theorem {name} :
    ∀ t : Fin 76,
      {PRED} 228 t.val
        ([{a},{b}]++List.replicate 18 9) = false := by
  decide +kernel

#print axioms {name}

end {NS}
'''
            emit(module,text,[NS+'.'+name],'finite_kernel_case',coefficient_a=a,coefficient_b=b,phase_count=76,trajectory_horizon=228)
    for a in range(19):
        module=f'{PREFIX}.Rows.A{a:02d}';name=f'fresh_row{a:02d}_rejects'
        imps='\n'.join(f'import {PREFIX}.Cases.A{a:02d}B{b:02d}' for b in bs)
        alternatives=' ∨ '.join(f'b = {b}' for b in bs);branches=' | '.join('rfl' for _ in bs)
        applications='\n'.join(f'  · exact case_a{a:02d}_b{b:02d}_follows_228_eq_false ⟨t,ht⟩' for b in bs)
        text=f'''{imps}

/-! Symbolic assembly of18 non-nine second coefficients for first
coefficient{a}. No trajectory decision occurs in this module. -/
namespace {NS}

{OPTIONS}
/-- Reuse the disjoint fixed-pair certificates for this row. -/
theorem {name} (b t : Nat)
    (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    {PRED} 228 t
      ([{a},b]++List.replicate 18 9) = false := by
  have hcases : {alternatives} := by omega
  rcases hcases with {branches}
{applications}

#print axioms {name}

end {NS}
'''
        emit(module,text,[NS+'.'+name],'symbolic_row_assembly',coefficient_a=a,second_coefficients=bs)
    marker='private theorem fresh_rejects :'
    fresh=original[original.index(marker):original.index(' := by\n  decide +kernel',original.index(marker))]
    tail=original[original.index('private theorem rejects (a b t : Nat)'):]
    imps='\n'.join(f'import {PREFIX}.Rows.A{a:02d}' for a in range(19))
    alternatives=' ∨ '.join(f'a = {a}' for a in range(19));branches=' | '.join('rfl' for _ in range(19))
    applications='\n'.join(f'  · exact fresh_row{a:02d}_rejects b t hb hbnine ht' for a in range(19))
    text=f'''import {PREFIX}.Domain
import P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate
{imps}

/-! Source-only symbolic assembly of the complete original eighteen-tail
domain. Each of342 fixed fresh pairs retains all76 phases. Second
coefficient nine reuses the nineteen-tail theorem as in checkpoint7.
No full-domain numerical decision occurs here. All new sources remain
unaccepted until strict build, official replay and axiom audit succeed. -/
namespace {NS}

{OPTIONS}
private theorem fresh_rejects_by_coefficients (a b t : Nat)
    (ha : a < 19) (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    {PRED} 228 t
      ([a,b]++List.replicate 18 9) = false := by
  have hcases : {alternatives} := by omega
  rcases hcases with {branches}
{applications}

/-- Preserve the original fresh-domain interface using only the342
fixed-pair certificates. No trajectory evaluation occurs here. -/
{fresh} := by
  intro a b hb t
  have hblt : b < 19 := List.mem_range.mp (List.mem_filter.mp hb).1
  have hbnine : b ≠ 9 := by
    intro heq
    subst b
    simp at hb
  exact fresh_rejects_by_coefficients a.val b t.val
    a.isLt hblt hbnine t.isLt

{tail}'''
    emit(PREFIX+'.Certificate',text,[NS+'.survivors_eq_nil'],'symbolic_complete_domain_assembly')
    assert text[text.index('private theorem rejects (a b t : Nat)'):]==tail and fresh in text
    for n,eps in {'Domain':['rejects_of_survivors_nil'],'Actual':['no_literal_row_of_empty','tail_at_most_seventeen_of_empty'],'Exclusion':['no_literal_row','tail_at_most_seventeen']}.items():
        emit(PREFIX+'.'+n,source(PREFIX+'.'+n).read_text(),[NS+'.'+e for e in eps],'unchanged_checkpoint7_source')
    order=([PREFIX+'.Domain']+[f'{PREFIX}.Cases.A{a:02d}B{b:02d}' for a in range(19) for b in bs]+[f'{PREFIX}.Rows.A{a:02d}' for a in range(19)]+[PREFIX+'.Certificate',PREFIX+'.Actual',PREFIX+'.Exclusion'])
    eps=[e for m in order for e in records[m]['endpoints']]
    assert len(order)==len(records)==365 and len(eps)==len(set(eps))==367
    registry={'NeutralNineEighteenLiteralSplit':{'id':'NeutralNineEighteenLiteralSplit','title':'Original eighteen-tail fixed-pair certificates and physical consumers','scope':'Source-only pending gate:342 fixed fresh pairs,19 symbolic rows, complete original domain and unchanged physical consumers. The b=9 domain reuses the separately gated nineteen-tail certificate.','roots':order,'modules':order,'endpoints':eps,'endpoint_modules':{e:m for m in order for e in records[m]['endpoints']}}}
    save(OUT/'registry-fragment.json',registry)
    sys.path.insert(0,str(STAGE/'tools'))
    from lean_source import imports,strip
    todo=order[:];closure={}
    while todo:
        m=todo.pop()
        if m in closure:continue
        path=source(m);data=path.read_bytes();deps=sorted(imports(strip(data.decode())))
        if m in records:status='EIGHTEEN_PENDING_SOURCE_ONLY'
        elif m in active:status='NINETEEN_PENDING_ACTIVE_GATE_UNCHANGED'
        else:
            assert m in inputs['all_existing_accepted_sources_unchanged'],m
            assert sha(data)==inputs['all_existing_accepted_sources_unchanged'][m]['sha256']
            status='EXACT_ACCEPTED_SOURCE_UNCHANGED'
        closure[m]={'path':str(path.relative_to(WORK)),'source_sha256':sha(data),'imports':deps,'status':status}
        todo.extend(x for x in deps if x.startswith('P196.'))
    admitted=set(closure)-set(records)
    for m in order:
        assert {x for x in closure[m]['imports'] if x.startswith('P196.')}<=admitted,m
        admitted.add(m)
    assert admitted==set(closure)
    save(OUT/'source-closure.json',dict(sorted(closure.items())))
    check_frozen()
    manifest={'status':'SOURCE_ONLY_UNELABORATED','compiler_invocations':0,'checker_invocations':0,'trajectory_evaluations':0,'remote_mutations':0,
      'original_checkpoint_commit':'2b7a5aec5ab97147cba0322d704d7ed07af43612','original_certificate_sha256':ORIGINAL,
      'active_nineteen_source_commit':'7979f17b4c5481eaf38dc1e719e97a9f0ef6b605','active_nineteen_status':'PENDING_ACTUAL_GATE_NOT_ACCEPTED_BY_THIS_GENERATOR','active_nineteen_source_hashes_unchanged':active,'unchanged_checkpoint7_sources':UNTOUCHED,
      'original_predicate':PRED,'horizon':228,'phase_domain':'Fin76','fresh_coefficient_domain':{'a':list(range(19)),'b':bs},'fresh_fixed_pair_count':342,'phases_per_case':76,'fresh_start_count':25992,'reused_b9_start_count':1444,'complete_start_count':27436,
      'numerical_case_modules':342,'symbolic_row_modules':19,'complete_eighteen_module_count':365,'complete_eighteen_endpoint_count':367,'changed_or_new_split_module_count':362,'source_closure_count':len(closure),'closure_status_counts':{v:sum(e['status']==v for e in closure.values()) for v in sorted({e['status'] for e in closure.values()})},
      'public_certificate_statement_preserved':True,'original_fresh_interface_preserved':True,'original_rejects_and_public_survivor_body_preserved_byte_for_byte':True,
      'resource_claim':'Static partition only; no measured runtime or memory prediction.','native_limits_not_changed':{'address_space_bytes':8589934592,'per_process_cpu_seconds':1200,'per_process_wall_seconds':1200,'whole_gate_wall_seconds':3600},
      'native_execution_plan':'Not launched or added to active21 gate. Future scheduling must preserve accepted chunks and original resource limits.',
      'module_order':order,'modules':dict(sorted(records.items())),'generator_sha256':sha(Path(__file__).read_bytes()),'source_parser_sha256':sha((STAGE/'tools/lean_source.py').read_bytes())}
    save(OUT/'manifest.json',manifest);write(OUT/'generate_split.py',Path(__file__).read_bytes())
    print(json.dumps({k:manifest[k] for k in ['status','fresh_fixed_pair_count','fresh_start_count','reused_b9_start_count','complete_eighteen_module_count','complete_eighteen_endpoint_count','source_closure_count','closure_status_counts','compiler_invocations','trajectory_evaluations']}))

if __name__=='__main__':main()
