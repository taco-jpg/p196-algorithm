"""Read-only body-equivalence and exact external relabel review."""
from pathlib import Path
import ast, hashlib, json, re
from review_frozen_sources import ROOT, OUT, BASE, REL, sha, first, clause, signed

def body(text,sid):
    ns=BASE+f'.SavedStep{sid}Direct'
    if 'namespace '+ns+'\n' in text:
        return text.split('namespace '+ns+'\n',1)[1].split('end '+ns+'\n',1)[0]
    assert 'namespace '+BASE+'\n' in text
    short=f'SavedStep{sid}Direct'
    return text.split('namespace '+short+'\n',1)[1].split('end '+short+'\n',1)[0]

def literals(text,sid,row):
    b=body(text,sid)
    assert int(first(r'^def savedLearnedId : Nat := (\d+)$',b))==sid
    assert ast.literal_eval(first(r'^def savedHintIds : List Nat := (\[[^\n]*\])$',b))==row['saved_hints']
    h=re.findall(r'^def hint(\d+) : CNF\.Clause Nat := (\[[^\n]*\])$',b,re.M)
    assert [int(i)for i,_ in h]==list(range(len(row['saved_hints'])))
    assert [signed(clause(s))for _,s in h]==row['hint_clauses']
    assert first(r'^def savedHints : CNF Nat :=\n  (\[[^\n]*\])$',b)=='['+', '.join(f'hint{i:03d}'for i in range(len(h)))+']'
    assert signed(clause(first(r'^def savedLearned : CNF\.Clause Nat := (\[[^\n]*\])$',b)))==row['learned_clause']
    assert 'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned\n' in b
    assert 'theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=\n  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat' in b
    assert re.findall(r'^#print axioms (\S+)$',b,re.M)==['localFormula_relabel','saved_local_unsat','saved_clause_entailment']
    return b

def main():
    original_path=ROOT/'data/generation_internal.json';original=json.loads(original_path.read_text())
    report_path=OUT/'semantic_source_review.json';old_review=json.loads(report_path.read_text())
    assert sha(original_path)==old_review['plan_sha256']
    independent=json.loads((OUT/'independent_input_shape_audit.json').read_text())
    rows={r['saved_id']:r for r in independent['target_rows']};maps={r['saved_id']:r for r in independent['renamings']}
    original_by_id={sid:m for m in original['modules']for sid in m['saved_actions']}
    split_path=ROOT/'data/generation_internal_split.json';split=json.loads(split_path.read_text())
    assert sha(split_path)=='948945ed44d956df132db44b51fe3f104cb97590ac8c6ff9241e377621a3ffa7'
    split_checks=[]
    for m in split['modules']:
        assert len(m['saved_actions'])==1
        sid=m['saved_actions'][0];p=ROOT/m['path'];assert sha(p)==m['source_sha256'];previous=original_by_id[sid]
        previous_path=ROOT/previous['path'];assert sha(previous_path)==previous['source_sha256']
        assert body(p.read_text(),sid)==body(previous_path.read_text(),sid)
        if m['kind']=='direct':assert sha(p)==previous['source_sha256']
        else:
            archived=ROOT/'history/grouped_aliases'/previous['path']
            assert sha(archived)==previous['source_sha256']
            assert re.findall(r'^import (\S+)$',p.read_text(),re.M)==m['imports']
        split_checks.append({'saved_id':sid,'module':m['module'],'source_sha256':sha(p),
                             'original_source_sha256':previous['source_sha256'],'namespace_body_byte_identical':True})

    extra_checks=[];plan_receipts=[]
    old196xx=json.loads(Path('/workspace/scratch/4afafa01ec65/rup19592_19719/data/saved_batch.json').read_text())
    representative_rows={r['saved_id']:r for r in old196xx['samples']}
    dense_original={1:224,2:4894,3:5146}
    dense_formula=[[(2,True)],[(2,False),(1,False),(3,True)],[(1,True)],[(3,False)]]
    for name,pin in [('generation_literal.json','bb2121b7c435ad15fac64617430693ec8d171b512357bd9237fb382024243cc5'),
                     ('generation_external19600_19665.json','745d9732a24f1770b081de9b8fb74f48d9b268debc8290b49f6b87a46c0cb466')]:
        pp=ROOT/'data'/name;assert sha(pp)==pin;plan=json.loads(pp.read_text());plan_receipts.append({'path':str(pp),'sha256':pin})
        for m in plan['modules']:
            sid=m['saved_actions'][0];p=ROOT/m['path'];assert sha(p)==m['source_sha256'];text=p.read_text();row=rows[sid]
            b=literals(text,sid,row);mapping=maps[sid];rep=mapping['representative'];zero=dict(mapping['renaming_zero_based'])
            assert re.findall(r'^import (\S+)$',text,re.M)==m['imports']
            if name=='generation_literal.json':
                assert rep==19463
                pairs=[[int(a),int(c)]for a,c in re.findall(r'^  if v\.1 == (\d+) then (\d+) else$',b,re.M)]
                expected=[[i,zero[old-1]]for i,old in dense_original.items()]
                assert pairs==expected
                target=[signed([(dict(pairs)[v],polarity)for v,polarity in c])for c in dense_formula]
                assert target==row['hint_clauses']+[[-x]for x in row['learned_clause']]
                assert 'CNF.relabel rename (firstLiteralClauses.map DefaultClause.clause) = localFormula := by\n  rfl' in b
                assert 'exact CNF.unsat_relabel rename first_literal_unsat' in b
                special={'normalized_domain':'PosFin 4','dense_to_original_one_based':dense_original,
                         'dense_to_target_zero_based':pairs,'composition_exact':True}
            else:
                assert rep in [19600,19665]
                pairs=[[int(a),int(c)]for a,c in re.findall(r'^  if v == (\d+) then (\d+) else$',b,re.M)]
                assert pairs==mapping['renaming_zero_based']
                rr=representative_rows[rep];formula=rr['hint_clauses']+[[-x]for x in rr['learned_clause']]
                assert [[(zero[abs(x)-1]+1)*(1 if x>0 else -1)for x in c]for c in formula]==row['hint_clauses']+[[-x]for x in row['learned_clause']]
                ns=BASE+f'.SavedStep{rep}Direct'
                assert f'CNF.relabel rename {ns}.localFormula = localFormula := by\n  rfl' in b
                assert f'exact CNF.unsat_relabel rename {ns}.saved_local_unsat' in b
                dep=next(d for d in plan['dependencies']if d['saved_id']==rep)
                assert sha(dep['lean_path'])==dep['source_sha256'] and sha(dep['olean_path'])==dep['object_sha256']
                assert body(Path(dep['lean_path']).read_text(),rep)
                special={'external_source_sha256':dep['source_sha256'],'external_object_sha256':dep['object_sha256'],
                         'acceptance_receipts':'Root intake; this addendum verifies exact dependency bytes and source correspondence.'}
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',re.sub(r'/\-.*?\-/','',b,flags=re.S))
            assert m['endpoints']==[BASE+f'.SavedStep{sid}Direct.'+s for s in ['localFormula_relabel','saved_local_unsat','saved_clause_entailment']]
            extra_checks.append({'saved_id':sid,'source_sha256':sha(p),'representative':rep,
                                 'full_ordered_local_formula_transport':True,**special})
    literal=ROOT/'lean'/REL/'LiteralRup.lean'
    assert sha(literal)=='986b7bf1065d4b8abbedefe41975615f6e7b2bdd107b31ec6f1b3cb236c407b2'
    lit=literal.read_text()
    assert 'clause := [(p2, false), (p1, false), (p3, true)]' in lit
    assert '[DefaultClause.unit (p2, true), savedClause620,\n   DefaultClause.unit (p1, true), DefaultClause.unit (p3, false)]' in lit
    result={'schema':'p196-split-and-external-source-review-v1','status':'SOURCE_SEMANTICS_PASS',
            'script_sha256':sha(Path(__file__)),'prior_semantic_review_sha256':sha(report_path),
            'split_plan_sha256':sha(split_path),'split_checks':split_checks,'additional_plan_receipts':plan_receipts,
            'additional_alias_checks':extra_checks,'literal_dependency_source_sha256':sha(literal),
            'summary':{'unchanged_direct_bodies':8,'unchanged_internal_alias_bodies':34,'normalized_external_aliases':6,'other_external_aliases':4,'reviewed_actions_in_union':52},
            'defects':[],'scope':'Static source equality and relabel review only. This addendum does not assert successful new kernel gates or independently revalidate the external acceptance receipts. The12 aliases of19515 are not included.'}
    p=OUT/'split_and_reuse_review.json';p.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'path':str(p),'sha256':sha(p),'status':result['status'],'summary':result['summary']},indent=2))

if __name__=='__main__':main()
