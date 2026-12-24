"""Static final permutation review plus existing internal receipt aggregation."""
from pathlib import Path
from collections import Counter, defaultdict, deque
import ast, hashlib, json, re
from review_frozen_sources import ROOT, OUT, BASE, REL, sha, first, clause, signed
from review_split_and_reuse import body

def parse_target(text,sid,row):
    b=body(text,sid)
    assert int(first(r'^def savedLearnedId : Nat := (\d+)$',b))==sid
    assert ast.literal_eval(first(r'^def savedHintIds : List Nat := (\[[^\n]*\])$',b))==row['saved_hints']
    declarations=re.findall(r'^def hint(\d+) : CNF\.Clause Nat := (\[[^\n]*\])$',b,re.M)
    assert [int(i)for i,_ in declarations]==list(range(len(row['saved_hints'])))
    assert [signed(clause(s))for _,s in declarations]==row['hint_clauses']
    assert first(r'^def savedHints : CNF Nat :=\n  (\[[^\n]*\])$',b)=='['+', '.join(f'hint{i:03d}'for i in range(len(declarations)))+']'
    assert signed(clause(first(r'^def savedLearned : CNF\.Clause Nat := (\[[^\n]*\])$',b)))==row['learned_clause']
    assert 'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned\n' in b
    assert 'theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=\n  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat' in b
    return b

def normalized(c):
    assert len({abs(x)for x in c})==len(c), 'literal-sort ties require separate treatment'
    return tuple(sorted(((abs(x)-1,x>0)for x in c),key=lambda pair:pair[0]))

def parse_axioms(log,names):
    found={}
    for name,words in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S):
        found[name]=[s.strip()for s in words.split(',')if s.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log):found[name]=[]
    assert set(found)==set(names)
    assert all(set(xs)<={'propext','Classical.choice','Quot.sound'}for xs in found.values())
    return found

def closure(source):
    found={}
    def visit(p):
        for name in re.findall(r'^import (\S+)$',p.read_text(),re.M):
            if not name.startswith('P196.') or name in found:continue
            src=ROOT/'lean'/Path(name.replace('.','/')).with_suffix('.lean');obj=src.with_suffix('.olean')
            found[name]={'source_sha256':sha(src),'object_sha256':sha(obj)};visit(src)
    visit(source)
    return found

def main():
    pp=ROOT/'data/generation_permutation.json';assert sha(pp)=='c1bb41c0411f1163ae4a6a117a68a9918577b41ba4251d1d5d03d2e519dc7b4c'
    plan=json.loads(pp.read_text());ap=OUT/'independent_input_shape_audit.json';assert sha(ap)==plan['independent_audit_sha256']
    audit=json.loads(ap.read_text());rows={r['saved_id']:r for r in audit['target_rows']}
    rep=rows[19853];rep_formula=rep['hint_clauses']+[[-x]for x in rep['learned_clause']]
    helper=plan['modules'][0];hp=ROOT/helper['path'];assert sha(hp)==helper['source_sha256'];ht=hp.read_text()
    assert helper['kind']=='permutation_helper' and not helper['saved_actions']
    assert 'c.mergeSort (fun x y => decide (x.1 ≤ y.1))' in ht
    assert 'def sortedFormula (f : CNF Nat) : CNF Nat := f.map sortedClause' in ht
    assert 'List.mergeSort_perm c _' in ht
    assert 'Bool.or_left_comm _ _ _' in ht and 'Bool.and_left_comm _ _ _' in ht
    assert 'rw [← eval_eq_of_sorted_perm a f g h]\n  exact hf a' in ht
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',re.sub(r'/\-.*?\-/','',ht,flags=re.S))
    assert re.findall(r'^#print axioms (\S+)$',ht,re.M)==[e.rsplit('.',1)[1]for e in helper['endpoints']]
    helper_review={
        'source_sha256':sha(hp),'endpoints':helper['endpoints'],
        'clause_permutation':'Induction on List.Perm; Bool disjunction commutes in swap; cons and trans preserve equality.',
        'formula_permutation':'Induction on List.Perm; Bool conjunction commutes in swap; cons and trans preserve equality.',
        'literal_sorting':'List.mergeSort_perm proves sortedClause is a permutation for any comparator; no deletion, set conversion or simplification occurs.',
        'formula_eval_transport':'Combines sorting evaluation equality with permutation equality for the complete clause list.',
        'unsat_transport':'Rewrites each target assignment evaluation using the equality and invokes source CNF.Unsat.',
        'status':'SEMANTIC_SOURCE_REVIEW_ONLY_NOT_KERNEL_ACCEPTANCE'}
    checks=[];endpoint_count=len(helper['endpoints'])
    for module in plan['modules'][1:]:
        sid=module['saved_actions'][0];assert 19898<=sid<=19909 and module['representative_saved_ids']==[19853]
        p=ROOT/module['path'];assert sha(p)==module['source_sha256'];text=p.read_text();b=parse_target(text,sid,rows[sid])
        assert re.findall(r'^import (\S+)$',text,re.M)==[
            'P196.FoldedDFAMonitor.Native22Refutation.SavedRupDirect19853',
            'P196.FoldedDFAMonitor.Native22Refutation.SavedRupClausePermutationTransport']
        rename=b.split('def rename (v : Nat) : Nat :=\n',1)[1].split('\ntheorem localFormula_relabel_perm',1)[0]
        pairs=[(int(a),int(c))for a,c in re.findall(r'^  if v == (\d+) then (\d+) else$',rename,re.M)]
        assert rename==''.join(f'  if v == {a} then {c} else\n'for a,c in pairs)+'  0\n'
        mapping=dict(pairs);assert len(pairs)==len(mapping)==len(set(mapping.values()))==47
        assert set(mapping)=={abs(x)-1 for c in rep_formula for x in c}
        mapped=[[(mapping[abs(x)-1]+1)*(1 if x>0 else -1)for x in c]for c in rep_formula]
        target=rows[sid]['hint_clauses']+[[-x]for x in rows[sid]['learned_clause']]
        lhs,rhs=[normalized(c)for c in mapped],[normalized(c)for c in target]
        assert len(lhs)==len(rhs)==48 and Counter(lhs)==Counter(rhs)
        available=defaultdict(deque)
        for i,c in enumerate(rhs):available[c].append(i)
        permutation=[available[c].popleft()for c in lhs]
        assert sorted(permutation)==list(range(48)) and all(lhs[i]==rhs[j]for i,j in enumerate(permutation))
        repns=BASE+'.SavedStep19853Direct'
        certificate=(f'theorem localFormula_relabel_perm :\n    (sortedFormula (CNF.relabel rename {repns}.localFormula)).Perm (sortedFormula localFormula) := by\n  decide +kernel')
        assert certificate in b
        assert f'eval_eq_of_sorted_perm a (CNF.relabel rename {repns}.localFormula) localFormula localFormula_relabel_perm' in b
        assert (f'unsat_of_sorted_perm (CNF.relabel rename {repns}.localFormula) localFormula localFormula_relabel_perm\n    (CNF.unsat_relabel rename {repns}.saved_local_unsat)') in b
        expected=[BASE+f'.SavedStep{sid}Direct.'+n for n in ['localFormula_relabel_perm','localFormula_eval_eq','saved_local_unsat','saved_clause_entailment']]
        assert module['endpoints']==expected
        assert re.findall(r'^#print axioms (\S+)$',b,re.M)==[e.rsplit('.',1)[1]for e in expected]
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',re.sub(r'/\-.*?\-/','',b,flags=re.S))
        checks.append({'saved_id':sid,'source_sha256':sha(p),'representative':19853,'variable_count':47,
                       'renaming_zero_based':pairs,'clauses':48,'literal_occurrences':sum(map(len,target)),
                       'target_clause_indices_for_source_clauses':permutation,'literal_and_clause_multiplicities_preserved':True,
                       'tie_free_literal_sorting':True,'original_saved_hint_order_in_definition':True})
        endpoint_count+=len(expected)
    assert len(checks)==12 and endpoint_count==53

    split_path=ROOT/'data/generation_internal_split.json';split=json.loads(split_path.read_text());gates=[]
    assert sha(split_path)=='948945ed44d956df132db44b51fe3f104cb97590ac8c6ff9241e377621a3ffa7'
    for module in split['modules']:
        source=ROOT/module['path'];assert sha(source)==module['source_sha256'];obj=source.with_suffix('.olean');deps=closure(source);stages={}
        for stage in ['compile','replay','audit']:
            rp=ROOT/'logs'/module['module'].split('.')[-1]/(stage+'.json');lp=rp.with_suffix('.log');receipt=json.loads(rp.read_text())
            assert receipt['status']=='PASSED' and receipt['returncode']==0
            assert receipt['source_sha256']==sha(source) and receipt['object_sha256']==sha(obj)
            assert receipt['import_closure']==deps and receipt['log_sha256']==sha(lp)
            log=lp.read_text()
            if stage=='replay':assert log=='replaying '+module['module']+'\n'
            else:assert parse_axioms(log,module['endpoints'])==receipt['axioms']
            stages[stage]={'receipt_sha256':sha(rp),'log_sha256':sha(lp),'seconds':receipt['seconds'],
                           'source_sha256':receipt['source_sha256'],'object_sha256':receipt['object_sha256']}
        gates.append({'module':module['module'],'saved_actions':module['saved_actions'],'same_source_object_all_stages':True,
                      'exact_import_closure':deps,'stages':stages})
    assert len(gates)==42
    union=[];manifest_pins=[]
    for name in ['generation_internal_split.json','generation_literal.json','generation_external19600_19665.json','generation_permutation.json']:
        p=ROOT/'data'/name;d=json.loads(p.read_text());manifest_pins.append({'path':str(p),'sha256':sha(p)})
        for module in d['modules']:union.extend(module['saved_actions'])
    assert len(union)==64 and sorted(union)==list(range(19848,19912))
    result={'schema':'p196-final-semantic-review-and-internal-evidence-v1','status':'SOURCE_REVIEW_PASS_64_ACTIONS_INTERNAL42_EVIDENCE_BOUND',
            'script_sha256':sha(Path(__file__)),'input_audit_sha256':sha(ap),'permutation_plan_sha256':sha(pp),
            'helper_source_review':helper_review,'permutation_alias_reviews':checks,'internal42_evidence':gates,
            'manifest_pins':manifest_pins,'summary':{'source_review_union_actions':64,'new_helper_endpoints':5,'new_permutation_alias_endpoints':48,'all_source_review_union_endpoints':201,'completed_internal_module_gates':42,'completed_internal_stage_receipts':126,'completed_internal_action_endpoints':118},
            'defects':[],'scope':['Permutation helper and final12 aliases are source-reviewed, not labelled kernel-accepted here.','Only42 internal actions receive newly aggregated actual kernel/replay/imported-axiom evidence.','The other22 target actions remain outside this evidence aggregation, even when root verification is running.','No19515 source, proof or dependency is used.','All original literals, original hint-order definitions and complete formula multiplicities are preserved.','No Lean, solver or new replay was invoked by this reviewer; no global refutation or P196 verdict is asserted.']}
    output=OUT/'final_source_review.json';output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'path':str(output),'sha256':sha(output),'status':result['status'],'summary':result['summary']},indent=2))

if __name__=='__main__':main()
