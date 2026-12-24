"""Static source/receipt review. Never invokes Lean or a solver."""
from pathlib import Path
import ast, hashlib, json, re

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT/'reviews'
BASE = 'Agent104.DFASafety.Native22Refutation.RupComposition'
REL = Path('P196/FoldedDFAMonitor/Native22Refutation')
PINS = {'source_sha256':'e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe',
        'object_sha256':'1db3fa8f3bf09c7d9b7152d512d8fcb0715e9739083d75ccf93b78e148a6665a'}

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def first(p,s):
    m=re.search(p,s,re.M)
    assert m is not None,p
    return m.group(1)
def clause(s): return ast.literal_eval(s.replace('true','True').replace('false','False'))
def signed(c): return [(v+1)*(1 if b else -1)for v,b in c]

def direct_inferences(block,hints,learned):
    formula=hints+[[(v,not b)]for v,b in learned]
    proof=block.split('theorem saved_local_unsat : CNF.Unsat localFormula := by\n',1)[1].split('\ntheorem saved_clause_entailment',1)[0]
    prefix='  intro a\n  cases he : CNF.eval a localFormula with\n  | false => rfl\n  | true =>\n'
    assert proof.startswith(prefix)
    pattern=re.compile(r'    have v(\d+) : a (\d+) = (true|false) := by\n      have hc := clause_at a localFormula he (\d+) (.+) rfl\n      simpa \[([^\]]*)\] using hc\n')
    facts={};indices=[];cursor=len(prefix)
    for m in pattern.finditer(proof):
        assert m.start()==cursor,proof[cursor:m.start()]
        label,v,truth,index,name,rewrites=m.groups();label,v,index=map(int,[label,v,index]);value=truth=='true'
        assert label==v+1 and v not in facts
        c=formula[index]
        if name.startswith('hint'): assert index==int(name[4:]) and index<len(hints)
        else: assert clause(name)==c
        dependencies=set()
        for item in map(str.strip,rewrites.split(',')):
            if item in {'CNF.Clause.eval',name}:continue
            assert re.fullmatch(r'v\d+',item),item
            old=int(item[1:])-1;assert old in facts;dependencies.add(old)
        unresolved=[]
        for variable,polarity in c:
            if variable in dependencies: assert facts[variable]!=polarity
            else:unresolved.append((variable,polarity))
        assert unresolved==[(v,value)],(index,unresolved,v,value)
        facts[v]=value;indices.append(index);cursor=m.end()
    final=re.fullmatch(r'    have hc := clause_at a localFormula he (\d+) hint(\d+) rfl\n    simp \[([^\]]*)\] at hc\n',proof[cursor:])
    assert final,proof[cursor:]
    index,hint=int(final.group(1)),int(final.group(2));assert index==hint==len(hints)-1
    deps=set()
    for item in map(str.strip,final.group(3).split(',')):
        if item in {'CNF.Clause.eval',f'hint{hint:03d}'}:continue
        assert re.fullmatch(r'v\d+',item);v=int(item[1:])-1;assert v in facts;deps.add(v)
    assert all(v in deps and facts[v]!=b for v,b in formula[index])
    assert indices==list(range(len(hints),len(formula)))+list(range(len(hints)-1))
    assert 'List.all_eq_true.mp h c (List.mem_of_getElem? he)' in block
    return {'written_inferences_checked':len(indices),'final_contradiction_checked':True}

def main():
    plan_path=ROOT/'data/generation_internal.json'
    assert sha(plan_path)=='1f84f660e7a9191be60af5704dfde15dadc7a8b2aae66a154ff4ecf05437403c'
    plan=json.loads(plan_path.read_text());audit_path=OUT/'independent_input_shape_audit.json'
    assert sha(audit_path)==plan['independent_audit_sha256']
    audit=json.loads(audit_path.read_text());rows={r['saved_id']:r for r in audit['target_rows']};maps={r['saved_id']:r for r in audit['renamings']}
    modules=[];actions=[];endpoints=[];gates=[]
    for module in plan['modules']:
        p=ROOT/module['path'];assert sha(p)==module['source_sha256'];text=p.read_text()
        assert re.findall(r'^import (\S+)$',text,re.M)==module['imports']
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S))
        actual_ids=[];exports=[]
        for ns in re.findall(r'^namespace (\S+)$',text,re.M):
            match=re.fullmatch(re.escape(BASE)+r'\.SavedStep(\d+)Direct',ns);assert match
            sid=int(match.group(1));actual_ids.append(sid);row=rows[sid]
            block=text.split('namespace '+ns+'\n',1)[1].split('end '+ns+'\n',1)[0]
            assert int(first(r'^def savedLearnedId : Nat := (\d+)$',block))==sid
            assert ast.literal_eval(first(r'^def savedHintIds : List Nat := (\[[^\n]*\])$',block))==row['saved_hints']
            decls=re.findall(r'^def hint(\d+) : CNF\.Clause Nat := (\[[^\n]*\])$',block,re.M)
            assert [int(n)for n,_ in decls]==list(range(len(row['saved_hints'])))
            hints=[clause(s)for _,s in decls];assert [signed(c)for c in hints]==row['hint_clauses']
            assert first(r'^def savedHints : CNF Nat :=\n  (\[[^\n]*\])$',block)=='['+', '.join(f'hint{i:03d}'for i in range(len(hints)))+']'
            learned=clause(first(r'^def savedLearned : CNF\.Clause Nat := (\[[^\n]*\])$',block));assert signed(learned)==row['learned_clause']
            assert 'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned\n' in block
            assert ('theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=\n  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat') in block
            result={'saved_id':sid,'kind':module['kind'],'exact_literals_and_hint_order':True}
            if module['kind']=='direct':
                result.update(direct_inferences(block,hints,learned));suffixes=['saved_local_unsat','saved_clause_entailment']
            else:
                mapping=maps[sid];rep=mapping['representative'];repns=BASE+f'.SavedStep{rep}Direct'
                rename=block.split('def rename (v : Nat) : Nat :=\n',1)[1].split('\ntheorem localFormula_relabel',1)[0]
                pairs=[[int(a),int(b)]for a,b in re.findall(r'^  if v == (\d+) then (\d+) else$',rename,re.M)]
                assert pairs==mapping['renaming_zero_based']
                assert rename==''.join(f'  if v == {a} then {b} else\n'for a,b in pairs)+'  0\n'
                expected=(f'theorem localFormula_relabel :\n    CNF.relabel rename {repns}.localFormula = localFormula := by\n  rfl\n\ntheorem saved_local_unsat : CNF.Unsat localFormula := by\n  rw [← localFormula_relabel]\n  exact CNF.unsat_relabel rename {repns}.saved_local_unsat\n')
                assert expected in block
                f=dict(pairs);src=rows[rep]['hint_clauses']+[[-x]for x in rows[rep]['learned_clause']];dst=row['hint_clauses']+[[-x]for x in row['learned_clause']]
                assert [[(f[abs(x)-1]+1)*(1 if x>0 else -1)for x in c]for c in src]==dst
                result.update(representative=rep,exact_hint_then_units_formula_transport=True)
                suffixes=['localFormula_relabel','saved_local_unsat','saved_clause_entailment']
            assert re.findall(r'^#print axioms (\S+)$',block,re.M)==suffixes
            exports.extend(ns+'.'+s for s in suffixes);actions.append(result)
        assert actual_ids==module['saved_actions'] and exports==module['endpoints'];endpoints.extend(exports)
        modules.append({'module':module['module'],'source_sha256':sha(p),'source_bytes':p.stat().st_size,'actions':actual_ids,'endpoints':exports})
        if module['kind']=='direct':
            entries={}
            for stage in ['compile','replay','audit']:
                rp=ROOT/'logs'/module['module'].split('.')[-1]/(stage+'.json');r=json.loads(rp.read_text());lp=rp.with_suffix('.log')
                assert r['status']=='PASSED' and r['returncode']==0
                assert r['source_sha256']==sha(p) and r['object_sha256']==sha(p.with_suffix('.olean'))
                assert r['log_sha256']==sha(lp)
                assert r['import_closure']=={'P196.FoldedDFAMonitor.Native22Refutation.RupComposition':PINS}
                if stage!='replay':
                    assert set(r['axioms'])==set(exports)
                    assert all(set(v)<={'propext','Classical.choice','Quot.sound'}for v in r['axioms'].values())
                else:assert lp.read_text()=='replaying '+module['module']+'\n'
                entries[stage]={'receipt_sha256':sha(rp),'log_sha256':sha(lp),'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'import_closure':r['import_closure'],'seconds':r['seconds']}
            gates.append({'module':module['module'],'all_three_stages_same_source_and_object':True,'stages':entries})
    assert len(actions)==42 and len({r['saved_id']for r in actions})==42 and len(endpoints)==118
    dep_root=Path('/workspace/scratch/d4d60eb31d5b/action30101');rp=dep_root/'logs/dependency.json';lp=rp.with_suffix('.log');r=json.loads(rp.read_text())
    assert r['status']=='PASSED' and r['returncode']==0 and r['lean_sha256']==PINS['source_sha256'] and r['olean_sha256']==PINS['object_sha256'] and r['log_sha256']==sha(lp)
    assert lp.read_text()=='replaying P196.FoldedDFAMonitor.Native22Refutation.RupComposition\n'
    dep_roots=[dep_root/'lean',Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean'),ROOT/'lean']
    for d in dep_roots:assert sha(d/REL/'RupComposition.lean')==PINS['source_sha256'] and sha(d/REL/'RupComposition.olean')==PINS['object_sha256']
    driver=ROOT/'verify_bundle.py';body=driver.read_text()
    guards={
      'strict_warning_as_error':"'-DwarningAsError=true'" in body,
      'official_named_replay':"[str(CHECKER), '--verbose', module]" in body,
      'imported_endpoint_audit':"audit.write_text('import '+module" in body,
      'exact_endpoint_set':'assert set(result) == set(names)' in body,
      'allowed_axiom_subset':'set(values) <= ALLOWED' in body,
      'source_manifest_hash':"assert sha(source)==plan_map[module]['source_sha256']" in body,
      'source_unchanged':"assert sha(source) == source_sha" in body,
      'memory_and_time_ceiling':'args.memory_gib <= 8 and 1 <= args.timeout <= 1200' in body,
      'imports_unchanged':"assert custom_dependencies(source) == import_pins" in body,
      'replay_audit_same_object':"assert sha(object_path) == object_before" in body,
    };assert all(guards.values())
    report={'schema':'p196-independent-semantic-source-review-v1','status':'SOURCE_SEMANTICS_PASS_8_DIRECT_EVIDENCE_BOUND',
      'script_sha256':sha(Path(__file__)),'plan_sha256':sha(plan_path),'input_audit_sha256':sha(audit_path),
      'source_modules':modules,'actions':actions,'action_count':42,'direct_count':8,'transport_count':34,'endpoint_count':118,
      'direct_verification_bindings':gates,'inherited_dependency':{'pins':PINS,'matching_roots':[str(d)for d in dep_roots],'receipt':str(rp),'receipt_sha256':sha(rp),'log_sha256':sha(lp),'returncode':0,'seconds':r['seconds']},
      'verification_driver':{'path':str(driver),'sha256':sha(driver),'guards':guards,'earlier_missing_pre_post_guards':'Addressed by current driver patch; completed8 direct receipts independently show exact cross-stage object and import equality.'},
      'source_defects':[],
      'scope_findings':['Original42-action internal source bodies reviewed.22 external aliases excluded.','All42 formulas use actual savedHints followed by negUnits savedLearned.','8 direct actions have matching actual compile/replay/imported-audit evidence.34 transport sources are semantic-reviewed only; their failed grouped packaging is not accepted.','No new compiler, solver or replay was run by this reviewer.','No global compactCore entailment, complete native refutation, stronger DFA bound or P196 verdict follows.']}
    p=OUT/'semantic_source_review.json';p.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'path':str(p),'sha256':sha(p),'status':report['status'],'actions':42,'direct_evidence_bound':len(gates),'endpoints':118},indent=2))

if __name__=='__main__':main()
