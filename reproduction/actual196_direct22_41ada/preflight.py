"""Prepare the distinct22-state packet without a P196 search."""
import argparse, ast, hashlib, importlib.util, inspect, json, sys, types
from pathlib import Path
def sha(raw): return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);a=p.parse_args()
    package=Path(__file__).resolve().parent
    raw=(package/'manifest.json').read_bytes();m=json.loads(raw)
    require(str(a.root)==m['required_workspace_root'] and m['status']=='PREPARATION_ONLY' and m['states']==22,'Wrong preparation')
    original=a.root/'dfa196_search/run_actual196_direct_closure.py'
    require(sha(original.read_bytes())==m['parent_driver_sha256'],'Parent driver differs')
    old_binding=json.loads((a.root/'dfa196_search/direct_closure_binding.json').read_text())
    for row in m['files']:
        data=(package/'source'/row['path']).read_bytes()
        require(len(data)==row['bytes'] and sha(data)==row['sha256'],'Source pin differs')
        target=a.root/row['path'];target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as f: f.write(data)
        if target.suffix=='.py': compile(data,str(target),'exec')
    sys.path.insert(0,str(a.root/'dfa196_search'))
    sys.path.insert(0,str(a.root/'dfa196_search/runtime'))
    import native_proof_capture as capture
    import prefix_exclusion_direct22 as prefix
    prefix.check_binding()
    for name in ('samples','cache','recovery_receipt'):
        require(prefix.BINDING[name]==old_binding[name],'Inherited input changed')
    require('four_case_gate' not in prefix.BINDING and prefix.BINDING['four_case_constraints'] is False and prefix.BINDING['state_specific_cuts']==[],'A21-state cut survived')
    source=a.root/'dfa196_search/run_actual196_direct22.py'
    spec=importlib.util.spec_from_file_location('direct22_preparation_driver',source)
    driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver)
    pins=driver.source_manifest()
    old,new=ast.parse(original.read_text()),ast.parse(source.read_text())
    funcs=lambda tree:{n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
    of,nf=funcs(old),funcs(new)
    for name in ('add_global_safety','source_manifest','load_pinned'):
        require(ast.dump(of[name],include_attributes=False)==ast.dump(nf[name],include_attributes=False),'Protected function changed: '+name)
    require(not any(isinstance(n,ast.Name) and n.id in ('four_case_adapter','four_gate') for n in ast.walk(new)),'A21-only adapter is active')
    calls=[n for n in ast.walk(new) if isinstance(n,ast.Call)]
    for name in ('safety_counterexample','closure_counterexample','exact_check','solve'):
        require(sum(isinstance(n.func,ast.Attribute) and n.func.attr==name for n in calls)==1,'Checker/solve site count differs: '+name)
    require(1+22**3*(458+872+205)+22**2*46==m['full_closure_clauses']==16366945,'Closure count differs')
    from pysat.solvers import Solver, Cadical195
    api=dict(get_proof=inspect.getsource(Cadical195.get_proof), delete=inspect.getsource(Cadical195.delete))
    print(json.dumps(dict(pinned_native_proof_api=api)), flush=True)
    (a.root/'direct22_proof_api.json').write_text(json.dumps(api,indent=2)+'\n')
    controls=[]
    for label,clauses,expected in (('unsat',[[1,2],[-1,2],[1,-2],[-1,-2]],False),('sat',[[1]],True)):
        folder=a.root/'direct22_logging_controls'/label;folder.mkdir(parents=True)
        fake=types.SimpleNamespace(Solver=Solver)
        def construct(states,seed,solver_name):
            require(states==22 and seed==196,'Factory forwarding differs')
            return types.SimpleNamespace(solver=fake.Solver(name=solver_name))
        fake.Learner=construct
        learner=capture.new_learner(fake,22,196,'cadical195')
        require(fake.Solver is Solver,'Factory not restored')
        for clause in clauses: learner.solver.add_clause(clause)
        answer=learner.solver.solve();require(answer is expected,'Toy proof control result differs')
        model=learner.solver.get_model() if answer else None
        proof=capture.seal_native_proof(learner.solver,folder,sha(b'proof-control-config'),sha(json.dumps(clauses).encode()),answer)
        require(proof['bytes']>0 if not answer else bool(model and 1 in model),'Proof/model capture failed')
        decoded_proof=Solver._proof_bin2text(bytearray((folder/'native_proof.bin').read_bytes()))
        require(answer or '0' in decoded_proof,'UNSAT toy proof lacks the empty clause')
        controls.append(dict(name=label,satisfiable=answer,proof=proof,model_saved_before_close=bool(model),empty_clause_recorded=('0' in decoded_proof)))
    result=dict(status='PASS_DIRECT22_PREPARATION',manifest_sha256=sha(raw),source_sha256=m['files'],states=22,inherited_refinements=6805,inherited_inputs_unchanged=True,four_case_constraints=False,full_closure_clauses=16366945,source_groups=len(pins),protected_function_AST_equal=True,native_logging_controls=controls,p196_native_queries=0,lean_started=False,p196_status='UNRESOLVED')
    (a.root/'direct22_preparation_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],states=22,source_groups=len(pins),p196_native_queries=0,logging_controls=2)))
if __name__=='__main__':main()
