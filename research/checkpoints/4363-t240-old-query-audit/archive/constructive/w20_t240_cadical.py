"""Alternate stock backend for the exact saved T240 P196 formula.

No new mathematical coverage: built-in Z3 bit-blasting, bundled CaDiCaL,
then original arithmetic and full finite pairword checks for any SAT model.
"""
import argparse,hashlib,json,re,subprocess,sys,time
from pathlib import Path
import z3

SOURCE=Path('/workspace/scratch/e912646a08eb/p196-algorithm/calculation/renewal_synthesis_20261221/resume_certificate')
sys.path.insert(0,str(SOURCE))
from moving_scalar_seam import check_local,check_rooted_model

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--input',required=True)
    ap.add_argument('--receipt',required=True)
    ap.add_argument('--seconds',type=int,default=300)
    ap.add_argument('--out',required=True)
    ap.add_argument('--reuse-solution',action='store_true')
    a=ap.parse_args()
    inp=Path(a.input);out=Path(a.out)
    data=json.loads(Path(a.receipt).read_text())
    assert data['formula_sha256']==hashlib.sha256(inp.read_bytes()).hexdigest()
    exprs=z3.parse_smt2_file(str(inp))
    goal=z3.Goal();goal.add(exprs)
    start=time.monotonic()
    transformed=z3.Then('simplify','bit-blast','tseitin-cnf')(goal)
    assert len(transformed)==1
    cnf=transformed[0]
    dimacs=cnf.dimacs()
    cnfpath=out.with_suffix('.cnf')
    if a.reuse_solution:
        assert cnfpath.read_text()==dimacs
    else:
        cnfpath.write_text(dimacs)
    logpath=out.with_suffix('.log')
    solutionpath=out.with_suffix('.solution')
    cmd=['/workspace/scratch/e912646a08eb/lean-4.19.0-linux/bin/cadical','-t',str(a.seconds),'-w',str(solutionpath),str(cnfpath)]
    built=time.monotonic()
    print(json.dumps({'stage':'stock-cnf-built','seconds':built-start,'dimacs_header':next(x for x in dimacs.splitlines() if x.startswith('p '))}),flush=True)
    if a.reuse_solution:
        solution_text=solutionpath.read_text()
        status_code=10 if 's SATISFIABLE' in solution_text else 20 if 's UNSATISFIABLE' in solution_text else 0
    else:
        with logpath.open('w') as stream:
            run=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT,timeout=a.seconds+60)
        status_code=run.returncode
    elapsed=time.monotonic()-built
    result={k:v for k,v in data.items() if k not in ('seconds','reason','status')}
    result.update(backend='bundled CaDiCaL',same_predicate_as=str(Path(a.receipt).name),
                  input_smt_sha256=hashlib.sha256(inp.read_bytes()).hexdigest(),
                  cnf_sha256=hashlib.sha256(dimacs.encode()).hexdigest(),
                  build_seconds=built-start,seconds=elapsed,timeout_seconds=a.seconds,
                  exit_code=status_code,command=cmd,reused_existing_solution=a.reuse_solution)
    if status_code==10:
        result['status']='sat'
        assignments={abs(int(v)):int(v)>0 for line in solutionpath.read_text().splitlines()
                     if line.startswith('v ') for v in line[2:].split() if v!='0'}
        atom_names={int(m.group(1)):m.group(2) for line in dimacs.splitlines()
                    if (m:=re.fullmatch(r'c (\d+) (.+)',line))}
        atoms={};seen=set();todo=list(cnf)
        while todo:
            term=todo.pop()
            if term.get_id() in seen:continue
            seen.add(term.get_id())
            if z3.is_const(term) and z3.is_bool(term) and term.decl().kind()==z3.Z3_OP_UNINTERPRETED:
                atoms[str(term.decl().name())]=term
            else:
                todo.extend(term.children())
        model=z3.Model()
        for i,name in atom_names.items():
            if i in assignments:model.update_value(atoms[name],z3.BoolVal(assignments[i]))
        original=cnf.convert_model(model)
        assert all(z3.is_true(z3.simplify(original.eval(e,model_completion=True))) for e in exprs)
        result['original_smt_model_checked']=True
        T,K=result['period'],result['width']
        result['junction']=[[original.eval(z3.BitVec(f'x_{t}_{i}',5)).as_long() for i in range(K)] for t in range(T)]
        result['low_carries']=[[int(z3.is_true(original.eval(z3.Bool(f'c_{t}_{i}')))) for i in range(K+1)] for t in range(T)]
        result['high_carries']=[[int(z3.is_true(original.eval(z3.Bool(f'h_{t}_{i}')))) for i in range(K+1)] for t in range(T)]
        result['local_verified']=check_local(result)
        fixture=json.loads((SOURCE/'w20_scalar_fixture.json').read_text())
        result['rooted_arithmetic_checks']=check_rooted_model(result,fixture)
    elif status_code==20:
        result['status']='unsat'
        result['proof_status']='solver report only; not Lean-certified'
    else:
        result['status']='unknown'
        result['reason']='backend ended without SAT/UNSAT decision; inspect log'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('junction','low_carries','high_carries')}),flush=True)

if __name__=='__main__':main()
