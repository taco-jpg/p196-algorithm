"""Next-epoch input/loading adapters. No search or proof generation."""
from pathlib import Path
import gzip,hashlib,os,shutil
def sha256(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as src:
        while data:=src.read(1048576): h.update(data)
    return h.hexdigest()
def stage_additions(rup_path,rup_sha,rup_count,necessary_path,necessary_sha,
                    necessary_count,target,variables,parse):
    """The compatibility filename may hold two explicitly distinct components.
    Necessary clauses are NOT labelled RUP-validated. Original RUP input stays intact.
    """
    rup_path,necessary_path,target=map(Path,(rup_path,necessary_path,target))
    assert sha256(rup_path)==rup_sha and sha256(necessary_path)==necessary_sha
    assert not target.exists()
    assert rup_count>=0 and necessary_count>=0 and variables>0
    with rup_path.open('rb') as src:
        src.seek(0,os.SEEK_END)
        if src.tell():
            src.seek(-1,os.SEEK_END)
            assert src.read(1)==b'\n'
        else: assert rup_count==0
    lines=necessary_path.read_bytes().splitlines(keepends=True)
    headers=[x.strip().split() for x in lines if x.lstrip().startswith(b'p')]
    assert headers==[[b'p',b'cnf',str(variables).encode(),str(necessary_count).encode()]]
    clauses=[]
    for line in lines:
        s=line.strip()
        if not s or s.startswith((b'c',b'p')): continue
        parse(line,variables)
        assert line.endswith(b'\n')
        clauses.append(line)
    assert len(clauses)==necessary_count
    with target.open('xb') as out,rup_path.open('rb') as src:
        shutil.copyfileobj(src,out,1048576)
        for line in clauses: out.write(line)
        out.flush();os.fsync(out.fileno())
    return {'checked_rup_additions':rup_count,'checked_rup_sha256':rup_sha,
        'separate_necessary_clauses':necessary_count,'necessary_cnf_sha256':necessary_sha,
        'combined_additions':rup_count+necessary_count,'combined_input_sha256':sha256(target),
        'scope':'Checked RUP additions plus separately justified necessary clauses; the latter have no RUP claim.'}
def load_base(solver,path,expected_count,variables,parse):
    """Parse the complete pinned base even after an actual add_clause conflict.
    Calls no solve/propagate/search API. The returned conflict is computational only.
    """
    parsed=submitted=0
    conflict=conflict_hash=conflict_literals=None
    headers=[]
    with gzip.open(path,'rb') as src:
        for line in src:
            s=line.strip()
            if not s or s.startswith(b'c'): continue
            if s.startswith(b'p'):
                headers.append(s.split());continue
            clause=parse(line,variables);parsed+=1
            if conflict is None:
                submitted+=1
                answer=solver.add_clause(clause,no_return=False)
                assert type(answer) is bool
                if answer is False:
                    conflict=parsed;conflict_hash=hashlib.sha256(line).hexdigest()
                    conflict_literals=clause
    assert headers==[[b'p',b'cnf',str(variables).encode(),str(expected_count).encode()]]
    assert parsed==expected_count
    n=solver.nof_vars()
    assert 0<=n<=variables
    if conflict is None: assert n==variables
    return {'parsed_clause_records':parsed,'submitted_clause_records':submitted,
        'first_root_conflict_clause':conflict,'root_conflict_line_sha256':conflict_hash,
        'root_conflict_literals':conflict_literals,'root_conflict':conflict is not None,
        'native_variables_after_load':n,'solve_calls':0,'answer_source':'add_clause_boolean',
        'status':'ROOT_CONFLICT_COMPUTATIONAL_ONLY' if conflict is not None else 'LOADED'}
