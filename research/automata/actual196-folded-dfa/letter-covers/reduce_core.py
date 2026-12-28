"""Extract arithmetic paths used by a RUP refutation and rebuild their CNF."""
import argparse
import hashlib
import json
from pathlib import Path

import letter_cover


def root_clauses(proof):
    dependencies={}
    conclusion=None
    for line in Path(proof).read_text().splitlines():
        first,*fields=line.split()
        if fields[0]=='d':
            continue
        literals=list(map(int,fields))
        split=literals.index(0)
        hints=literals[split+1:-1]
        assert literals[-1]==0 and hints and min(hints)>0
        identifier=int(first)
        assert identifier not in dependencies
        dependencies[identifier]=hints
        if split==0:
            conclusion=identifier
    assert conclusion is not None
    used=set()
    todo=[conclusion]
    while todo:
        identifier=todo.pop()
        if identifier not in used:
            used.add(identifier)
            todo.extend(dependencies.get(identifier,()))
    return used-dependencies.keys()


def main(args):
    full,actual,_,canonical,_,arithmetic=letter_cover.setup(args)
    fold,ordinary,_,step=arithmetic
    source=Path(args.full_cnf).read_bytes()
    assert source==full.dimacs()
    prior=root_clauses(args.full_proof)
    paths=[full.witnesses[c] for c in sorted(prior&full.witnesses.keys())]
    assert paths
    out=Path(args.output)
    out.mkdir(exist_ok=True,parents=True)
    small=type(full)(full.base,args.mode,canonical,fold,ordinary,step)
    for t,words in paths:
        assert small.exclude_path(t,words,actual)
    (out/'paths.json').write_text(json.dumps(paths,indent=2)+'\n')
    data=small.dimacs()
    (out/'exhausted.cnf').write_bytes(data)
    print('source CNF',hashlib.sha256(source).hexdigest(),'inherited paths',len(full.witnesses))
    print('used',len(paths),'paths;',small.n,'vars;',len(small.cnf),'clauses;',
          hashlib.sha256(data).hexdigest())


if __name__=='__main__':
    p=argparse.ArgumentParser()
    letter_cover.common(p)
    for key in ('full_cnf','full_proof','output'):
        p.add_argument(key)
    p.add_argument('history',nargs='+')
    main(p.parse_args())
