"""Check a path obstruction even when every base edge has independent tag maps."""
import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

import color_cover


def independent_type(parent_type, tags):
    class IndependentCover(parent_type):
        def __init__(self, table, canonical, fold, ordinary, step):
            self.base=canonical(table)[0]
            self.arithmetic=fold,ordinary,step
            self.tag_count=tags
            self.maps=tuple(product(range(tags),repeat=tags))
            self.n=len(self.base)*19*len(self.maps)
            self.cnf=[]
            self.prefix={'':(0,self.one_hot(tags))}
            self.add(self.prefix[''][1][0])
            self.cuts=set()
            self.witnesses={}
            self.separation={}
            for q in range(len(self.base)):
                for x in range(19):
                    self.exactly_one(self.edge(q,x))

        def edge(self, q, x):
            first=(q*19+x)*len(self.maps)+1
            return tuple(range(first,first+len(self.maps)))

        def at(self, word):
            if word not in self.prefix:
                q,before=self.at(word[:-1])
                x=ord(word[-1])-97
                after=self.one_hot(self.tag_count)
                for tag_map,choice in zip(self.maps,self.edge(q,x)):
                    for j,k in enumerate(tag_map):
                        self.add(-before[j],-choice,after[k])
                self.prefix[word]=(self.base[q][x],after)
            return self.prefix[word]

    return IndependentCover


def extract(args):
    cover,actual,_,canonical,_,arithmetic=color_cover.setup(args)
    from reduce_core import root_clauses
    original=Path(args.colored_cnf).read_bytes()
    assert original==cover.dimacs()
    used=root_clauses(args.colored_proof)
    selected=[cover.witnesses[i] for i in sorted(used&cover.witnesses.keys())]
    assert selected
    print('colored clauses',len(cover.cnf),'active arithmetic paths',len(selected),flush=True)
    return selected,cover,actual,canonical,arithmetic


def formula(args):
    cover,actual,_,canonical,_,arithmetic=color_cover.setup(args)
    from letter_cover import cover_class
    from permutation_cover import PERMS,RESETS,PermutationCover
    fold,ordinary,_,step=arithmetic
    parent=cover_class(PermutationCover,PERMS,RESETS)
    result=independent_type(parent,args.tags)(cover.base,canonical,fold,ordinary,step)
    samples=json.loads(Path(args.paths).read_text())
    # Explicitly bind every path to a previously checked archived constraint.
    known={(t,tuple(words)) for t,words in cover.witnesses.values()}
    for t,words in samples:
        assert (t,tuple(words)) in known
        assert result.exclude_path(t,words,actual)
    return result.dimacs()


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    color_cover.common(parser)
    for key in ('colored_cnf','colored_proof','output','cadical'):
        parser.add_argument(key)
    parser.add_argument('history',nargs='+')
    parser.add_argument('--allow-uniform',action='store_true')
    args=parser.parse_args()
    selected,*_=extract(args)
    out=Path(args.output)
    out.mkdir(exist_ok=True,parents=True)
    paths=out/'paths.json'
    paths.write_text(json.dumps(selected,indent=2)+'\n')
    args.paths=str(paths)
    data=formula(args)
    cnf=out/'next.cnf'
    cnf.write_bytes(data)
    proc=subprocess.run([args.cadical,'-q','-t','20','--seed=16600',str(cnf)],
                        capture_output=True,text=True)
    status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(proc.returncode,'PROCESS_FAILURE')
    print('independent edge maps',status,'CNF',hashlib.sha256(data).hexdigest(),flush=True)
