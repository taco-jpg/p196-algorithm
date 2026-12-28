"""Synthesize folded-DFA covers with a learned binary coloring of the base states."""
import argparse
import hashlib
from itertools import permutations,product
import json
from pathlib import Path
import subprocess
import sys



def cover_type(parent_type, tag_count, mode, allow_uniform):
    class ColorCover(parent_type):
        def __init__(self, table, canonical, fold, ordinary, step):
            self.base=canonical(table)[0]
            self.arithmetic=fold,ordinary,step
            self.tag_count=tag_count
            self.maps=tuple(permutations(range(tag_count)) if mode=='permutation'
                            else product(range(tag_count),repeat=tag_count))
            self.edge_count=38*len(self.maps)
            self.color=tuple(range(self.edge_count+1,self.edge_count+len(self.base)+1))
            self.n=self.edge_count+len(self.base)
            self.cnf=[]
            self.prefix={'':(0,self.one_hot(tag_count))}
            self.add(self.prefix[''][1][0])
            self.cuts=set()
            self.witnesses={}
            self.separation={}
            self.add(-self.color[0])
            if not allow_uniform:
                self.add(*self.color[1:])
            for x in range(19):
                for color in range(2):
                    self.exactly_one(self.edge(color,x))
            if not allow_uniform:
                self.add(*(self.different(self.edge(0,x),self.edge(1,x)) for x in range(19)))

        def edge(self, color, x):
            first=(19*color+x)*len(self.maps)+1
            return tuple(range(first,first+len(self.maps)))

        def at(self, word):
            if word not in self.prefix:
                q,before=self.at(word[:-1])
                x=ord(word[-1])-97
                after=self.one_hot(self.tag_count)
                for color,active in enumerate((-self.color[q],self.color[q])):
                    for tag_map,choice in zip(self.maps,self.edge(color,x)):
                        for j,k in enumerate(tag_map):
                            self.add(-active,-before[j],-choice,after[k])
                self.prefix[word]=(self.base[q][x],after)
            return self.prefix[word]

        def lift(self, colors, choices, canonical):
            rows=[[self.tag_count*r + self.maps[choices[19*colors[q]+x]][tag]
                   for x,r in enumerate(row)]
                  for q,row in enumerate(self.base) for tag in range(self.tag_count)]
            return canonical(rows)[0]

        def exclude_assignment(self, colors, choices):
            self.add(*(var if color==0 else -var for var,color in zip(self.color,colors)),
                     *(-self.edge(color,x)[choices[19*color+x]]
                       for color in range(2) for x in range(19)))

    return ColorCover


def setup(args):
    for p in (args.library,args.parity,args.fibers,args.letters):
        sys.path.insert(0,p)
    import letter_cover
    from audit_models import fold,ordinary,run,step
    from lift import canonical,rows
    from permutation_cover import PERMS,RESETS,PermutationCover
    H=letter_cover.cover_class(PermutationCover,PERMS,RESETS)
    T=cover_type(H,args.tags,args.mode,getattr(args,'allow_uniform',False))
    source=json.loads(Path(args.parent).read_text())['transition']
    cover=T(source,canonical,fold,ordinary,step)
    actual=[]
    n=196
    for _ in range(126):
        actual.append(fold(n))
        n=step(n)
    known=set()
    for root in args.history:
        for f in sorted(Path(root).glob('*/*.json')):
            table=json.loads(f.read_text()).get('transition')
            if table is None:
                continue
            known.add(canonical(table)[0])
            proof=f.with_suffix('.quotient')
            if proof.is_file():
                for t,path in rows(proof.read_text()):
                    cover.exclude_path(t,path,actual)
    return cover,actual,known,canonical,rows,(fold,ordinary,run,step)


def search(args):
    cover,actual,known,canonical,rows,arithmetic=setup(args)
    import letter_cover
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    native=str(Path(args.native).resolve())
    solver=str(Path(args.cadical).resolve())
    print('base states',len(cover.base),'tags',args.tags,'mode',args.mode,
          'inherited cuts',len(cover.cuts),flush=True)
    for i in range(args.rounds):
        data=cover.dimacs()
        formula=out/'next.cnf'
        formula.write_bytes(data)
        proc=subprocess.run([solver,'-q','-t',str(args.seconds),'--seed='+str(args.seed+i),str(formula)],
                            capture_output=True,text=True)
        status={0:'UNKNOWN',10:'MODEL',20:'UNSAT'}.get(proc.returncode,'PROCESS_FAILURE')
        print('round',i,'variables',cover.n,'clauses',len(cover.cnf),'cnf',
              hashlib.sha256(data).hexdigest(),status,flush=True)
        if status!='MODEL':
            return
        selected={int(x) for line in proc.stdout.splitlines() if line.startswith('v ')
                  for x in line[2:].split() if int(x)>0}
        colors=[int(x in selected) for x in cover.color]
        choices=[]
        for color in range(2):
            for x in range(19):
                choice,=(j for j,var in enumerate(cover.edge(color,x)) if var in selected)
                choices.append(choice)
        cover.exclude_assignment(colors,choices)
        table=cover.lift(colors,choices,canonical)
        record={'color':colors,'choice':choices}
        stem=out/f'{i:03}'
        if table in known:
            stem.with_suffix('.skip').write_text(json.dumps(record,separators=(',',':'))+'\n')
            print('previous table skipped',flush=True)
            continue
        known.add(table)
        record['transition']=table
        stem.with_suffix('.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
        report=letter_cover.check_native(native,table)
        stem.with_suffix('.quotient').write_text(report)
        head,*paths=report.splitlines()
        print('states',len(table),head,flush=True)
        if paths[0] in {'EXACT_COMPLETION','INCOMPLETE'}:
            print(paths[0],flush=True)
            return
        cuts=0
        for t,path in rows(report):
            letter_cover.verify_path(table,actual,t,path,arithmetic)
            cuts+=cover.exclude_path(t,path,actual)
        assert cuts
        print('paths',len(paths),'new cuts',cuts,flush=True)
    print('ROUND_LIMIT',flush=True)


def common(parser):
    for key in ('library','parity','fibers','letters','parent'):
        parser.add_argument(key)
    parser.add_argument('tags',type=int,choices=[2,3])
    parser.add_argument('mode',choices=['permutation','function'])


if __name__=='__main__':
    p=argparse.ArgumentParser()
    common(p)
    for key in ('native','cadical','output'):
        p.add_argument(key)
    for key in ('rounds','seed','seconds'):
        p.add_argument(key,type=int)
    p.add_argument('history',nargs='+')
    p.add_argument('--allow-uniform',action='store_true')
    search(p.parse_args())
