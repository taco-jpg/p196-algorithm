"""Search variable-size fibers subject to a total state budget."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def cover_type(parent_type):
    class BudgetCover(parent_type):
        def __init__(self, table, retained_minima, extra, canonical, fold, ordinary, step):
            self.base=canonical(table)[0]
            self.arithmetic=fold,ordinary,step
            self.minima=retained_minima
            self.widths=tuple(m+extra for m in self.minima)
            self.n=0
            self.cnf=[]
            self.cuts=set()
            self.witnesses={}
            self.separation={}
            self.active={}
            for q,minimum in enumerate(self.minima):
                for slot in range(minimum,self.widths[q]):
                    self.n+=1
                    self.active[q,slot]=self.n
                    if slot>minimum:
                        self.add(-self.n,self.active[q,slot-1])
            self.at_most(tuple(self.active.values()),extra)
            self.rows={}
            for q,row in enumerate(self.base):
                for column,destination in enumerate(row):
                    for j in range(self.widths[q]):
                        source_active=self.active.get((q,j))
                        outputs=self.one_hot(self.widths[destination])
                        self.rows[q,column,j]=outputs
                        for k,flag in enumerate(outputs):
                            target_active=self.active.get((destination,k))
                            if target_active is not None:
                                if source_active is None:
                                    self.add(-flag,target_active)
                                elif source_active!=target_active:
                                    self.add(-source_active,-flag,target_active)
            start=self.active_slots(0)
            self.prefix={'':(0,start)}
            self.add(start[0])

        def at_most(self, flags, limit):
            previous=[]
            for flag in flags:
                current=[]
                for j in range(min(len(previous)+1,limit+1)):
                    self.n+=1
                    count=self.n
                    current.append(count)
                    if j<len(previous):
                        self.add(-previous[j],count)
                    if j==0:
                        self.add(-flag,count)
                    else:
                        self.add(-flag,-previous[j-1],count)
                previous=current
            if len(previous)>limit:
                self.add(-previous[-1])

        def active_slots(self, q):
            variables=self.one_hot(self.widths[q])
            for slot,flag in enumerate(variables):
                active=self.active.get((q,slot))
                if active is not None:
                    self.add(-flag,active)
            return variables

        def at(self, word):
            if word not in self.prefix:
                q,before=self.at(word[:-1])
                x=ord(word[-1])-97
                target=self.base[q][x]
                after=self.active_slots(target)
                for j,flag in enumerate(before):
                    for selected,answer in zip(self.rows[q,x,j],after):
                        self.add(-flag,-selected,answer)
                self.prefix[word]=(target,after)
            return self.prefix[word]

        def assign(self, choices, canonical):
            assert len(choices)==len(self.rows)
            mapping=dict(zip(self.rows,choices,strict=True))
            offsets=[]
            n=0
            for w in self.widths:
                offsets.append(n)
                n+=w
            rows=[]
            for q,row in enumerate(self.base):
                for j in range(self.widths[q]):
                    rows.append([offsets[r]+mapping[q,x,j] for x,r in enumerate(row)])
            return canonical(rows)[0]

        def exclude_assignment(self, choices):
            self.add(*(-row[k] for row,k in zip(self.rows.values(),choices,strict=True)))

    return BudgetCover


def setup(args):
    for package in (args.library,args.parity,args.fibers,args.letters):
        sys.path.insert(0,package)
    import letter_cover
    from audit_models import fold,ordinary,run,step
    from lift import canonical,rows
    from permutation_cover import PERMS,RESETS,PermutationCover
    parent_type=letter_cover.cover_class(PermutationCover,PERMS,RESETS)
    table=canonical(json.loads(Path(args.parent).read_text())['transition'])[0]
    minima=[1]*len(table)
    bound=json.loads(Path(args.cliques).read_text())[args.base_key]
    assert bound['base_states']==len(table)
    for row in bound['cliques']:
        q=row['state']
        assert minima[q]==1 and len(row['prefixes'])>=2
        minima[q]=len(row['prefixes'])
    assert sum(minima)==bound['bound']
    cover=cover_type(parent_type)(table,minima,args.extra,canonical,fold,ordinary,step)
    actual=[]
    integer=196
    for _ in range(126):
        actual.append(fold(integer))
        integer=step(integer)
    known=set()
    for root in args.history:
        for p in sorted(Path(root).glob('*/*.json')):
            model=json.loads(p.read_text()).get('transition')
            if model is None:
                continue
            known.add(canonical(model)[0])
            proof=p.with_suffix('.quotient')
            if proof.is_file():
                for t,words in rows(proof.read_text()):
                    cover.exclude_path(t,words,actual)
    return cover,actual,known,canonical,rows,(fold,ordinary,run,step)


def search(args, prepare=None):
    cover,actual,known,canonical,rows,arithmetic=setup(args)
    if prepare is not None:
        prepare(cover,args.cliques,args.base_key)
    import letter_cover
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    native=str(Path(args.native).resolve())
    solver=str(Path(args.cadical).resolve())
    print('base',len(cover.base),'minima',sum(cover.minima),'extra',args.extra,
          'inherited cuts',len(cover.cuts),flush=True)
    for i in range(args.rounds):
        data=cover.dimacs()
        cnf=out/'next.cnf'
        cnf.write_bytes(data)
        job=subprocess.run([solver,'-q','-t',str(args.seconds),'--seed='+str(args.seed+i),str(cnf)],
                           capture_output=True,text=True)
        status={0:'UNKNOWN',10:'MODEL',20:'UNSAT'}.get(job.returncode,'PROCESS_FAILURE')
        print('round',i,'variables',cover.n,'clauses',len(cover.cnf),'cnf',
              hashlib.sha256(data).hexdigest(),status,flush=True)
        if status!='MODEL':
            return
        selected={int(x) for line in job.stdout.splitlines() if line.startswith('v ')
                  for x in line[2:].split() if int(x)>0}
        choices=[]
        for outputs in cover.rows.values():
            k,=(j for j,v in enumerate(outputs) if v in selected)
            choices.append(k)
        cover.exclude_assignment(choices)
        table=cover.assign(choices,canonical)
        assert len(table)<=sum(cover.minima)+args.extra
        stem=out/f'{i:03}'
        result={'choice':choices}
        if table in known:
            stem.with_suffix('.skip').write_text(json.dumps(result,separators=(',',':'))+'\n')
            print('previous table skipped',flush=True)
            continue
        known.add(table)
        result['transition']=table
        stem.with_suffix('.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        report=letter_cover.check_native(native,table)
        stem.with_suffix('.quotient').write_text(report)
        head,*paths=report.splitlines()
        print('states',len(table),head,flush=True)
        if paths[0] in {'EXACT_COMPLETION','INCOMPLETE'}:
            print(paths[0],flush=True)
            return
        added=0
        for t,path in rows(report):
            letter_cover.verify_path(table,actual,t,path,arithmetic)
            added+=cover.exclude_path(t,path,actual)
        assert added
        print('paths',len(paths),'new cuts',added,flush=True)
    print('ROUND_LIMIT',flush=True)


def common(parser):
    for key in ('library','parity','fibers','letters','parent','cliques','base_key'):
        parser.add_argument(key)
    parser.add_argument('extra',type=int,choices=range(10))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    common(p)
    for key in ('native','cadical','output'):
        p.add_argument(key)
    for key in ('rounds','seed','seconds'):
        p.add_argument(key,type=int)
    p.add_argument('history',nargs='+')
    search(p.parse_args())
