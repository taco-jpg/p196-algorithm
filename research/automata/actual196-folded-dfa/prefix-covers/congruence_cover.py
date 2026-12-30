"""Search quotient refinements by learning determinism on observed prefixes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time


def cover_type(parent_type):
    class CongruenceCover(parent_type):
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
            self.congruences=set()
            self.active={}
            for q,m in enumerate(self.minima):
                for j in range(m,self.widths[q]):
                    self.n+=1
                    self.active[q,j]=self.n
                    if j>m:
                        self.add(-self.n,self.active[q,j-1])
            self.at_most(tuple(self.active.values()),extra)
            start=self.active_slots(0)
            self.prefix={'':(0,start)}
            self.add(start[0])

        def at(self, word):
            if word not in self.prefix:
                q,_=self.at(word[:-1])
                r=self.base[q][ord(word[-1])-97]
                self.prefix[word]=(r,self.active_slots(r))
            return self.prefix[word]

        def require_congruence(self, left, right):
            assert left!=right and left[-1]==right[-1]
            assert left in self.prefix and right in self.prefix
            key=tuple(sorted((left,right)))
            assert key not in self.congruences
            self.congruences.add(key)
            q,before_left=self.at(left[:-1])
            r,before_right=self.at(right[:-1])
            a,after_left=self.at(left)
            b,after_right=self.at(right)
            assert q==r and a==b
            self.n+=1
            equal=self.n
            for i,j in zip(before_left,before_right,strict=True):
                self.add(-i,-j,equal)
            for i,j in zip(after_left,after_right,strict=True):
                self.add(-equal,-i,j)

        def inspect(self, selected, batch):
            tags={}
            for word,(_,variables) in self.prefix.items():
                tag,=(j for j,v in enumerate(variables) if v in selected)
                tags[word]=tag
            observations={}
            conflicts=[]
            for word,(r,_) in self.prefix.items():
                if not word:
                    continue
                prior=word[:-1]
                q,_=self.prefix[prior]
                a=ord(word[-1])-97
                key=(q,a,tags[prior])
                target=tags[word]
                if key in observations:
                    other,observed=observations[key]
                    if observed!=target:
                        conflicts.append((other,word))
                        if len(conflicts)>=batch:
                            break
                else:
                    observations[key]=(word,target)
            counts=[m+sum(self.active[q,j] in selected for j in range(m,self.widths[q]))
                    for q,m in enumerate(self.minima)]
            return conflicts,observations,counts,tags

        def complete(self, observations, counts, variant, canonical):
            offsets=[]
            n=0
            for width in counts:
                offsets.append(n)
                n+=width
            rows=[]
            for q,row in enumerate(self.base):
                for slot in range(counts[q]):
                    result=[]
                    for a,r in enumerate(row):
                        key=(q,a,slot)
                        if key in observations:
                            target=observations[key][1]
                        else:
                            target=0 if variant==0 else (17*q+5*a+3*slot+variant)%counts[r]
                        assert 0<=target<counts[r]
                        result.append(offsets[r]+target)
                    rows.append(result)
            return canonical(rows)[0]

    return CongruenceCover


def setup(args):
    for package in (args.library,args.parity,args.fibers,args.letters,args.budget):
        sys.path.insert(0,package)
    import letter_cover
    from audit_models import fold,ordinary,run,step
    from budget_cover import cover_type as budget_type
    from lift import canonical,rows
    from permutation_cover import PERMS,RESETS,PermutationCover
    parent_type=budget_type(letter_cover.cover_class(PermutationCover,PERMS,RESETS))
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
    for folder in args.history:
        for f in sorted(Path(folder).glob('*/*.json')):
            model=json.loads(f.read_text()).get('transition')
            if model is None:
                continue
            known.add(canonical(model)[0])
            proof=f.with_suffix('.quotient')
            if proof.is_file():
                for t,path in rows(proof.read_text()):
                    cover.exclude_path(t,path,actual)
    return cover,actual,known,canonical,rows,(fold,ordinary,run,step)



def replay_conflicts(cover, path):
    """Reconstruct every pre-round formula and apply its recorded obligations."""
    rounds=0
    with Path(path).open() as stream:
        for line in stream:
            event=json.loads(line)
            pairs=event['pairs']
            assert event['round']==rounds and event['status']=='MODEL' and pairs
            assert event['variables']==cover.n and event['clauses']==len(cover.cnf)
            assert event['cnf']==hashlib.sha256(cover.dimacs()).hexdigest()
            for left,right in pairs:
                cover.require_congruence(left,right)
            rounds+=1
    assert rounds
    return rounds


def search(args):
    cover,actual,known,canonical,rows,arithmetic=setup(args)
    import letter_cover
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    solver=str(Path(args.cadical).resolve())
    native=str(Path(args.native).resolve())
    events=out/'events.jsonl'
    tested=0
    def record(event):
        with events.open('a') as stream:
            stream.write(json.dumps(event,separators=(',',':'))+'\n')
    assert not events.exists()
    waiting=args.wait_for is not None
    print('base',len(cover.base),'minima',sum(cover.minima),'extra',args.extra,
          'inherited cuts',len(cover.cuts),flush=True)
    start=replay_conflicts(cover,args.replay_prefix) if args.replay_prefix else 0
    for i in range(start,start+args.rounds):
        data=cover.dimacs()
        cnf=out/'next.cnf'
        cnf.write_bytes(data)
        job=subprocess.run([solver,'-q','-t',str(args.seconds),'--seed='+str(args.seed+i),str(cnf)],
                           capture_output=True,text=True)
        status={0:'UNKNOWN',10:'MODEL',20:'UNSAT'}.get(job.returncode,'PROCESS_FAILURE')
        event=dict(round=i,variables=cover.n,clauses=len(cover.cnf),
                   cnf=hashlib.sha256(data).hexdigest(),status=status)
        print('round',i,'variables',cover.n,'clauses',len(cover.cnf),'cnf',event['cnf'],status,flush=True)
        if status!='MODEL':
            record(event)
            return
        values={int(x) for line in job.stdout.splitlines() if line.startswith('v ')
                for x in line[2:].split() if int(x)>0}
        conflicts,observations,counts,tags=cover.inspect(values,args.batch)
        if conflicts:
            for left,right in conflicts:
                cover.require_congruence(left,right)
            event['pairs']=conflicts
            record(event)
            print('learned congruences',len(conflicts),flush=True)
            continue
        if waiting:
            log=Path(args.wait_for[0])
            folder=Path(args.wait_for[1])
            while True:
                lines=log.read_text().splitlines() if log.exists() else []
                if lines and (lines[-1] in {'ROUND_LIMIT','EXACT_COMPLETION','INCOMPLETE'}
                              or lines[-1].split()[-1] in {'UNSAT','UNKNOWN','PROCESS_FAILURE'}):
                    if lines[-1] in {'EXACT_COMPLETION','INCOMPLETE'}:
                        raise RuntimeError('Earlier search has a pending candidate')
                    break
                time.sleep(1)
            for f in folder.glob('*.json'):
                known.add(canonical(json.loads(f.read_text())['transition'])[0])
            waiting=False
        for variant in range(args.variants):
            table=cover.complete(observations,counts,variant,canonical)
            if table not in known:
                break
        else:
            event['completion']='PREVIOUS_TABLES'
            record(event)
            print('PREVIOUS_TABLES',flush=True)
            return
        assert len(table)<=sum(cover.minima)+args.extra
        known.add(table)
        result=dict(transition=table,counts=counts,tags=list(tags.values()),variant=variant)
        stem=out/f'{i:03}'
        stem.with_suffix('.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        report=letter_cover.check_native(native,table)
        stem.with_suffix('.quotient').write_text(report)
        head,*paths=report.splitlines()
        print('states',len(table),head,flush=True)
        event['completion']='NATIVE'
        record(event)
        if paths[0] in {'EXACT_COMPLETION','INCOMPLETE'}:
            print(paths[0],flush=True)
            return
        learned=0
        for t,path in rows(report):
            letter_cover.verify_path(table,actual,t,path,arithmetic)
            learned+=cover.exclude_path(t,path,actual)
        assert learned
        tested+=1
        print('paths',len(paths),'new cuts',learned,flush=True)
        if tested==args.models:
            print('MODEL_LIMIT',flush=True)
            return
    print('ROUND_LIMIT',flush=True)


def common(parser):
    for key in ('library','parity','fibers','letters','budget','parent','cliques','base_key'):
        parser.add_argument(key)
    parser.add_argument('extra',type=int)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    common(p)
    for key in ('native','cadical','output'):
        p.add_argument(key)
    for key in ('rounds','seconds','seed','batch','models','variants'):
        p.add_argument(key,type=int)
    p.add_argument('history',nargs='+')
    p.add_argument('--replay-prefix')
    p.add_argument('--wait-for',nargs=2,metavar=('LOG','MODELS'))
    search(p.parse_args())
