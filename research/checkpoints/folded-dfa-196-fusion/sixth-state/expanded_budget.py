"""Require assigned slot labels and exclude additional proven prefix collisions."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'budget-covers'))
import audit_budget
import budget_cover


def prepare(cover,cliques,base_key):
    data=json.loads((HERE/'extended.json').read_text())['tables'][base_key]
    assert base_key=='k45p72/000' and data['cliques'][0]['prefixes']==['']
    slots={}
    for group in data['cliques']:
        state=group['state']
        assert len(group['prefixes'])==cover.minima[state]
        for j,p in enumerate(group['prefixes']):
            q,labels=cover.at(p)
            assert q==state
            cover.add(labels[j])
            slots[p]=q,j
    for pair in sorted(json.loads((HERE/'extended.json').read_text())['cuts']):
        p,v=pair.split(':')
        q,labels=cover.at(p)
        state,j=slots[v]
        assert q==state
        cover.add(-labels[j])


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    commands=parser.add_subparsers(dest='mode',required=True)
    search=commands.add_parser('search')
    budget_cover.common(search)
    for key in ('native','cadical','output'):
        search.add_argument(key)
    for key in ('rounds','seed','seconds'):
        search.add_argument(key,type=int)
    search.add_argument('history',nargs='+')
    audit=commands.add_parser('audit')
    for key in ('library','parity','fibers','letters','colors','cliques','archive','work'):
        audit.add_argument(key)
    audit.add_argument('history',nargs='+')
    audit.add_argument('--native')
    audit.add_argument('--lean')
    args=parser.parse_args()
    args.cliques=str(Path(args.cliques).resolve())
    summary=json.loads((HERE/'extended.json').read_text())['tables']
    for entry in summary.values():
        entry['cliques']=[g for g in entry['cliques'] if len(g['prefixes'])>1]
    Path(args.cliques).write_text(json.dumps(summary))
    if args.mode=='audit':
        audit_budget.audit(args,prepare=prepare)
    else:
        budget_cover.search(args,prepare=prepare)
