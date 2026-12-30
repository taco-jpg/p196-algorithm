"""Choose tag names using witnessed cliques in the noninitial fibers."""
import argparse
import json
from pathlib import Path

import audit_budget
import budget_cover


def anchor(cover, cliques, base_key):
    data = json.loads(Path(cliques).read_text())[base_key]
    for clique in data['cliques']:
        state = clique['state']
        if state == 0:
            continue
        assert len(clique['prefixes']) == cover.minima[state]
        for slot, word in enumerate(clique['prefixes']):
            projection, labels = cover.at(word)
            assert projection == state
            cover.add(labels[slot])


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest='command', required=True)
    search = commands.add_parser('search')
    budget_cover.common(search)
    for key in ('native','cadical','output'):
        search.add_argument(key)
    for key in ('rounds','seed','seconds'):
        search.add_argument(key,type=int)
    search.add_argument('history',nargs='+')
    audit = commands.add_parser('audit')
    for key in ('library','parity','fibers','letters','colors','cliques','archive','work'):
        audit.add_argument(key)
    audit.add_argument('history',nargs='+')
    audit.add_argument('--native')
    audit.add_argument('--lean')
    args = parser.parse_args()
    if args.command == 'audit':
        audit_budget.audit(args,prepare=anchor)
    else:
        budget_cover.search(args,prepare=anchor)


if __name__ == '__main__':
    main()
