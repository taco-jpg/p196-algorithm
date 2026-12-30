"""Rebuild the recorded prefix-only formulas and check all learned obligations."""
import argparse
import hashlib
from pathlib import Path

from congruence_cover import common, replay_conflicts, setup


def audit(args):
    cover,_,_,_,_,_=setup(args)
    path=Path(args.events)
    assert replay_conflicts(cover,path)==112
    assert len(cover.base)==49 and sum(cover.minima)==62 and args.extra==4
    assert len(cover.cuts)==2205 and len(cover.congruences)==14336
    digest=hashlib.sha256(cover.dimacs()).hexdigest()
    assert digest==args.next_cnf
    print('PASS: 112 rounds, 14336 congruences; next DIMACS',digest,flush=True)
    print('Recorded outcome: ROUND_LIMIT; no completed table in these rounds.',flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    common(p)
    p.add_argument('events')
    p.add_argument('next_cnf')
    p.add_argument('history',nargs='+')
    audit(p.parse_args())
