"""Two further attempts on the 17 unresolved cases of the 49-prefix search."""
import argparse
import json
from pathlib import Path

from frontier import roots, next_layer, generate, verify_layer, discover, fold, step, HERE


def pending():
    layer=list(roots())
    for file in ('next-state.json','further.json','third.json','fourth.json'):
        branches=next_layer(layer)
        data=json.loads((HERE/file).read_text())['trees']
        assert set(branches)==set(data)
        layer=[(k,data[k],b,e) for k,(b,e) in branches.items()]
    return {k:(b,e) for k,tree,b,e in layer if tree is None}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',type=Path)
    parser.add_argument('--shared')
    args=parser.parse_args()
    branches=pending()
    assert len(branches)==17
    seeds=[]
    n=196
    for _ in range(191):
        seeds.append(fold(n))
        n=step(n)
    if args.shared:
        discover.initialize(args.shared)
        short=generate(branches,2400,5)
        discover.walk.cache_clear()
        discover.last_time=190
        discover.active.extend(json.loads((HERE/'extra.json').read_text()))
        long=generate(branches,1250,3)
        args.file.write_text(json.dumps([short,long],separators=(',',':'))+'\n')
    unresolved=set(branches)
    attempts=json.loads(args.file.read_text())
    for last,data in zip((95,190),attempts,strict=True):
        assert set(branches)==set(data['trees'])
        layer=[(k,data['trees'][k],b,e) for k,(b,e) in branches.items()]
        verify_layer(layer,data,49,seeds,last)
        unresolved.intersection_update(k for k,tree,b,e in layer if tree is None)
    print('remaining',len(unresolved),sorted(unresolved))
