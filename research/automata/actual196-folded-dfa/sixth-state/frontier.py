"""Check every fresh-state extension by plain decimal arithmetic and exact case coverage."""
import argparse
from collections import Counter
import json
from pathlib import Path

import discover
from capacities import check
from guards import HERE, actual, fold, ordinary, step

trees = json.loads((HERE/'trees.json').read_text())
old_rows = json.loads((HERE/'rows.json').read_text())


def key(p,q):
    return p+':'+q


def traverse(tree,basis,equalities,path,branches):
    if isinstance(tree,list):
        return
    (p,children), = tree.items()
    assert p not in basis and path not in branches
    branches[path]=(basis+[p],equalities)
    for q,child in children.items():
        traverse(child,basis,equalities+((p,q),),path+'/'+q,branches)


def roots():
    for k,case in discover.plan.items():
        initial = (('m','pip'),) if k.startswith('fc') else ()
        for w,tree in trees[k].items():
            yield k+'/'+w,tree,case['basis']+[w],initial


def next_layer(layer):
    branches={}
    for path,tree,basis,equalities in layer:
        traverse(tree,basis,equalities,path+"|",branches)
    return branches


def generate(branches,cap=1150,depth=3):
    results={}
    edges={}
    def collect(tree,basis):
        if isinstance(tree,list):
            return
        (p,children), = tree.items()
        for q in basis:
            if q in children or q in old_rows.get(p,{}):
                continue
            index,ops=discover.direct(p,q)
            moves=''.join('F' if e==['F'] else 'L' if e==[p,q] else 'R' for e in ops)
            edges[key(p,q)]=str(index)+':'+moves
        for child in children.values():
            collect(child,basis)
    for label,(basis,equalities) in branches.items():
        if discover.walk.cache_info().currsize > 95000:
            discover.walk.cache_clear()
        tree=discover.solve_basis(basis,equalities,cap,depth)
        results[label]=tree
        if tree is not None:
            collect(tree,basis)
    return dict(trees=results,additional=edges)


def trace(leaf,equalities,seeds=actual,last=95):
    t,ops,*expected=leaf
    assert 0<=t<=last
    u=seeds[t]
    for op in ops:
        if op==['F']:
            u=fold(step(ordinary(u)))
        else:
            p,q=op
            assert (p,q) in equalities or (q,p) in equalities
            assert u.startswith(p)
            u=q+u[len(p):]
    n=str(step(ordinary(u)))
    assert n==n[::-1] and (not expected or expected==[n])


def verify_baseline():
    source=HERE.parents[3]/'lean/P196/Automata/Actual196/FoldedDFA/FortyFourStateLowerBound/LowerBound.lean'
    literal=source.read_text().split('def anchors : List P := ')[1].splitlines()[0]
    anchors=[''.join(chr(97+c) for c in row) for row in json.loads(literal)]
    assert len(anchors)==len(set(anchors))==41
    assert set(discover.plan)==set(trees)=={a+'_'+b for a in ('m','fc') for b in ('la','fk','l')}
    for k,case in discover.plan.items():
        assert case['basis']==anchors+['lap']+k.split('_')
        assert set(trees[k])==set(case['rows'])
        eqs=(('m','pip'),) if k.startswith('fc') else ()
        for p,row in case['rows'].items():
            assert p not in case['basis']
            assert set(row['options'])==set(case['basis'])-set(row['edges'])
            for q,code in row['edges'].items():
                check(p,q,code)
            if len(row['options'])==1:
                eqs+=((p,row['options'][0]),)
        def visit(node,env):
            if isinstance(node,list):
                trace(node,env)
                return
            (p,children),=node.items()
            assert set(children)==set(case['rows'][p]['options'])
            for q,child in children.items():
                visit(child,env+((p,q),))
        visit(case['tree'],eqs)


def verify_layer(layer,data,size,seeds=actual,last=95):
    counts=Counter()
    used=set()
    def visit(tree,basis,env):
        if isinstance(tree,list):
            counts['leaves']+=1
            trace(tree,env,seeds,last)
            return
        (p,children),=tree.items()
        assert p not in basis and set(children)<=set(basis)
        counts['nodes']+=1
        for q in basis:
            if q in children:
                visit(children[q],basis,env+((p,q),))
            elif q in old_rows.get(p,{}):
                check(p,q,old_rows[p][q])
            else:
                check(p,q,data['additional'][key(p,q)],seeds,last)
                used.add(key(p,q))
    for label,tree,basis,env in layer:
        assert len(basis)==len(set(basis))==size
        counts['extensions']+=1
        if tree is None:
            counts['open']+=1
            continue
        visit(tree,basis,env)
    assert used==set(data['additional'])
    print('basis',size,dict(counts),'extra single-pair traces',len(used),flush=True)
    return counts


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',type=Path,nargs='+')
    parser.add_argument('--shared')
    args=parser.parse_args()
    if args.shared:
        discover.initialize(args.shared)
    verify_baseline()
    layer=list(roots())
    counts=verify_layer(layer,dict(additional={}),45)
    for size,path in enumerate(args.file,start=46):
        assert not counts['open']
        branches=next_layer(layer)
        assert len(branches)==counts['nodes']
        if args.shared and not path.exists():
            results=generate(branches)
            path.write_text(json.dumps(results,separators=(',',':'))+'\n')
        results=json.loads(path.read_text())
        assert set(branches)==set(results['trees'])
        layer=[(k,results['trees'][k],b,e) for k,(b,e) in branches.items()]
        counts=verify_layer(layer,results,size)
