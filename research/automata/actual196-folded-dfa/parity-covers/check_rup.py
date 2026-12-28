"""Check the positive LRAT hints in the saved reverse-unit-propagation proof."""
from pathlib import Path
import sys


def check(dimacs, proof):
    header, *lines = Path(dimacs).read_text().splitlines()
    p, fmt, bound, count = header.split()
    bound, count = int(bound), int(count)
    assert (p,fmt)==('p','cnf') and len(lines)==count
    clauses = {}
    for i,line in enumerate(lines,1):
        numbers = list(map(int,line.split()))
        assert numbers[-1]==0 and all(0<abs(x)<=bound for x in numbers[:-1])
        clauses[i]=tuple(numbers[:-1])
    additions=0
    target=None
    for line in Path(proof).read_text().splitlines():
        index,*items=line.split()
        index=int(index)
        if items[0]=='d':
            assert items[-1]=='0'
            for identifier in items[1:-1]:
                del clauses[int(identifier)]
            continue
        numbers=list(map(int,items))
        sep=numbers.index(0)
        target=tuple(numbers[:sep])
        hints=numbers[sep+1:-1]
        assert numbers[-1]==0 and hints and min(hints)>0 and index not in clauses
        assert all(0<abs(x)<=bound for x in target)
        true={-x for x in target}
        for j,hint in enumerate(hints):
            source=clauses[hint]
            assert all(x not in true for x in source)
            pending={x for x in source if -x not in true}
            if j==len(hints)-1:
                assert not pending,(index,hint,pending)
            else:
                assert len(pending)==1,(index,hint,pending)
                true.update(pending)
        clauses[index]=target
        additions+=1
    assert target==()
    print(f'PASS: {additions} RUP additions and the final contradiction.')


if __name__=='__main__':
    assert __debug__
    check(*sys.argv[1:])
