"""Check each forced terminal contradiction using decimal reversal and saved filter tables."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'adjacent'))
from verify import first_pal, fold, realize, state, step

def affine_state(word, modulus, family, offset):
    s = 0
    for c in word[:-1]:
        x = ord(c)-97
        choices = (
            (2*(1+(x+offset)%7), x+offset),
            (2*(1+(x//3+offset)%7), x*x+offset),
            (3*(1+(x+offset)%5), x+offset*(x%3)),
            (2 if x<9 else 6 if x==9 else 10, (x+1)*(x+offset)),
            (4 if x<10 else 8, x*x+offset*x+offset),
            (3 if x<9 else 9 if x==9 else 6, x*x+offset),
        )
        a,b = choices[family]
        s = (a*s+b)%modulus
    return s

def input_number(word):
    if len(word) == 1:
        n = ord(word)-66
        assert 1 <= n <= 9
        assert fold(n) == word
        return n
    return realize(word)

def audit(log, data):
    filters = [None]
    for depth in range(1,4):
        path = Path(data)/f'filter{depth}.dfa'
        with path.open() as stream:
            count = int(stream.readline())
            table = np.loadtxt(stream,dtype=np.int32)
        assert table.shape == (count,20)
        filters.append(table)
    combos = set(product(
        [44,48,54,60,64,72,84,96,108,120,144,192,216,256,360,512,720],
        range(6), (0,1,5,11), range(4)))
    n = 196
    orbit = [n]
    for _ in range(650):
        n = step(n)
        orbit.append(n)
    counts = Counter()
    largest = 0
    for line in Path(log).read_text().splitlines():
        modulus,family,offset,depth,states,t,dist,*words = line.split()
        key = tuple(map(int,(modulus,family,offset,depth)))
        combos.remove(key)
        modulus,family,offset,depth = key
        assert 0 <= int(t) <= 650 and 0 <= int(dist) <= 96 and words
        n = orbit[int(t)]
        for i, w in enumerate(words):
            real = fold(n)
            assert real[-1] == w[-1]
            assert affine_state(real,modulus,family,offset) == affine_state(w,modulus,family,offset)
            if depth:
                assert state(filters[depth],real) == state(filters[depth],w)
            n = input_number(w)
            if i+1 < len(words):
                n = step(n)
        first_pal(n,int(dist))
        largest = max(largest,int(states))
        counts[depth] += 1
    assert not combos and counts == {k:408 for k in range(4)}
    print('Verified 1,632 contradictions. Largest logged transition table:',largest)

if __name__ == '__main__':
    audit(sys.argv[1],sys.argv[2])
