"""Independent whole-integer control of the periodic interior step formula."""
import json,random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from pairword_cnf import canonical_split,digit_value
from bulk_compatibility import periodic_numeric,normalize_numeric


def main():
    rng=random.Random(196)
    for trial in range(300):
        L=rng.randrange(1,13)
        word=[rng.randrange(19) for _ in range(L)]
        if all(p==9 for p in word):word[0]=8
        low=[a for a in (0,1) if normalize_numeric(word,a)[1]==a]
        high=[b for b in (0,1) if normalize_numeric(word[::-1],b)[1]==b]
        assert len(low)==len(high)==1
        exterior=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(6)]
        centre=[rng.randrange(19) for _ in range(5)]
        half=exterior+word*8+centre
        pair=half+half[::-1]
        ds=canonical_split(pair,10)
        n=digit_value(ds,10)
        successor=n+int(str(n)[::-1])
        actual=list(map(int,str(successor)[::-1]))
        g=len(actual)-len(ds)
        actual_pairs=[x+y for x,y in zip(actual,actual[::-1])]
        expected=periodic_numeric(word,g,low[0],high[0])
        cut=len(exterior)
        for i in range(cut+2*L,cut+6*L):
            assert actual_pairs[i]==expected[(i-cut)%L],(trial,L,g,i,word,actual_pairs[i],expected)
    result={'status':'passed','whole_integer_cases':300,'period_lengths':'1..12',
            'repeats_per_control':8,'checked_region':'middle four repeats, two repeats from either seam',
            'assumption':'every tested coefficient word contains a non-nine reset',
            'scope':'controls of the one-step interior offset/carry formula only'}
    Path('bulk_step_controls.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()
