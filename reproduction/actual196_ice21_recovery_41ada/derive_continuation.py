"""Extracted original saved-evidence word/arithmetic helpers; no search."""
from pathlib import Path
import hashlib,importlib.util,sys
ROOT=Path(__file__).resolve().parent.parent
def sha(v):return hashlib.sha256(v).hexdigest()
def word(v):
    body, center = v
    assert all(type(x) is int and 0 <= x <= 18 for x in body)
    assert center is None or type(center) is int and 0 <= center <= 9
    assert (body and body[0] > 0) or (not body and type(center) is int and center > 0)
    return tuple(body), center
fd_path=ROOT/'defect_research/prior_f3d4/PRO-R07-b-f3d4/checker-work/folded_dfa.py'
assert sha(fd_path.read_bytes())=='586fe21bd503e4e2a31340a3f9c3cae456744c7f8e84cc8c12a27182395b0c89'
spec=importlib.util.spec_from_file_location('cursor_original_folded_dfa',fd_path)
fd=importlib.util.module_from_spec(spec);sys.modules[spec.name]=fd;spec.loader.exec_module(fd)
def arithmetic(d):
    neg=set();additions=0
    for r in d['negative_chains']:
        w,chain=word(r['fold']),r['integers']
        assert w not in neg and len(chain)>=2 and all(type(n)is int and n>0 for n in chain)
        neg.add(w);assert fd.fold_integer(chain[0])==w
        for a,b in zip(chain,chain[1:]):
            assert a+int(str(a)[::-1])==b==fd.reverse_add(a);additions+=1
        assert str(chain[-1])==str(chain[-1])[::-1] and fd.is_palindrome(chain[-1])
    assert neg==set(map(word,d['negatives']))
    pos=set(map(word,d['positives']));assert pos.isdisjoint(neg) and len(pos)==len(d['positives'])
    edges=set()
    for u,v in d['implications']:
        u,v=word(u),word(v);assert (u,v) not in edges;edges.add((u,v))
        n=fd.realize_fold(u);assert fd.fold_integer(n)==u
        assert fd.fold_integer(n+int(str(n)[::-1]))==v==fd.successor_fold(u)
    return dict(positive_words=len(pos),negative_words=len(neg),stored_additions_checked=additions,
        closure_edges=len(edges),new_trajectory_probes=0,solver_calls=0,
        positive_provenance='Unchanged inherited22 words; long-positive Lean acceptance bridges separately pending.')
