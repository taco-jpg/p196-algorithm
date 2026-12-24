"""New four-cell forward necessary abstraction for First228 head1816.

This is not the existing three-cell cyclic calculation.  Each reached four
coefficient prefix keeps the set of its original four-cell prefixes. At a
moving step the fifth coefficient is the actual next cell, overapproximated
by 0..18; the omitted suffix reverse carry is overapproximated by 0,1.
The full physical source must have width at least five.  This is not a cap
witness, does not fix its omitted tail, and does not impose a shorter period.
The output is exploratory until paired literal Lean certificates are checked.
"""
from pathlib import Path
import hashlib
import itertools
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
HELPER = Path('/workspace/scratch/3bf3583add39/p196_alternate_entry/prefix_table.py')
TABLE = Path('/workspace/scratch/ffba608bf883/native_closing_two_new2_0dj5qdry/work/lean/P196/N76WidthFourExclusion/WidthFourFrames.lean')
sys.path.insert(0, str(HELPER.parent))
from prefix_table import load_frames, prefix_step

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    out = ROOT / 'data' / 'forward_four_result.json'
    assert not out.exists(), 'The completed query is not repeated.'
    frames = load_frames(TABLE)
    starts = [(18,16,a,b) for a in range(19) for b in range(19)]
    current = {p: 1 << j for j,p in enumerate(starts)}
    first_failure = [None]*len(starts)
    journal = []
    all_edges = []
    frontier_records = [list(current)]
    began = time.monotonic()
    # The 76 physical frames are tested forward once.  Lap-root restrictions
    # and closing equality are not assumed in this first necessary test.
    for phase,f in enumerate(frames):
        drop = len(f['targetLeft'])
        assert drop in (0,1)
        nxt = {}
        edges = []
        for p,origins in current.items():
            targets = set()
            for extra in (range(19) if drop else [None]):
                extended = p + (extra,) if drop else p
                for inward in (0,1):
                    q = prefix_step(extended,f,inward)
                    if q is not None:
                        assert len(q)==4 and all(0<=a<=18 for a in q)
                        targets.add(q)
            for q in targets:
                nxt[q] = nxt.get(q,0) | origins
            edges.append((p,sorted(targets)))
        alive = 0
        for origins in nxt.values():
            alive |= origins
        for j in range(len(starts)):
            if first_failure[j] is None and not (alive >> j) & 1:
                first_failure[j] = phase
        record = {'phase':phase,'source_count':len(current),'target_count':len(nxt),
                  'origins_alive':alive.bit_count(),'elapsed_s':time.monotonic()-began}
        journal.append(record)
        all_edges.append(edges)
        frontier_records.append(list(nxt))
        current=nxt
        (ROOT/'data'/'forward_four_progress.json').write_text(json.dumps(journal,indent=2)+'\n')
        print(json.dumps(record),flush=True)
    result={'status':'COMPUTED_ONLY_PENDING_LEAN','source_hashes':{str(p):digest(p) for p in [Path(__file__),HELPER,TABLE]},
            'predicate':'four-cell prefix transport; true high guard; target-left border; independent binary suffix carry; actual fifth cell at each moving frame',
            'minimum_physical_width':5,'phases':76,'initial_count':len(starts),
            'starts':starts,'first_failure_phase':first_failure,
            'surviving_initial_prefixes':[p for p,fail in zip(starts,first_failure) if fail is None],
            'journal':journal,'elapsed_s':time.monotonic()-began}
    out.write_text(json.dumps(result,indent=2)+'\n')
    # All finite transition data are retained; no later proof producer needs
    # to repeat this exploration. JSON is used rather than executable pickle.
    (ROOT/'data'/'forward_four_edges.json').write_text(json.dumps(all_edges,separators=(',',':'))+'\n')
    (ROOT/'data'/'forward_four_frontiers.json').write_text(json.dumps(frontier_records,separators=(',',':'))+'\n')
    print(json.dumps({'surviving_initial_prefixes':result['surviving_initial_prefixes'],
                      'elapsed_s':result['elapsed_s']}))

if __name__=='__main__':
    main()
