#!/usr/bin/env python3
"""Continue the eight preserved actual states; no initial orbit is recomputed.

This is computational evidence used to select a universal Lean obligation.
It does not establish an all-width theorem, an infinite orbit, or P196.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib
import json
import sys
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--saved', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--through-offset', type=int, default=4096)
    args = parser.parse_args()
    raw = args.saved.read_bytes()
    decoded = gzip.decompress(raw) if args.saved.suffix == '.gz' else raw
    saved = json.loads(decoded)
    assert saved['throughOffset'] == 126
    assert len(saved['controls']) == 8
    sys.path.insert(0, str(args.repo/'calculation/v3_late_refill'))
    d = importlib.import_module('full_correlated_trace')
    assert hashlib.sha256((d.BASE/'N76AssemblyMod11/Data.lean').read_bytes()).hexdigest() == saved['sourceDataSha256']
    result = {
        'status': 'COMPUTATIONAL_EVIDENCE_ONLY',
        'parentDecodedSHA256': hashlib.sha256(decoded).hexdigest(),
        'parentSourcePin': saved['acceptedSource'],
        'parentSourceDataSHA256': saved['sourceDataSha256'],
        'startOffset': 127,
        'maximumOffset': args.through_offset,
        'scope': 'Same eight saved ordinary states, continued without initial recomputation; no universal conclusion.',
        'controls': [],
    }
    assert result['parentDecodedSHA256'] == 'f9b3286770dd84721b6ab1f9fcda2a1683e41da02f8c7bbe76fd9ab7003ca2af'
    for source in saved['controls']:
        digits = source['finalOrdinaryDigitsLittleEndian']
        t = source['finalOrdinaryTime']
        contact = source['exactContact']
        assert t == contact+127
        assert digits and digits[-1] > 0 and all(0 <= x <= 9 for x in digits)
        record = {k: source[k] for k in ['label', 'neutral', 'literalNeutral', 'outer', 'inner', 'exactContact']}
        record.update(initialOrdinaryTime=t,
                      initialOrdinaryDigitsSHA256=hashlib.sha256(bytes(digits)).hexdigest(),
                      observations=[], firstLeadingZero=None, firstClockMismatch=None,
                      prefixMinimumEvents=[])
        minimum = len(d.B((5+t)%8))
        while t <= contact+args.through_offset:
            word = d.add(digits, digits[::-1])
            next_digits = d.digits(word)
            phase = (5+t)%8
            actual_clock = len(next_digits)-len(digits)
            expected_clock = d.growth(phase)
            # The last processed source coefficient is the mirrored head.
            actual_inward = d.norm(word[:-1], 0)[1]
            assert actual_inward in (0, 1)
            assert actual_clock == (word[0]+actual_inward)//10
            cap = d.B(phase)
            defect = next((i for i, (x,y) in enumerate(zip(word,cap)) if x != y), None)
            obs = dict(t=t, offset=t-contact, phase=phase, digitLength=len(digits),
                       prefix=word[:60], firstCapDefect=defect,
                       actualLeadingInlet=actual_inward, actualClock=actual_clock,
                       expectedClock=expected_clock)
            record['observations'].append(obs)
            if defect is not None and defect < minimum:
                minimum=defect
                record['prefixMinimumEvents'].append(dict(offset=t-contact, position=defect,
                                                          window=word[defect:defect+6]))
            if word[0] == 8 and actual_inward == 0 and record['firstLeadingZero'] is None:
                record['firstLeadingZero'] = obs
            mismatch = actual_clock != expected_clock
            if mismatch:
                record['firstClockMismatch'] = obs
            digits=next_digits
            t+=1
            if mismatch:
                break
        record['finalOrdinaryTime']=t
        record['finalOrdinaryDigitsLittleEndian']=digits
        record['status']='FIRST_CLOCK_MISMATCH' if record['firstClockMismatch'] else 'BOUND_REACHED'
        result['controls'].append(record)
        # Preserve each completed source before proceeding to the next one.
        args.out.parent.mkdir(parents=True, exist_ok=True)
        out=(json.dumps(result, indent=2)+'\n').encode()
        temp=args.out.with_suffix(args.out.suffix+'.tmp')
        temp.write_bytes(out)
        temp.replace(args.out)
        print(json.dumps({k:record[k] for k in ['label','neutral','outer','inner','status']}
                         | {'firstLeadingZeroOffset': None if record['firstLeadingZero'] is None else record['firstLeadingZero']['offset'],
                            'firstClockMismatchOffset': None if record['firstClockMismatch'] is None else record['firstClockMismatch']['offset'],
                            'finalOrdinaryTime':t}), flush=True)
    args.out.with_suffix(args.out.suffix+'.gz').write_bytes(gzip.compress(args.out.read_bytes(), compresslevel=9, mtime=0))


if __name__ == '__main__':
    main()
