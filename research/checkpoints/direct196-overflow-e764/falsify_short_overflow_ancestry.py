"""Bounded falsification only; no universal bound is inferred."""
import json
from pathlib import Path

def reverse(n):
    return int(str(n)[::-1])

hits = []
for seed in range(1, 1001):
    if seed == reverse(seed):
        continue
    n = seed
    for t in range(1, 101):
        previous = n
        n += reverse(n)
        if n == reverse(n):
            if len(str(n)) > len(str(previous)):
                hits.append(dict(seed=seed, time=t, predecessor=previous, palindrome=n))
            break
maximum = max((h['time'] for h in hits), default=None)
out = dict(status='COMPUTATIONAL_HYPOTHESIS_FALSIFICATION_ONLY', seed_range=[1, 1000],
           max_steps=100, stops_at_first_palindrome=True, skips_initial_palindromes=True,
           overflow_hit_count=len(hits), max_observed_delay=maximum,
           max_delay_witnesses=[h for h in hits if h['time'] == maximum],
           all_overflow_hits=hits)
Path(__file__).with_suffix('.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps({k: v for k, v in out.items() if k != 'all_overflow_hits'}))
