"""Exploratory projection only; this is not a physical-lift or Lean theorem."""
from itertools import product
import json

rows = []
for a, b, c, d, e in product(range(1, 19), range(19), range(19), range(19), range(2)):
    h = (d + e) // 10
    k = (c + h) // 10
    lo = (b + a // 10) // 10
    g = (a + (b + k) // 10) // 10
    p = (
        a % 10 + ((a + (b + k) // 10) % 10 if g == 0 else 1),
        (b + a // 10) % 10 + ((b + k) % 10 if g == 0 else (a + (b + k) // 10) % 10),
        (c + lo) % 10 + ((c + h) % 10 if g == 0 else (b + k) % 10),
        (d + (c + lo) // 10) % 10 + ((d + e) % 10 if g == 0 else (c + h) % 10),
    )
    if p in [(10, 14, 9, 3), (10, 14, 9, 4)]:
        rows.append({'output': p, 'input': (a, b, c, d), 'reflected_bit': e})
print(json.dumps({'status': 'COMPUTATIONAL_OBSERVATION_NOT_LEAN_ACCEPTED',
                  'physical_lift': 'NOT_PROVED', 'rows': rows}, indent=2))
