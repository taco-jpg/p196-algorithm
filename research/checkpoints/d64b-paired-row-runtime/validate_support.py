"""Independent pure controls; no original CSP construction or search."""
import json
import random
from itertools import product
import row_support_bitsets as fast

# Build the six original relations by linear equalities, without the fast
# constructor's division/modulo expressions.
norm = tuple((q, c, d, out) for q in range(19) for c in range(2)
             for d in range(10) for out in range(2) if q+c == 10*out+d)
sums = {(d, e): z for d in range(10) for e in range(10)
        for z in range(19) if d+e == z}
by_q = {q: tuple(r for r in norm if r[0] == q) for q in range(19)}
original_rows = []
for q in range(19):
    for n1 in by_q[q]:
        for h1 in by_q[q]:
            for previous in range(10):
                middle = sums[n1[2], previous]
                for n2 in by_q[middle]:
                    for h2 in by_q[middle]:
                        original_rows.append((
                            q, n1[1], n1[2], n1[3], h1[1], h1[2], h1[3],
                            previous, middle, n2[1], n2[2], n2[3], h2[1],
                            h2[2], h2[3], sums[n2[2], h2[2]],
                        ))
original_rows = tuple(original_rows)
assert original_rows == fast.ROWS and len(set(original_rows)) == 3040
assert len(norm) == 38 and len(sums) == 100

def left(row):
    return row[1], row[6], row[9], row[14], row[7]

def right(row):
    return row[3], row[4], row[11], row[12], row[5]

def code(state):
    a, b, c, d, e = state
    return a | (b << 1) | (c << 2) | (d << 3) | (e << 4)

def states(mask):
    return {(s & 1, (s >> 1) & 1, (s >> 2) & 1, (s >> 3) & 1, s >> 4)
            for s in range(160) if mask & (1 << s)}

def state_mask(values):
    result = 0
    for value in values:
        result |= 1 << code(value)
    return result

def scalar_mask(values):
    result = 0
    for value in values:
        result |= 1 << value
    return result

def matches(row, masks):
    return all(masks[k] & (1 << value) for k, value in enumerate(row))

def complete_path_oracle(layers, starts_mask, ends_mask):
    candidates = [tuple(r for r in original_rows if matches(r, m)) for m in layers]
    starts, ends = states(starts_mask), states(ends_mask)
    used = [set() for _ in layers]
    supported_starts, supported_ends = set(), set()
    visits = [0]
    paths = [0]

    def visit(j, state, first, prefix):
        visits[0] += 1
        if visits[0] > 1000000:
            raise AssertionError("fixture exceeded its explicit complete-path budget")
        if j == len(layers):
            if state in ends:
                paths[0] += 1
                supported_starts.add(first)
                supported_ends.add(state)
                for pos, row in enumerate(prefix):
                    used[pos].add(row)
            return
        for row in candidates[j]:
            if left(row) == state:
                visit(j+1, right(row), first, prefix+(row,))

    for first in starts:
        visit(0, first, first, ())
    if not paths[0]:
        return None, 0
    projected = tuple(tuple(scalar_mask(r[k] for r in layer) for k in range(16))
                      for layer in used)
    result = projected, state_mask(supported_starts), state_mask(supported_ends), tuple(map(len, used))
    return result, paths[0]

counts = {"complete_path_cases": 0, "positive": 0, "negative": 0,
          "complete_paths_enumerated": 0, "single_field_controls": 0,
          "physical_boundary_cases": 0, "long_width_controls": 0}

def compare_case(layers, starts, ends):
    frozen = tuple(tuple(row) for row in layers)
    expected, paths = complete_path_oracle(frozen, starts, ends)
    actual = fast.path_support(layers, starts, ends)
    counts["complete_path_cases"] += 1
    counts["complete_paths_enumerated"] += paths
    assert tuple(tuple(row) for row in layers) == frozen
    if expected is None:
        assert actual is None
        counts["negative"] += 1
    else:
        counts["positive"] += 1
        assert actual is not None
        got = actual.field_masks, actual.start_states, actual.end_states, actual.supported_row_counts
        assert got == expected, (got, expected)
        again = fast.path_support(actual.field_masks, actual.start_states, actual.end_states)
        assert again == actual
    return actual


# Every retained scalar role is tested independently against a complete path.
for index in range(0, len(original_rows), 97):
    row = original_rows[index]
    masks = [1 << value for value in row]
    start, end = 1 << code(left(row)), 1 << code(right(row))
    compare_case([masks], start, end)
    for field, size in enumerate(fast.FIELD_SIZES):
        changed = list(masks)
        changed[field] = 1 << ((row[field] + 1) % size)
        assert compare_case([changed], start, end) is None
        counts["single_field_controls"] += 1

compare_case([], 1 << 19, 1 << 19)
compare_case([], 1 << 19, 1 << 20)

# Sparse product domains retain correlations not represented by any one mask.
rng = random.Random(196228)
by_left = {}
for row in original_rows:
    by_left.setdefault(left(row), []).append(row)
available_starts = sorted(by_left)
for case in range(200):
    state = rng.choice(available_starts)
    anchor = []
    for j in range(1 + case % 3):
        choices = by_left.get(state)
        if not choices:
            break
        row = rng.choice(choices)
        anchor.append(row)
        state = right(row)
    assert anchor
    layers = []
    for row in anchor:
        alternatives = [row, rng.choice(original_rows), rng.choice(original_rows)]
        layers.append([scalar_mask(r[k] for r in alternatives) for k in range(16)])
    start = (1 << code(left(anchor[0]))) | (1 << rng.randrange(160))
    end = (1 << code(right(anchor[-1]))) | (1 << rng.randrange(160))
    if case % 4 == 0:
        end &= ~(1 << code(right(anchor[-1])))
    compare_case(layers, start, end)

start_tuples = ((0, 0, 1, 0, 5), (0, 1, 1, 0, 6))
end_tuples = ((0, 1, 0, 0, 2), (0, 1, 1, 0, 2),
              (1, 1, 0, 0, 1), (1, 1, 1, 0, 1))
assert tuple(map(code, start_tuples)) == fast.CLOSING_STARTS
assert tuple(map(code, end_tuples)) == fast.CLOSING_ENDS
for start_choice in range(4):
    for end_choice in range(16):
        starts = state_mask(s for j, s in enumerate(start_tuples) if start_choice & (1 << j))
        ends = state_mask(s for j, s in enumerate(end_tuples) if end_choice & (1 << j))
        compare_case([fast.FIELD_UNIVERSES] * 2, starts, ends)

last_masks = (0, 1 << 4, 1 << 5, (1 << 4) | (1 << 5), 1 << 9, (1 << 19) - 1)
for width in range(4):
    for last in last_masks:
        supplied = [list(fast.FIELD_UNIVERSES) for _ in range(width)]
        expected_layers = [list(row) for row in supplied]
        if expected_layers:
            expected_layers[0][15] &= 1 << 13
        starts = state_mask(start_tuples)
        ends = state_mask(s for s in end_tuples if last & (1 << (4 + s[2])))
        expected = compare_case(expected_layers, starts, ends)
        original = tuple(tuple(row) for row in supplied)
        actual = fast.closing_pair_support(supplied, last)
        assert tuple(tuple(row) for row in supplied) == original
        if expected is None:
            assert actual is None
        else:
            assert actual.path == expected
            terminal = scalar_mask(4 + s[2] for s in states(expected.end_states))
            assert actual.root_last_mask == terminal
            assert terminal & ~last == 0
        counts["physical_boundary_cases"] += 1


# A tuple-state oracle checks width64 without enumerating exponentially many
# complete paths. Small fixtures above use independent complete enumeration.
def tuple_dp_oracle(layers, starts, ends):
    candidates = [tuple(r for r in original_rows if matches(r, m)) for m in layers]
    forward = [states(starts)]
    for rows in candidates:
        forward.append({right(r) for r in rows if left(r) in forward[-1]})
    final = forward[-1] & states(ends)
    if not final:
        return None
    backward = [set() for _ in range(len(layers) + 1)]
    backward[-1] = states(ends)
    for j in range(len(layers)-1, -1, -1):
        backward[j] = {left(r) for r in candidates[j] if right(r) in backward[j+1]}
    supported = [tuple(r for r in candidates[j]
                       if left(r) in forward[j] and right(r) in backward[j+1])
                 for j in range(len(layers))]
    masks = tuple(tuple(scalar_mask(r[k] for r in rows) for k in range(16))
                  for rows in supported)
    return masks, state_mask(forward[0] & backward[0]), state_mask(final), tuple(map(len, supported))

long_layers = [list(fast.FIELD_UNIVERSES) for _ in range(64)]
long_layers[0][15] = 1 << 13
expected = tuple_dp_oracle(long_layers, state_mask(start_tuples), state_mask(end_tuples))
actual = fast.path_support(long_layers, state_mask(start_tuples), state_mask(end_tuples))
assert actual is not None and expected is not None
assert (actual.field_masks, actual.start_states, actual.end_states,
        actual.supported_row_counts) == expected
counts["long_width_controls"] += 1
for last in (1 << 4, 1 << 5, (1 << 4) | (1 << 5)):
    ends = state_mask(s for s in end_tuples if last & (1 << (4 + s[2])))
    expected = tuple_dp_oracle(long_layers, state_mask(start_tuples), ends)
    actual = fast.closing_pair_support(long_layers, last)
    if expected is None:
        assert actual is None
    else:
        assert actual is not None
        assert (actual.path.field_masks, actual.path.start_states, actual.path.end_states,
                actual.path.supported_row_counts) == expected
        assert actual.root_last_mask == scalar_mask(4+s[2] for s in states(expected[2]))
    counts["long_width_controls"] += 1

for row, ls, rs in zip(original_rows, fast.LEFT_STATES, fast.RIGHT_STATES):
    assert len(row) == 16 and ls == code(left(row)) and rs == code(right(row))
    assert 0 <= ls < 160 and 0 <= rs < 160
assert len({code(s) for s in product(range(2), range(2), range(2), range(2), range(10))}) == 160

for invalid in (
    lambda: fast.path_support([[1]*15], 1, 1),
    lambda: fast.path_support([], 1 << 160, 1),
    lambda: fast.path_support([[-1]+[1]*15], 1, 1),
    lambda: fast.closing_pair_support([], -1),
):
    try:
        invalid()
    except ValueError:
        pass
    else:
        raise AssertionError("invalid mask accepted")

print(json.dumps({
    "status": "PASS_PURE_PAIRED_ROW_SUPPORT_CONTROLS",
    "version": fast.VERSION, "rows": len(original_rows), "states": 160,
    "all16_fields_retained": True, "original_normalization_rows": len(norm),
    "original_sum_rows": len(sums), "counts": counts,
    "proof_manifest_sha256": fast.PROOF_MANIFEST_SHA256,
    "original_model_constructors": 0, "original_queries": 0, "Lean_launches": 0,
    "actual_variable_ID_integration": "PENDING_SEPARATE_REVIEW",
}, indent=2, sort_keys=True))
