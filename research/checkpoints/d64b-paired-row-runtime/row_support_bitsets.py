"""Exact mask support for the checked shared two-row relation.

No model constructor, original-query runner, filesystem writes, or cursor access.
Actual-variable-ID integration is a separate gate.
Complete proof: issue481/8037118116.
"""
from dataclasses import dataclass

VERSION = "paired-row-mask-support-v1-bitsets"
PROOF_MANIFEST_SHA256 = "c91505e745d0b0b7579b01208ee5d7132073f65123dcc1d56e9f9f52f5869d45"
LEAN_SOURCES = {
    "P196.N228PairedRowSupport.Basic": "692b61905da8c745e49455ffaeb646758aca8454be0427c77a2ff6f1b41be881",
    "P196.N228PairedRowSupport.Support": "c957bdf8e661d917d358983c1f4784bc7d209ebfff830bf470d789a963d83798",
    "P196.N228PairedRowSupport.Physical": "63563d3aa4f78da9ecddaf653c2169248d536771e7c8edae21e672823ea3cc28",
}
FIELDS = (
    "q", "low1", "digit1", "outLow1", "high1", "backDigit1",
    "outHigh1", "previous1", "middle", "low2", "digit2",
    "outLow2", "high2", "backDigit2", "outHigh2", "target",
)
FIELD_SIZES = (19, 2, 10, 2, 2, 10, 2, 10, 19, 2, 10, 2, 2, 10, 2, 19)
FIELD_UNIVERSES = tuple((1 << n) - 1 for n in FIELD_SIZES)
STATE_COUNT = 160
STATE_UNIVERSE = (1 << STATE_COUNT) - 1
CLOSING_STARTS = (84, 102)
CLOSING_ENDS = (34, 38, 19, 23)


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _mask(value, name):
    if not isinstance(value, int) or value < 0:
        raise ValueError(name + " must be a nonnegative integer bit mask")
    return value


def state_code(low1, high1, low2, high2, previous1):
    return low1 + 2 * high1 + 4 * low2 + 8 * high2 + 16 * previous1


def _make_cell(q, low1, high1, previous1, low2, high2):
    digit1 = (q + low1) % 10
    middle = digit1 + previous1
    digit2 = (middle + low2) % 10
    back2 = (middle + high2) % 10
    return (
        q, low1, digit1, (q + low1) // 10,
        high1, (q + high1) % 10, (q + high1) // 10,
        previous1, middle, low2, digit2, (middle + low2) // 10,
        high2, back2, (middle + high2) // 10, digit2 + back2,
    )


# Exact order of Basic.pairedRows, with all16 scalar fields retained.
ROWS = tuple(
    _make_cell(q, low1, high1, previous1, low2, high2)
    for q in range(19)
    for low1 in range(2)
    for high1 in range(2)
    for previous1 in range(10)
    for low2 in range(2)
    for high2 in range(2)
)
LEFT_STATES = tuple(state_code(r[1], r[6], r[9], r[14], r[7]) for r in ROWS)
RIGHT_STATES = tuple(state_code(r[3], r[4], r[11], r[12], r[5]) for r in ROWS)
ALL_ROWS = (1 << len(ROWS)) - 1
_value_rows = [[0] * n for n in FIELD_SIZES]
_left_rows = [0] * STATE_COUNT
_right_rows = [0] * STATE_COUNT
for _i, _row in enumerate(ROWS):
    _bit = 1 << _i
    for _field, _value in enumerate(_row):
        _value_rows[_field][_value] |= _bit
    _left_rows[LEFT_STATES[_i]] |= _bit
    _right_rows[RIGHT_STATES[_i]] |= _bit
VALUE_ROWS = tuple(tuple(v) for v in _value_rows)
LEFT_ROWS = tuple(_left_rows)
RIGHT_ROWS = tuple(_right_rows)
del _value_rows, _left_rows, _right_rows, _i, _row, _bit, _field, _value


def _rows_at_states(states, table):
    result = 0
    for state in _bits(states):
        result |= table[state]
    return result


def _states_at_rows(rows, table, state_values):
    result = 0
    if rows.bit_count() < STATE_COUNT:
        for row in _bits(rows):
            result |= 1 << state_values[row]
    else:
        for state, candidates in enumerate(table):
            if rows & candidates:
                result |= 1 << state
    return result


def _candidate_rows(masks):
    possible = ALL_ROWS
    for field, original in enumerate(masks):
        allowed = original & FIELD_UNIVERSES[field]
        if allowed == FIELD_UNIVERSES[field]:
            continue
        projected = 0
        for value in _bits(allowed):
            projected |= VALUE_ROWS[field][value]
        possible &= projected
        if not possible:
            break
    return possible


@dataclass(frozen=True)
class PathSupport:
    field_masks: tuple
    start_states: int
    end_states: int
    supported_row_counts: tuple


def path_support(layer_masks, start_states, end_states):
    """Exact complete-path scalar supports, or None if no path exists.

    Each layer has all16 value masks in FIELDS order. State masks use the
    checked stateCode and bits0..159 only. Projections are subsets of the
    supplied masks; the input is never mutated.
    """
    start_states = _mask(start_states, "start_states")
    end_states = _mask(end_states, "end_states")
    if (start_states | end_states) & ~STATE_UNIVERSE:
        raise ValueError("state masks contain a value outside0..159")
    layers = tuple(tuple(_mask(v, "field mask") for v in layer) for layer in layer_masks)
    if any(len(layer) != len(FIELDS) for layer in layers):
        raise ValueError("every layer must retain all16 field masks")
    if not start_states or not end_states:
        return None
    candidates = tuple(_candidate_rows(layer) for layer in layers)
    forward = [start_states]
    for possible in candidates:
        live = possible & _rows_at_states(forward[-1], LEFT_ROWS)
        reached = _states_at_rows(live, RIGHT_ROWS, RIGHT_STATES)
        if not reached:
            return None
        forward.append(reached)
    if not (forward[-1] & end_states):
        return None
    backward = [0] * (len(layers) + 1)
    backward[-1] = end_states
    for j in range(len(layers) - 1, -1, -1):
        live = candidates[j] & _rows_at_states(backward[j + 1], RIGHT_ROWS)
        backward[j] = _states_at_rows(live, LEFT_ROWS, LEFT_STATES)
    projected, counts = [], []
    for j, masks in enumerate(layers):
        live = (candidates[j] & _rows_at_states(forward[j], LEFT_ROWS)
                & _rows_at_states(backward[j + 1], RIGHT_ROWS))
        values = []
        for field, original in enumerate(masks):
            result = 0
            for value in _bits(original & FIELD_UNIVERSES[field]):
                if live & VALUE_ROWS[field][value]:
                    result |= 1 << value
            values.append(result)
        projected.append(tuple(values))
        counts.append(live.bit_count())
    return PathSupport(tuple(projected), start_states & backward[0],
                       end_states & forward[-1], tuple(counts))


@dataclass(frozen=True)
class ClosingSupport:
    path: PathSupport
    root_last_mask: int


def closing_pair_support(layer_masks, root_last_mask):
    """Apply the published physical closing ports, with no new variables.

    The first target is the discarded border13. For later cells the target
    is the preceding coefficient of the returned word. Its final coefficient
    is4 + stateLow2(end), with a separately supplied mask. The two closing
    rows must share every middle-coefficient variable.
    """
    last = _mask(root_last_mask, "root_last_mask")
    layers = [list(layer) for layer in layer_masks]
    if layers:
        if len(layers[0]) != len(FIELDS):
            raise ValueError("every layer must retain all16 field masks")
        layers[0][15] = _mask(layers[0][15], "first target mask") & (1 << 13)
    starts = sum(1 << state for state in CLOSING_STARTS)
    ends = sum(1 << state for state in CLOSING_ENDS
               if last & (1 << (4 + (state // 4) % 2)))
    support = path_support(layers, starts, ends)
    if support is None:
        return None
    terminal = 0
    for state in _bits(support.end_states):
        terminal |= 1 << (4 + (state // 4) % 2)
    return ClosingSupport(support, terminal)
