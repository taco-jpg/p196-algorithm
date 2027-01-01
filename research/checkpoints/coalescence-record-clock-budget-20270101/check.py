"""Exact finite table verification for the global record-time obstruction.

The README proves why every real orbit projects to this two-pair update.
The enumeration overapproximates physical interior carries. No path is
asserted physically realizable and no Lychrel existence claim is made.
"""
A, B, C, D = HEADS = (
    (1, 1, 1, 0), (1, 1, 1, 1), (1, 1, 2, 1), (1, 1, 2, 2)
)


def step(head, h):
    hi, lo, hi1, lo1 = head
    q, p = hi + lo, hi1 + lo1
    v = q + (p + h) // 10
    g = v // 10
    units = q % 10
    next_units = (p + q // 10) % 10
    if g:
        return (1, units, v % 10, next_units), 1
    return (v % 10, units, (p + h) % 10, next_units), 0


def time_potential(head):
    return 0 if head == D else 3


def growth_potential(head):
    return 0 if head == D else 1


def check():
    endpoint_cases = []
    for source in HEADS:
        states = {(source, 0)}
        for t in range(1, 13):
            # Exact reachable-set propagation, preserving growth counts.
            states = {
                (target, growth + gain)
                for head, growth in states
                for h in (0, 1)
                for target, gain in (step(head, h),)
            }
            for target, growth in sorted(states):
                if target not in HEADS:
                    continue
                endpoint_cases.append((source, t, target, growth))
                if t <= 7:
                    assert t == 5 and source == D and target != D
                if t <= 10:
                    assert 8 + time_potential(source) <= t + time_potential(target)
                assert 3 + growth_potential(source) <= growth + growth_potential(target)
    assert len(endpoint_cases) == 14
    for source, t, target, growth in endpoint_cases:
        print(source, t, target, growth)
    print("PASS: 14 endpoint cases, all three exact table predicates.")


if __name__ == "__main__":
    check()
