#!/usr/bin/env python3
"""Verify the saved U5 F3 graph, ranks, and width-three controls.

Reconstructed from completed independent audit commands. Archiving this script
did not rerun those controls. It verifies existing edges and deletion ranks;
it does not generate a graph, run BFS/SAT, or investigate another prefix width.
"""
import argparse
import hashlib
import json
from pathlib import Path


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ordinary_column_row(first, clock, phase, second, third, inner_high):
    """Independent ordinary normalization, without importing the generator."""
    coefficients = [first[phase], second, third]
    carry = 0
    low_digits = []
    low_carries = [carry]
    for coefficient in coefficients:
        carry, digit = divmod(coefficient + carry, 10)
        low_digits.append(digit)
        low_carries.append(carry)
    carry = inner_high
    high_digits = []
    high_carries = [carry]
    for coefficient in reversed(coefficients):
        carry, digit = divmod(coefficient + carry, 10)
        high_digits.append(digit)
        high_carries.append(carry)
    high_digits.reverse()
    high_carries.reverse()
    if carry != clock[phase]:
        return None
    partners = [1] + high_digits[:-1] if carry else high_digits
    daughter = [left + right for left, right in zip(low_digits, partners)]
    if daughter[0] != first[(phase + 1) % len(first)]:
        return None
    assert all(0 <= value <= 18 for value in daughter)
    return {
        "daughter": daughter[1:],
        "low": low_carries,
        "high": high_carries,
        "high_digits": high_digits,
    }


def verify_ranks(edges, certificate):
    """Check rank implications over original edges, without repeating pruning."""
    count = len(edges)
    rank = certificate["rank"]
    direction = certificate["direction"]
    order = certificate["removal_order"]
    survivors = certificate["survivors"]
    assert len(rank) == len(direction) == count
    assert all(type(value) is int and value >= 0 for value in rank)
    assert len(set(order)) == len(order)
    assert all(0 <= node < count for node in order + survivors)
    assert certificate["removed"] == len(order)
    assert certificate["survivor_count"] == len(survivors)
    assert survivors == [node for node in range(count) if rank[node] == 0]
    assert len(order) + len(survivors) == count
    for index, node in enumerate(order, 1):
        assert rank[node] == index
        assert direction[node] in ("in", "out")
    assert all(direction[node] == "survivor" for node in survivors)
    survivor_set = set(survivors)
    surviving_in = set()
    surviving_out = set()
    for source, row in enumerate(edges):
        for target in {entry[0] for entry in row}:
            assert 0 <= target < count
            if direction[source] == "out":
                assert 0 < rank[target] < rank[source]
            if direction[target] == "in":
                assert 0 < rank[source] < rank[target]
            if source in survivor_set and target in survivor_set:
                surviving_out.add(source)
                surviving_in.add(target)
    assert surviving_in == surviving_out == survivor_set
    return survivor_set


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--data", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--f2", type=Path)
    parser.add_argument("--target", type=Path)
    parser.add_argument("--interfaces", type=Path)
    args = parser.parse_args()
    frontier = args.frontier_dir.resolve()
    target_dir = frontier if (frontier / "target.json").exists() else frontier.parent / "u5_candidate"
    data_path = args.data or frontier / "u5_f3_graph.json"
    source_path = args.source or frontier / "u5_f3_graph.py"
    f2_path = args.f2 or frontier / "u5_f2_dp.json"
    target_path = args.target or target_dir / "target.json"
    interfaces_path = args.interfaces or frontier / "u5_cut_interfaces.json"
    data = json.loads(data_path.read_text())
    f2 = json.loads(f2_path.read_text())
    target = json.loads(target_path.read_text())
    interfaces = json.loads(interfaces_path.read_text())
    assert sha256(data_path) == "44f2852c3e839fa35f1293fb8345b7fbc8e66f9a24f23323ea19678c6c3cdf2c"
    assert data["source_sha256"] == sha256(source_path)
    assert data["f2_sha256"] == sha256(f2_path)
    assert data["target_sha256"] == sha256(target_path)
    assert data["interfaces_sha256"] == hashlib.sha256(
        json.dumps(interfaces, sort_keys=True).encode()).hexdigest()
    period = data["period"]
    first = data["first"]
    clock = data["clock"]
    assert period == 124
    assert first == f2["first"]
    assert clock == f2["clock"] == list(map(int, target["clock"]))
    assert data["f2_domains"] == f2["domains"]
    assert len(first) == len(clock) == period
    nodes = data["nodes"]
    edges = data["edges"]
    assert nodes == [
        [phase, second, third]
        for phase in range(period)
        for second in f2["domain_values"][phase]
        for third in range(19)
    ]
    assert len(nodes) == len(edges) == 6916
    lookup = {tuple(node): index for index, node in enumerate(nodes)}
    normalization = {}
    local_trials = 0
    for source, (phase, second, third) in enumerate(nodes):
        expected = []
        for inner_high in (0, 1):
            local_trials += 1
            row = ordinary_column_row(first, clock, phase, second, third, inner_high)
            if row is None:
                continue
            destination = lookup.get(tuple([(phase + 1) % period] + row["daughter"]))
            if destination is not None:
                expected.append([destination, inner_high])
                normalization[source, inner_high] = row
        assert edges[source] == expected, (source, nodes[source])
    survivors = verify_ranks(edges, data["pruning"])
    by_phase = [[] for _ in range(period)]
    for node in sorted(survivors):
        phase, second, third = nodes[node]
        by_phase[phase].append([second, third])
    assert data["survivors_by_phase"] == by_phase

    guards = set(target["exterior_guard_phases"])
    starts = [node for node, value in enumerate(nodes) if value[0] == 0]
    assert len(starts) == 57
    assert len(data["width_three_checks"]) == len(interfaces["interfaces"]) == 5
    cut_reports = []
    returns_checked = 0
    for cut, (check, port) in enumerate(zip(data["width_three_checks"], interfaces["interfaces"])):
        assert check["cut"] == cut
        restricted = check["edges"]
        assert len(restricted) == len(nodes)
        for source, (phase, second, third) in enumerate(nodes):
            expected = []
            for destination, inner_high in edges[source]:
                row = normalization[source, inner_high]
                if inner_high != port["high"][phase]:
                    continue
                if row["low"][-1] != port["low"][phase]:
                    continue
                if clock[phase] and row["high_digits"][-1] != port["lag"][phase]:
                    continue
                if phase in guards and max(first[phase], second, third) < 10:
                    continue
                expected.append([destination, inner_high])
            assert restricted[source] == expected, (cut, source)
            assert len(expected) <= 1
        assert not verify_ranks(restricted, check["pruning"])
        assert len(check["phase_zero_returns"]) == len(starts)
        closed_seeds = []
        for seed, saved in zip(starts, check["phase_zero_returns"]):
            node = seed
            blocked = None
            for phase in range(period):
                assert nodes[node][0] == phase
                if not restricted[node]:
                    blocked = phase
                    break
                node = restricted[node][0][0]
            closed = blocked is None and node == seed
            expected = {
                "seed": seed,
                "blocked_phase": blocked,
                "final_node": node if blocked is None else None,
                "closed": closed,
            }
            assert saved == expected
            returns_checked += 1
            if closed:
                closed_seeds.append(seed)
        assert check["closed_seeds"] == closed_seeds == []
        assert check["candidate_count"] == 0
        phase_counts = [0] * period
        for source in survivors:
            for destination, _ in restricted[source]:
                if destination in survivors:
                    phase_counts[nodes[source][0]] += 1
        cut_reports.append({
            "cut": cut,
            "edge_choices": sum(map(len, restricted)),
            "core_to_core_zero_phases": [phase for phase, count in enumerate(phase_counts) if count == 0],
        })
    assert data["complete_candidate_count"] == 0
    assert data["candidate_artifacts"] == []

    # Project existing saved edges only; no new graph construction or pruning.
    phase = 80
    assert phase not in guards
    assert first[phase] == 9 and clock[phase] == 1
    assert by_phase[phase] == by_phase[phase + 1] == [[9, 9]]
    actual_ports = set()
    for source in survivors:
        if nodes[source][0] != phase:
            continue
        for destination, inner_high in edges[source]:
            if destination in survivors:
                row = normalization[source, inner_high]
                actual_ports.add((row["low"][-1], inner_high, row["high_digits"][-1]))
    assert actual_ports == {(0, 1, 0)}
    target_ports = [
        [port["low"][phase], port["high"][phase], port["lag"][phase]]
        for port in interfaces["interfaces"]
    ]
    assert target_ports == [[0, 0, 1], [0, 1, 2], [1, 1, 8], [1, 1, 3], [1, 0, 7]]
    assert all(tuple(port) not in actual_ports for port in target_ports)
    print(json.dumps({
        "result": "PASS",
        "nodes": len(nodes),
        "local_trials_checked": local_trials,
        "edge_choices": sum(map(len, edges)),
        "general_removed": data["pruning"]["removed"],
        "general_survivors": len(survivors),
        "rank_certificates_checked": 6,
        "deterministic_seed_returns_checked": returns_checked,
        "cuts": cut_reports,
        "phase80_actual_port": [0, 1, 0],
        "phase80_target_ports": target_ports,
        "phase80_guard_required": False,
        "scope": "Saved finite F3 certificate verification and projection only. No wider exterior or infinite orbit claim."
    }, indent=2))


if __name__ == "__main__":
    main()
