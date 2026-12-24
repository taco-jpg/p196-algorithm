#!/usr/bin/env python3
"""Bounded exact regular preimages for SevenColumn.LongCompatible.

The carry equations and terminal conditions are copied from the mathematical
constructors, not from the physical folded-word centre conditions.
Subset construction / partition refinement follow the existing N02 utility
(Git blob07e10df0b026cf33616f8d167396de72df3b1cf4), adapted with resource
checks, complete intermediate receipts, and canonical quotient numbering.
This module has no top-level search, inverse-row query, or sampled-width loop.
"""
from collections import deque
from dataclasses import dataclass
import gzip
import hashlib
import json
from pathlib import Path
import time

ALPHABET = 19


class LimitReached(RuntimeError):
    def __init__(self, reason, phase, snapshot):
        super().__init__(reason)
        self.reason, self.phase, self.snapshot = reason, phase, snapshot


@dataclass
class Limits:
    nfa_states: int = 20000
    nfa_edges: int = 200000
    dfa_subsets: int = 4096
    layer_seconds: float = 30.0
    total_seconds: float = 120.0


class Budget:
    def __init__(self, limits=None):
        self.limits = limits or Limits()
        self.total_start = time.monotonic()
        self.layer_start = self.total_start

    def begin_layer(self):
        self.layer_start = time.monotonic()

    def check(self, phase, snapshot):
        now = time.monotonic()
        if now - self.total_start > self.limits.total_seconds:
            raise LimitReached("total wall-time cap", phase, snapshot)
        if now - self.layer_start > self.limits.layer_seconds:
            raise LimitReached("layer wall-time cap", phase, snapshot)


@dataclass
class DFA:
    initial: int
    finals: set
    table: list

    def go(self, state, symbol):
        return self.table[state][symbol]

    def accepts(self, word):
        q = self.initial
        for a in word:
            q = self.go(q, a)
        return q in self.finals

    def record(self):
        return {"kind": "complete_dfa", "initial": self.initial,
                "finals": sorted(self.finals), "table": self.table}

    @classmethod
    def from_record(cls, obj):
        assert obj["kind"] == "complete_dfa"
        return cls(obj["initial"], set(obj["finals"]), obj["table"])


@dataclass
class NFA:
    initial: int
    finals: set
    states: list
    table: list

    def record(self):
        return {"kind": "nfa", "initial": self.initial,
                "finals": sorted(self.finals), "states": self.states,
                "table": [[sorted(x) for x in row] for row in self.table]}


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True,
                                    separators=(",", ":")).encode()).hexdigest()


def save_record(directory, name, obj):
    """Preserve the complete exact JSON using deterministic gzip."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    packed = gzip.compress(raw, mtime=0)
    path = directory / (name + ".json.gz")
    path.write_bytes(packed)
    return {"file": path.name, "json_bytes": len(raw), "gzip_bytes": len(packed),
            "json_sha256": hashlib.sha256(raw).hexdigest(),
            "gzip_sha256": hashlib.sha256(packed).hexdigest()}


def coaccessible_dfa(d, budget):
    """States with a finite suffix to a final state; this is exact pruning."""
    reverse = [[] for _ in d.table]
    for q, row in enumerate(d.table):
        budget.check("target coaccessibility", {"cursor": q})
        for r in row:
            reverse[r].append(q)
    keep = set(d.finals)
    todo = list(sorted(keep))
    cursor = 0
    while cursor < len(todo):
        budget.check("target coaccessibility", {"cursor": cursor, "todo": todo})
        for q in reverse[todo[cursor]]:
            if q not in keep:
                keep.add(q)
                todo.append(q)
        cursor += 1
    return keep


def preimage_nfa(target, budget):
    """Recognize {s | exists p accepted by target, LongCompatible p s}.

    State tags:
      2,q           = special first-letter root;
      0,q,x,y       = NoOverflow target-DFA state and two carries;
      1,q,prev,x,y  = OverflowTail target-DFA state, previous source, carries.
    NoOverflow EOF is unrestricted. Overflow EOF requires a high-inlet witness.
    """
    live_target = coaccessible_dfa(target, budget)
    states = [(2, target.initial)]
    ids = {states[0]: 0}
    table = [[set() for _ in range(ALPHABET)]]
    finals = set()
    edge_count = 0

    def accepting(s):
        if s[0] == 0:
            return s[1] in target.finals
        if s[0] == 1:
            _, q, prev, _x, y = s
            return q in target.finals and any((prev + z) // 10 == y for z in (0, 1))
        return False

    def nxt(s, a):
        if s[0] == 2:
            if a == 0:
                return []
            q = s[1]
            out = []
            for z in (0, 1):
                if (a + z) // 10 == 0:
                    v = a % 10 + (a + z) % 10
                    q2 = target.go(q, v)
                    if q2 in live_target:
                        out.append((0, q2, a // 10, z))
            q2 = target.go(q, 1 + a % 10)
            if q2 in live_target:
                out.append((1, q2, a, a // 10, 1))
            return out
        if s[0] == 0:
            _, q, x, y = s
            return [(0, q2, (a + x) // 10, z)
                    for z in (0, 1) if (a + z) // 10 == y
                    for q2 in [target.go(q, (a + x) % 10 + (a + z) % 10)]
                    if q2 in live_target]
        _, q, prev, x, y = s
        return [(1, q2, a, (a + x) // 10, z)
                for z in (0, 1) if (prev + z) // 10 == y
                for q2 in [target.go(q, (a + x) % 10 + (prev + z) % 10)]
                if q2 in live_target]

    cursor_state, cursor_letter = 0, 0

    def snapshot():
        return {"complete": False, "cursor": {"state": cursor_state, "letter": cursor_letter},
                "target": target.record(), "live_target": sorted(live_target),
                "automaton": NFA(0, finals, states, table).record(),
                "labelled_edge_count": edge_count}

    while cursor_state < len(states):
        for cursor_letter in range(ALPHABET):
            # Snapshot generation is cheap unless a limit actually fires.
            now = time.monotonic()
            if (now - budget.total_start > budget.limits.total_seconds or
                    now - budget.layer_start > budget.limits.layer_seconds):
                budget.check("inverse product", snapshot())
            dests = sorted(set(nxt(states[cursor_state], cursor_letter)))
            new = [s for s in dests if s not in ids]
            if len(states) + len(new) > budget.limits.nfa_states:
                raise LimitReached("NFA state cap", "inverse product", snapshot())
            if edge_count + len(dests) > budget.limits.nfa_edges:
                raise LimitReached("NFA labelled-transition cap", "inverse product", snapshot())
            for s in new:
                ids[s] = len(states)
                states.append(s)
                table.append([set() for _ in range(ALPHABET)])
                if accepting(s):
                    finals.add(ids[s])
            table[cursor_state][cursor_letter] = {ids[s] for s in dests}
            edge_count += len(dests)
        cursor_state += 1
    return NFA(0, finals, states, table), {
        "reachable_states": len(states), "labelled_edges": edge_count,
        "live_target_states": len(live_target), "complete": True,
    }


def trim_nfa(nfa, budget):
    reverse = [set() for _ in nfa.states]
    for q, row in enumerate(nfa.table):
        budget.check("NFA trim", {"cursor": q})
        for dests in row:
            for r in dests:
                reverse[r].add(q)
    keep = set(nfa.finals)
    todo = list(sorted(keep))
    cursor = 0
    while cursor < len(todo):
        budget.check("NFA trim", {"cursor": cursor, "todo": todo})
        for q in sorted(reverse[todo[cursor]]):
            if q not in keep:
                keep.add(q)
                todo.append(q)
        cursor += 1
    if nfa.initial not in keep:
        return NFA(0, set(), [nfa.states[nfa.initial]],
                   [[set() for _ in range(ALPHABET)]]), [nfa.initial]
    order = sorted(keep)
    ids = {old: new for new, old in enumerate(order)}
    return NFA(ids[nfa.initial], {ids[q] for q in nfa.finals},
               [nfa.states[q] for q in order],
               [[{ids[r] for r in dests if r in keep} for dests in nfa.table[q]]
                for q in order]), order


def determinize(nfa, budget):
    subsets = [frozenset([nfa.initial])]
    ids = {subsets[0]: 0}
    table = [[None] * ALPHABET]
    finals = {0} if subsets[0] & nfa.finals else set()
    cursor_state, cursor_letter = 0, 0

    def snapshot():
        return {"complete": False, "cursor": {"state": cursor_state, "letter": cursor_letter},
                "subsets": [sorted(s) for s in subsets], "initial": 0,
                "finals": sorted(finals), "table": table}

    while cursor_state < len(subsets):
        for cursor_letter in range(ALPHABET):
            now = time.monotonic()
            if (now - budget.total_start > budget.limits.total_seconds or
                    now - budget.layer_start > budget.limits.layer_seconds):
                budget.check("subset construction", snapshot())
            nxt = frozenset(r for q in subsets[cursor_state]
                            for r in nfa.table[q][cursor_letter])
            if nxt not in ids:
                if len(subsets) >= budget.limits.dfa_subsets:
                    raise LimitReached("DFA subset cap", "subset construction", snapshot())
                ids[nxt] = len(subsets)
                subsets.append(nxt)
                table.append([None] * ALPHABET)
                if nxt & nfa.finals:
                    finals.add(ids[nxt])
            table[cursor_state][cursor_letter] = ids[nxt]
        cursor_state += 1
    return DFA(0, finals, table), {
        "complete": True, "subsets": [sorted(s) for s in subsets],
        "initial": 0, "finals": sorted(finals), "table": table,
    }


def minimize(d, budget):
    """N02 partition refinement, with bounds and canonical reachable numbering."""
    blocks = [set(range(len(d.table))) - d.finals, set(d.finals)]
    blocks = [part for part in blocks if part]
    rounds = 0
    while True:
        budget.check("DFA refinement", {"blocks": [sorted(p) for p in blocks], "rounds": rounds})
        classes = [-1] * len(d.table)
        for i, part in enumerate(blocks):
            for q in part:
                classes[q] = i
        refined = []
        for part in blocks:
            bins = {}
            for q in sorted(part):
                signature = tuple(classes[r] for r in d.table[q])
                bins.setdefault(signature, set()).add(q)
            refined.extend(bins.values())
        rounds += 1
        if len(refined) == len(blocks):
            break
        blocks = refined
    quotient = [[classes[r] for r in d.table[min(part)]] for part in blocks]
    qfinals = {classes[q] for q in d.finals}
    qinitial = classes[d.initial]
    order = [qinitial]
    canonical = {qinitial: 0}
    for q in order:
        for r in quotient[q]:
            if r not in canonical:
                canonical[r] = len(order)
                order.append(r)
    result = DFA(0, {canonical[q] for q in qfinals},
                 [[canonical[r] for r in quotient[q]] for q in order])
    return result, {
        "rounds": rounds, "original_state_to_quotient": [canonical[c] for c in classes],
        "quotient_classes": [[q for q, c in enumerate(classes) if c == old]
                             for old in order],
    }


def shortest(d, budget):
    """An exact language-emptiness check, with one accepted-word witness."""
    todo = deque([d.initial])
    parent = {d.initial: None}
    while todo:
        q = todo.popleft()
        budget.check("DFA emptiness", {"cursor_state": q, "discovered": len(parent)})
        if q in d.finals:
            word = []
            while parent[q] is not None:
                q, a = parent[q]
                word.append(a)
            return list(reversed(word))
        for a, r in enumerate(d.table[q]):
            if r not in parent:
                parent[r] = (q, a)
                todo.append(r)
    return None


def prefix_star_suffix(prefix, loop_symbol, suffixes):
    """NFA for prefix ++ [loop_symbol]^m ++ suffix, m>=0, suffix in suffixes.

    This generic constructor does not run any inverse layer. It is exposed for
    the separately owned A-family work.
    """
    states = [("prefix", i) for i in range(len(prefix) + 1)]
    table = [[set() for _ in range(ALPHABET)] for _ in states]
    for i, a in enumerate(prefix):
        table[i][a].add(i + 1)
    hub = len(prefix)
    table[hub][loop_symbol].add(hub)
    finals = set()
    for j, suffix in enumerate(suffixes):
        q = hub
        for i, a in enumerate(suffix):
            r = len(states)
            states.append(("suffix", j, i))
            table.append([set() for _ in range(ALPHABET)])
            table[q][a].add(r)
            q = r
        finals.add(q)
    return NFA(0, finals, states, table)


def run_layers(seed, directory, *, label, first_inverse_depth, layers=6, limits=None, provenance=None):
    """Run bounded exact regular-language layers, saving every intermediate.

    seed is an NFA; first_inverse_depth is a provenance label, not a
    computational assumption. No source trajectory is generated here.
    """
    if not 0 <= layers <= 6:
        raise ValueError("This prototype is limited to six new layers")
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    budget = Budget(limits)
    records = []
    current_name = "seed"
    receipt = {
        "status": "RUNNING_COMPUTATIONAL_ONLY", "label": label,
        "scope": "Exact LongCompatible regular preimages; short ordinary crossings excluded",
        "limits": vars(budget.limits), "new_layer_limit": layers,
        "seed_inverse_depth": first_inverse_depth, "provenance": provenance,
        "layers": [], "artifacts": records,
        "lean_verification": "Semantic contract source pending compilation; no numeric certificate accepted",
    }

    def checkpoint():
        (directory / "STATUS.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def saved(name, value):
        record = save_record(directory, name, value)
        records.append(record)
        checkpoint()
        return record

    try:
        saved("seed_nfa", seed.record())
        seed_dfa, subsets = determinize(seed, budget)
        saved("seed_subset_construction", subsets)
        current, quotient = minimize(seed_dfa, budget)
        saved("seed_minimization", quotient)
        saved("seed_dfa", current.record())
        seen = {digest(current.record()): (first_inverse_depth, current.record())}
        seed_witness = shortest(current, budget)
        receipt["seed_summary"] = {"nfa_states": len(seed.states), "dfa_states": len(current.table),
                                   "shortest_word": seed_witness}
        checkpoint()
        for step in range(1, layers + 1):
            budget.begin_layer()
            depth = first_inverse_depth + step
            current_name = "depth_" + str(depth)
            raw, counts = preimage_nfa(current, budget)
            saved(current_name + "_product", {"complete": True, "counts": counts,
                                              "automaton": raw.record()})
            trimmed, old_ids = trim_nfa(raw, budget)
            saved(current_name + "_trimmed", {"raw_state_indices": old_ids,
                                              "automaton": trimmed.record()})
            deterministic, subset_record = determinize(trimmed, budget)
            saved(current_name + "_subsets", subset_record)
            minimized, quotient = minimize(deterministic, budget)
            saved(current_name + "_minimization", quotient)
            saved(current_name + "_dfa", minimized.record())
            witness = shortest(minimized, budget)
            key = digest(minimized.record())
            summary = {"inverse_depth": depth, **counts,
                       "trimmed_nfa_states": len(trimmed.states),
                       "determinized_states": len(deterministic.table),
                       "minimal_dfa_states": len(minimized.table),
                       "canonical_dfa_sha256": key, "shortest_word": witness,
                       "elapsed_seconds": time.monotonic() - budget.layer_start}
            receipt["layers"].append(summary)
            print(json.dumps(summary), flush=True)
            if witness is None:
                receipt["status"] = "EMPTY_LANGUAGE_COMPUTED"
                receipt["empty_at_inverse_depth"] = depth
                receipt["total_elapsed_seconds"] = time.monotonic() - budget.total_start
                checkpoint()
                return receipt
            if key in seen:
                earlier_depth, earlier_table = seen[key]
                assert earlier_table == minimized.record()
                receipt["status"] = "EXACT_DFA_REPETITION_COMPUTED"
                receipt["repeat"] = {"earlier_depth": earlier_depth, "later_depth": depth,
                                     "full_tables_equal": True}
                receipt["total_elapsed_seconds"] = time.monotonic() - budget.total_start
                checkpoint()
                return receipt
            seen[key] = (depth, minimized.record())
            current = minimized
            checkpoint()
        receipt["status"] = "BOUNDED_NONEMPTY_LAYERS_ONLY"
    except LimitReached as exc:
        saved(current_name + "_partial_" + exc.phase.replace(" ", "_"),
              {"reason": exc.reason, "phase": exc.phase, "partial": exc.snapshot})
        receipt["status"] = "UNKNOWN_RESOURCE_CAP"
        receipt["stop"] = {"reason": exc.reason, "phase": exc.phase,
                           "layer": current_name, "partial_preserved": True}
    receipt["total_elapsed_seconds"] = time.monotonic() - budget.total_start
    checkpoint()
    return receipt
