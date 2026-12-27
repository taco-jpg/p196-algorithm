"""Pinned Catalog literals and shared full-prefix propagation; inert on import."""
from __future__ import annotations
import json
from pathlib import Path
from seed100_common import STATES, read_exact, require

MAX_TRIE_NODES = 100_000
MAX_CATALOG_WORDS = 4_000

def checked_word(row):
    require(isinstance(row, list) and len(row) == 2, "complete catalog word")
    pairs, center = row
    require(isinstance(pairs, list) and len(pairs) <= 256, "complete bounded pair list")
    require(all(type(x) is int and 0 <= x <= 18 for x in pairs), "pair coefficients")
    require(center is None or (type(center) is int and 0 <= center <= 18 and center % 2 == 0),
            "canonical center; none differs from some0")
    return tuple(pairs), center

def load_catalog(scope_path, scope):
    path = Path(scope_path).resolve().parent / "catalog_rows.json"
    rows = json.loads(read_exact(path, scope["global_catalog"]["rows"], 4 * 1024 * 1024))
    require(rows["schema"] == "d64b-seed100-global-catalog-literal-rows-v1", "catalog schema")
    require(rows["catalog"] == scope["global_catalog"]["catalog_source"], "catalog source pin")
    require(rows["canonical_receipt"] == scope["global_catalog"]["canonical_receipt"], "accepted receipt")
    require(rows["counts"] == {"negative_batches": 69, "implication_batches": 37,
                              "negative_words": 1491, "implication_edges": 877}, "entire catalog")
    require(rows["seed_acceptance_premise"] is False and rows["physical_orbit_evaluation"] == 0,
            "seed-independent saved authority")
    require(len(rows["negative_words"]) == 1491 and len(rows["implication_edges"]) == 877,
            "complete literal rows")
    negatives = [checked_word(w) for w in rows["negative_words"]]
    implications = []
    for e in rows["implication_edges"]:
        require(isinstance(e, list) and len(e) == 2, "complete implication")
        implications.append((checked_word(e[0]), checked_word(e[1])))
    return negatives, implications

def add_catalog_trie(encoder, spool, folded, scope_path, scope, seed_pairs, seed_center):
    negatives, implications = load_catalog(scope_path, scope)
    seed = checked_word([list(seed_pairs), 2 * seed_center])
    prefixes, prefix_ids, edges, words, word_ids = [()], {(): 0}, [], [], {}

    def intern(word):
        pairs, center = word
        current, parent = (), 0
        for letter in pairs:
            current = current + (letter,)
            if current not in prefix_ids:
                require(len(prefixes) < MAX_TRIE_NODES, "node cap; no truncation")
                child = len(prefixes)
                prefix_ids[current] = child
                prefixes.append(current)
                edges.append((parent, letter, child))
            parent = prefix_ids[current]
        if word not in word_ids:
            require(len(words) < MAX_CATALOG_WORDS, "word cap; no truncation")
            word_ids[word] = len(words)
            words.append((parent, center))
        return word_ids[word]

    negative_ids = [intern(w) for w in negatives]
    implication_ids = [(intern(a), intern(b)) for a, b in implications]
    seed_id = intern(seed)

    def atom(*key):
        value = encoder.pool.id(key)
        require(value <= 2_000_000, "same variable cap")
        return value

    def trace(node, state):
        return atom("catalog_path", node, state)

    def accepts(word_id):
        return atom("catalog_accept", word_id)

    # Each node denotes one full prefix, shared across all endpoints.
    before = spool.count
    for node in range(len(prefixes)):
        row = [trace(node, q) for q in range(STATES)]
        spool.append(row)
        for q in range(STATES):
            for r in range(q + 1, STATES):
                spool.append([-row[q], -row[r]])
    spool.append([trace(0, 0)])
    for parent, letter, child in edges:
        for q in range(STATES):
            for r in range(STATES):
                spool.append([-trace(parent, q), -encoder.d(q, letter, r), trace(child, r)])
    # Both directions of acceptance at the uniquely selected trace state.
    for word_id, (node, center) in enumerate(words):
        end = folded.E if center is None else folded.C(center // 2)
        for q in range(STATES):
            spool.append([-trace(node, q), -accepts(word_id), encoder.f(q, end)])
            spool.append([-trace(node, q), accepts(word_id), -encoder.f(q, end)])
    trace_rows = spool.count - before
    for word_id in negative_ids:
        spool.append([-accepts(word_id)])
    for source, target in implication_ids:
        spool.append([-accepts(source), accepts(target)])
    spool.append([accepts(seed_id)])
    return {
        "schema": "d64b-seed100-catalog-prefix-trie-v1",
        "prefixes": [list(p) for p in prefixes],
        "edges": [list(e) for e in edges],
        "words": [[node, center] for node, center in words],
        "negative_word_ids": negative_ids,
        "implication_word_ids": [list(e) for e in implication_ids],
        "seed_word_id": seed_id,
        "prefix_nodes": len(prefixes), "prefix_edges": len(edges),
        "unique_words": len(words), "trace_clause_count": trace_rows,
        "negative_unit_count": len(negative_ids),
        "implication_clause_count": len(implication_ids), "seed_unit_count": 1,
        "catalog_rows": scope["global_catalog"]["rows"],
        "seed_pairs": list(seed_pairs), "seed_center_coefficient": 2 * seed_center,
        "catalog_center_conversion": "nonnull even coefficient divided by2 once at terminal lookup",
        "original_seed_required": False, "orbit_steps": 0, "solver_calls": 0
    }

def check_catalog_candidate(candidate, scope_path, scope):
    negatives, implications = load_catalog(scope_path, scope)
    delta, finals = candidate["delta"], candidate["accept"]

    def accepted(word):
        pairs, center = word
        state = 0
        for letter in pairs:
            state = delta[state][letter]
        slot = 0 if center is None else center // 2 + 1
        return finals[state][slot]

    for word in negatives:
        require(accepted(word) is False, "saved global negative")
    for source, target in implications:
        require(not accepted(source) or accepted(target), "saved global implication")
    return {"negative_words_checked": len(negatives),
            "implications_checked": len(implications),
            "catalog_rows": scope["global_catalog"]["rows"],
            "orbit_steps": 0, "solver_calls": 0}
