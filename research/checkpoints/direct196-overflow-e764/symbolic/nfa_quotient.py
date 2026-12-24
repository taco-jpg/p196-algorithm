"""Exact strong-bisimulation quotient of an epsilon-free NFA.

This adapts the existing N02 partition refinement to sets of successor
classes. Every class is final-uniform and has identical successor-class
sets at every letter. The complete finite contract is checked again before
the quotient is returned; no language approximation is introduced.
"""
from longcompatible_nfa import ALPHABET, NFA


def bisimulation_quotient(nfa, budget):
    blocks = [set(range(len(nfa.states))) - nfa.finals, set(nfa.finals)]
    blocks = [p for p in blocks if p]
    rounds = 0
    while True:
        budget.check("NFA quotient refinement",
                     {"blocks": [sorted(p) for p in blocks], "rounds": rounds})
        classes = [-1] * len(nfa.states)
        for i, part in enumerate(blocks):
            for q in part:
                classes[q] = i
        refined = []
        for part in blocks:
            bins = {}
            for q in sorted(part):
                signature = tuple(tuple(sorted({classes[r] for r in dests}))
                                  for dests in nfa.table[q])
                bins.setdefault(signature, set()).add(q)
            refined.extend(bins.values())
        rounds += 1
        if len(refined) == len(blocks):
            break
        blocks = refined
    table = [[{classes[r] for r in dests} for dests in nfa.table[min(part)]]
             for part in blocks]
    finals = {classes[q] for q in nfa.finals}
    for q, row in enumerate(nfa.table):
        budget.check("NFA quotient contract", {"cursor": q, "classes": classes})
        assert (q in nfa.finals) == (classes[q] in finals)
        for a in range(ALPHABET):
            assert {classes[r] for r in row[a]} == table[classes[q]][a]
    quotient = NFA(classes[nfa.initial], finals,
                   [("bisimulation_class", i) for i in range(len(blocks))], table)
    return quotient, {
        "rounds": rounds, "class_of_original_state": classes,
        "classes": [sorted(p) for p in blocks],
        "final_uniformity_checked": True,
        "all_successor_class_sets_checked": True,
        "original_states": len(nfa.states), "quotient_states": len(blocks),
        "labelled_edges": sum(len(s) for row in table for s in row),
    }
