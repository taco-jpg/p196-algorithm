"""Exact inventory parser from reviewed native driver e416a3b3; no native calls."""
import re

def parse_axiom_inventory(output):
    """Parse both Lean inventory forms and reject any unparsed output."""
    pattern = re.compile(
        r"^'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|"
        r"does not depend on any axioms)[ \t]*(?:\n|$)", re.M)
    inventories = []
    cursor = 0
    for match in pattern.finditer(output):
        assert not output[cursor:match.start()].strip(), 'Unparsed axiom audit output'
        raw = match.group(2)
        axioms = [] if raw is None or not raw.strip() else [v.strip() for v in raw.split(',')]
        assert all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', v) for v in axioms), 'Malformed axiom list'
        assert len(axioms) == len(set(axioms)), 'Duplicate axiom in inventory'
        inventories.append((match.group(1), axioms))
        cursor = match.end()
    assert not output[cursor:].strip(), 'Unparsed axiom audit output'
    return inventories
