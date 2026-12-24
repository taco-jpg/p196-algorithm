#!/usr/bin/env python3
"""Static comparison of the three frozen head117 public types and audit examples.

This program reads text only. It never invokes Lean, a checker, a solver, or a
shell subprocess. It preserves logical grouping and merely erases unused names
of proposition binders when converting declaration binders to implication form.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
INPUT = ROOT.parent / "source_inputs"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth"
SOURCE_PIN = "f618453e5881e9ec0d432a003a3f24d268d64f3c5131df7956ed6b6455d401d6"
AUDIT_PIN = "7035a695b52d45529fcdf861ea3c6e46c59eba1af48d1549a61f793cfe84c170"
EXPECTED = [
    "three_step_head117_initial_nongrowth",
    "canonical_head117_three_step_initial_nongrowth",
    "actual196_head117_prior_first_nongrowth",
]

def identity(path):
    b = path.read_bytes()
    return {
        "path": str(path),
        "bytes": len(b),
        "sha256": hashlib.sha256(b).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(b)).encode() + b"\0" + b
        ).hexdigest(),
        "text": b.decode("utf-8"),
    }

def tokens(text):
    # Exact nonwhitespace tokens; no parenthesis erasure or predicate rewriting.
    return re.findall(r"[\w']+|[^\s]", text)

def parse_header(rest):
    """Read leading explicit parenthesized binders followed by the result colon."""
    s = rest.strip()
    binders = []
    while s.startswith("("):
        depth = 0
        end = None
        for pos, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end = pos
                    break
        if end is None:
            raise ValueError("Unbalanced declaration binder")
        inner = s[1:end]
        names, sep, typ = inner.partition(":")
        if not sep:
            raise ValueError("Untyped declaration binder")
        binders.append({
            "names": names.strip().split(),
            "type": typ.strip(),
            "literal": s[:end + 1],
        })
        s = s[end + 1:].lstrip()
    if not s.startswith(":"):
        raise ValueError("Missing declaration result colon")
    return binders, s[1:].strip()

source = identity(INPUT / "OuterElevenSevenPriorNongrowth.lean.txt")
audit = identity(INPUT / "ImportedAudit.lean.txt")
assert source["sha256"] == SOURCE_PIN and source["bytes"] == 8116
assert audit["sha256"] == AUDIT_PIN and audit["bytes"] == 1191
s, a = source["text"], audit["text"]
status = json.loads((INPUT / "STATUS.json").read_text())
public = list(re.finditer(r"(?m)^theorem\s+([A-Za-z0-9_']+)\b", s))
assert [m.group(1) for m in public] == EXPECTED
examples = re.findall(
    r"(?ms)^example\s*:\s*(.*?)\s*:=\s*([A-Za-z0-9_.']+)\s*(?=^example|^#print|\Z)",
    a,
)
assert len(examples) == 3

records = []
for match, (audit_type, audit_term) in zip(public, examples):
    name = match.group(1)
    stop = s.index(":=", match.end())
    header = s[match.start():stop].rstrip()
    binders, result_type = parse_header(s[match.end():stop])
    data, premises, proposition_names = [], [], []
    seen_proposition = False
    for binder in binders:
        typ_tokens = tokens(binder["type"])
        is_data = typ_tokens in [["Nat"], ["Nat", "→", "Nat"]]
        if is_data:
            assert not seen_proposition, "Unexpected interleaved data binder"
            data.append(binder)
        else:
            seen_proposition = True
            premises.append(binder)
            proposition_names.extend(binder["names"])
    # Turning named hypotheses into arrows is valid here because their names
    # do not occur in later hypothesis types or in the conclusion.
    used_identifiers = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", result_type))
    for p in premises:
        used_identifiers.update(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", p["type"]))
    assert not (set(proposition_names) & used_identifiers)
    expanded = "∀ " + " ".join(b["literal"] for b in data) + ",\n    "
    expanded += " →\n    ".join([p["type"] for p in premises] + [result_type])
    record = {
        "name": name,
        "fully_qualified_name": MODULE + "." + name,
        "source_header_exact": header,
        "data_binders": data,
        "premise_binders": premises,
        "result_type_exact": result_type,
        "expanded_exported_type": expanded,
        "imported_example_type_exact": audit_type,
        "imported_example_term": audit_term,
        "unused_proposition_binder_names": proposition_names,
        "type_tokens_exactly_equal": tokens(expanded) == tokens(audit_type),
        "audit_term_matches_endpoint": audit_term == name,
    }
    assert record["type_tokens_exactly_equal"], name
    assert record["audit_term_matches_endpoint"], name
    records.append(record)

source_queries = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", s)
audit_queries = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", a)
source_imports = re.findall(r"(?m)^import\s+(\S+)\s*$", s)
audit_imports = re.findall(r"(?m)^import\s+(\S+)\s*$", a)
checks = {
    "source_identity_matches_pin": True,
    "audit_identity_matches_pin": True,
    "exactly_three_public_theorems": len(public) == 3,
    "exactly_three_imported_examples": len(examples) == 3,
    "public_names_match_status": status["endpoints"] == EXPECTED,
    "source_axiom_queries_exact_order": source_queries == EXPECTED,
    "imported_axiom_queries_exact_order": audit_queries == EXPECTED,
    "all_complete_types_match_without_grouping_change": all(
        r["type_tokens_exactly_equal"] for r in records
    ),
    "each_example_uses_corresponding_theorem": all(
        r["audit_term_matches_endpoint"] for r in records
    ),
    "sole_source_import_is_original_prefix": source_imports == [
        "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
    ],
    "audit_imports_only_current_module": audit_imports == [MODULE],
    "source_namespace_is_exact_module": re.findall(
        r"(?m)^namespace\s+(\S+)\s*$", s
    ) == [MODULE],
    "audit_opens_exact_module": (
        "open " + MODULE
    ) in a.splitlines(),
    "status_remains_source_only_uncompiled": (
        status["status"] == "SOURCE_ONLY_UNCOMPILED"
        and status["compilation"] == "PENDING"
        and status["kernel_replay"] == "PENDING"
    ),
}
assert all(checks.values()), checks
output = {
    "schema": "p196-head117-full-type-comparison-v1",
    "status": "PASS_STATIC_TEXT_COMPARISON_NATIVE_PENDING",
    "immutable_commit": "041e67c93c9a85697392f5a7bf9879bcd9965013",
    "method": "Exact token comparison after converting unused proposition binder names to arrows; no logical regrouping, predicate replacement, or proof execution.",
    "source": {k: v for k, v in source.items() if k != "text"},
    "audit": {k: v for k, v in audit.items() if k != "text"},
    "module": MODULE,
    "records": records,
    "source_print_axioms": source_queries,
    "imported_print_axioms": audit_queries,
    "source_check_directives": len(re.findall(r"(?m)^#check\b", s)),
    "imported_check_directives": len(re.findall(r"(?m)^#check\b", a)),
    "private_helper_count": len(re.findall(r"(?m)^private theorem\b", s)),
    "source_imports": source_imports,
    "audit_imports": audit_imports,
    "checks": checks,
    "native_invocations": 0,
    "proof_verification": "Not performed; all three new endpoints remain uncompiled.",
}
target = ROOT / "exported_types.json"
target.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n")
b = target.read_bytes()
print(json.dumps({
    "status": output["status"],
    "path": str(target),
    "bytes": len(b),
    "sha256": hashlib.sha256(b).hexdigest(),
    "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
    "checks": checks,
}, ensure_ascii=False, indent=2))

