"""Summarize archived search records and check that their table identities are distinct."""
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "sixth-state"))
from guards import canonical, rows

RECIPES = ("residue5", "residue6", "overlay5", "overlay6", "batch6", "length6", "length-batch6")


def read_records(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def summarize(root):
    earlier_sizes = set()
    previous = root.parent / "sparse-products"
    for trial in ("4", "5", "5-adaptive"):
        with lzma.open(previous / f"trial-{trial}" / "models.jsonl.xz", "rt") as stream:
            earlier_sizes.update(json.loads(line)[0]["states"] for line in stream)
    digests = set()
    refinements = {}
    for name in RECIPES:
        records = read_records(root / name / "records.jsonl")
        keys = {record["sha256"] for record in records}
        assert len(keys) == len(records) and digests.isdisjoint(keys)
        digests.update(keys)
        refutations = Counter(record["status"] for record in records)
        counts = [record["states"] for record in records]
        assert earlier_sizes.isdisjoint(counts)
        refinements[name] = {
            "states": [min(counts), max(counts)],
            "outcomes": dict(sorted(refutations.items())),
            "literal_witnesses": sum(len(record.get("proofs", [])) + ("proof" in record)
                                    for record in records),
        }

    seen = set()
    groups = {}
    for i in range(5):
        group = root / f"prefix-{i}"
        config = json.loads((group / "config.json").read_text())
        literals = Counter()
        blocked = 0
        with lzma.open(group / "models.jsonl.xz", "rt") as stream:
            for line in stream:
                model, report = json.loads(line)
                model = json.loads(model)
                key = canonical(model["transition"])[0]
                assert key not in seen and len(key) == 50
                seen.add(key)
                blocked += sum(1 for _ in rows(report))
                if model.get("joint") is not None:
                    literals.update([sum(len(op) == 2 for op in model["joint"][1])])
        status, rounds, variables, clauses, digest = (group / "results.log").read_text().splitlines()[-1].split()
        assert len(digest) == 64
        groups[str(i)] = {
            "histories": len(config["labels"]),
            "separations": len(json.loads((group / "separations.json").read_text())),
            "literal_witnesses": blocked,
            "trace_equality_counts": dict(sorted(literals.items())),
            "next_position": dict(status=status, models=int(rounds), variables=int(variables),
                                  clauses=int(clauses), sha256=digest),
        }
    return dict(refinements=refinements, transition_tables=len(digests), prefix_groups=groups,
                prefix_tables=len(seen))


if __name__ == "__main__":
    print(json.dumps(summarize(HERE), indent=2))
