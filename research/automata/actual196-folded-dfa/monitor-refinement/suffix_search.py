"""Search sparse products with a suffix automaton on projected edges."""
import argparse
import json
from pathlib import Path
import lzma
import mmap
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "trace-refinements"
sys.path.insert(0, str(PRIOR))
from residue import (actual, check_proof, direct_collisions, emitter, equality_run,
                     fold, generate_negatives, ordinary, projection, seed_hints, step)


def edge_path(table, word):
    path = []
    q = 0
    for symbol in word[:-1]:
        edge = 19*q + ord(symbol)-97
        path.append(edge)
        q = table[edge]
    return path


def distinguish(table, left, right, policy):
    a, b = edge_path(table, left), edge_path(table, right)
    same = 0
    for x, y in zip(reversed(a), reversed(b)):
        if x != y:
            break
        same += 1
    assert a != b
    longer = [path[-same-1:] for path in (b, a) if len(path) > same]
    if policy == "directed":
        longer = longer[:1]
    return {(path[0] // 19, "".join(chr(97 + edge % 19) for edge in path)) for path in longer}


def witnesses(proof):
    index, _, *path = proof.split()
    current = actual[int(index)]
    for word in path:
        if word != current:
            yield current, word
        current = fold(step(ordinary(word)))


def learned_from(table, proofs, policy):
    result = set()
    for proof in proofs:
        for a, b in witnesses(proof):
            result.update(distinguish(table, a, b, policy))
    return result


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def experiment(args):
    config = json.loads(args.config.read_text())
    base = args.work / "base"
    level = config["level"]
    path = base / f"filter{level}.dfa"
    table = projection(path)
    args.trial.mkdir(parents=True, exist_ok=True)
    previous = sorted(PRIOR.glob("*/records.jsonl"))
    files = {p.parent.name:p for p in previous}
    known = {row["sha256"] for p in previous + args.history for row in read_jsonl(p)}
    earlier_sizes = set()
    for archive in sorted((HERE.parent / "sparse-products").glob("trial-*/models.jsonl.xz")):
        with lzma.open(archive, "rt") as stream:
            earlier_sizes.update(json.loads(line)[0]["states"] for line in stream)
    hints = set(seed_hints(base, level))
    seed_proofs = []
    for name in config["initial"]:
        for row in read_jsonl(files[name]):
            seed_proofs.extend(row.get("proofs", ()))
            if "proof" in row:
                seed_proofs.append(row["proof"])
    hints.update(w.split()[-1] for w in seed_proofs)
    policy = config["policy"]
    patterns = learned_from(table, seed_proofs, policy)
    negatives = generate_negatives(config["pairs"], config["depth"])
    records = args.trial / "records.jsonl"
    replay = args.mode == "replay"
    expected = read_jsonl(records) if replay else []
    if not replay:
        assert not records.exists()
    assert expected or not replay
    last_pairs = []
    for index in range(len(expected) if replay else config["rounds"]):
        recipe = args.trial / "patterns"
        recipe.write_text("".join(f"{q} {word}\n" for q, word in sorted(patterns)))
        n, sha, binary = emitter(args.native, path, recipe, args.trial)
        with binary.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as matrix:
            assert all(equality_run(matrix, a) != equality_run(matrix, b) for a, b in last_pairs)
        row = dict(round=index, states=n, patterns=len(patterns), sha256=sha)
        if n <= len(table)//19 or sha in known or n in earlier_sizes:
            row.update(status="DUPLICATE")
        elif collisions := direct_collisions(binary, negatives, config["terms"]):
            row.update(status="BATCH_REFUTED", proofs=collisions)
        elif replay and not args.full:
            row.update({k:v for k,v in expected[index].items() if k in ("status", "proof")})
        else:
            hint_file = args.trial / "hints"
            hint_file.write_text("".join(w+"\n" for w in sorted(hints)))
            try:
                stdout = subprocess.check_output([args.native, "check", str(path), str(recipe),
                    str(hint_file), str(config["terms"]), str(config["cap"])],
                    timeout=config["seconds"], text=True)
            except subprocess.TimeoutExpired:
                row.update(status="TIMEOUT")
            else:
                head, *lines = stdout.splitlines()
                if head.startswith("REFUTED "):
                    row.update(status="REFUTED", proof=head[8:])
                else:
                    assert head in ("INCOMPLETE", "EXACT_COMPLETION")
                    row.update(status=head)
                    if head == "EXACT_COMPLETION":
                        (args.trial / "candidate.dfa").write_text("\n".join(lines)+"\n")
        if replay:
            assert row == expected[index]
        else:
            with records.open("a") as stream:
                stream.write(json.dumps(row,separators=(",",":"))+"\n")
        known.add(sha)
        proofs = row.get("proofs", [])
        if "proof" in row:
            proofs = [row["proof"]]
        print(index, n, len(patterns), sha, row["status"], len(proofs), flush=True)
        if not proofs:
            break
        for proof in proofs:
            check_proof({"status":"REFUTED", "proof":proof}, binary)
            hints.add(proof.split()[-1])
        last_pairs = [pair for proof in proofs for pair in witnesses(proof)]
        extra = learned_from(table, proofs, policy) - patterns
        assert extra, "Every checked path needs a new separation"
        patterns.update(extra)
    recipe.write_text("".join(f"{q} {word}\n" for q, word in sorted(patterns)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("search", "replay"))
    parser.add_argument("work", type=Path)
    parser.add_argument("trial", type=Path)
    parser.add_argument("config", type=Path)
    parser.add_argument("--native", required=True)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--history", type=Path, nargs="*", default=[])
    experiment(parser.parse_args())
