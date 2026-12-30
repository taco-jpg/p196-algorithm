"""Find and check obstructions for arbitrary bounded edge-suffix memory."""
import argparse
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from suffix_search import edge_path, projection, fold, ordinary, step


def orbit(terms):
    number = 196
    words = []
    for _ in range(terms):
        words.append(fold(number))
        number = step(number)
    return words


def suffix_bound(table, word, substitute):
    a, b = edge_path(table, word), edge_path(table, substitute)
    length = 0
    for x, y in zip(reversed(a), reversed(b)):
        if x != y:
            break
        length += 1
    return length


def check(table, words, record):
    source = words[record["index"]]
    word = record["substitute"]
    assert source != word and source[-1] == word[-1]
    a, b = edge_path(table, source), edge_path(table, word)
    assert a and b and table[a[-1]] == table[b[-1]]
    assert suffix_bound(table, source, word) == record["window"]
    number = ordinary(word)
    for _ in range(record["steps"]):
        number = step(number)
    assert number == int(record["palindrome"])
    assert str(number) == str(number)[::-1]


def palindrome_in(word, depth):
    number = ordinary(word)
    for steps in range(1, depth+1):
        number = step(number)
        digits = str(number)
        if digits == digits[::-1]:
            return steps, digits
    return None


def mutate(args):
    table = projection(args.table)
    words = orbit(args.terms)
    tested = 0
    found = {}
    for t, source in enumerate(words):
        src_edges = edge_path(table, source)
        last_cut = len(src_edges) - args.minimum
        if last_cut < 3:
            continue
        for start in (0, 1):
            q0 = src_edges[start] // 19
            for a, b in product(range(1 if start == 0 else 0, 19), range(19)):
                replacement = chr(97+a) + chr(97+b)
                if replacement == source[start:start+2]:
                    continue
                q = table[19*table[19*q0+a]+b]
                for i in range(start+2, last_cut+1):
                    if q == src_edges[i] // 19:
                        break
                    q = table[19*q+src_edges[i]%19]
                else:
                    continue
                word = source[:start] + replacement + source[start+2:]
                key = t, word
                if key in found:
                    continue
                tested += 1
                if result := palindrome_in(word, args.depth):
                    steps, palindrome = result
                    record = dict(index=t, window=suffix_bound(table, source, word),
                                  steps=steps, substitute=word, palindrome=palindrome)
                    check(table, words, record)
                    found[key] = record
    ordered = sorted(found.values(), key=lambda r:(-r["window"], r["index"], r["steps"], r["substitute"]))
    print(json.dumps(dict(terms=args.terms, depth=args.depth, minimum=args.minimum,
                          tested=tested, obstructions=ordered), indent=2))


def replay(args):
    table = projection(args.table)
    evidence = json.loads(args.evidence.read_text())
    words = orbit(evidence["terms"])
    for row in evidence["obstructions"]:
        assert 0 <= row["index"] < evidence["terms"]
        assert evidence["minimum"] <= row["window"]
        assert 1 <= row["steps"] <= evidence["depth"]
        check(table, words, row)
        if evidence.get("exact_length"):
            assert len(words[row["index"]]) == len(row["substitute"])
    print(f'Checked {len(evidence["obstructions"])} arithmetic substitutions')


def experiment(args):
    table = projection(args.table)
    words = orbit(args.terms)
    relevant = defaultdict(list)
    for t, w in enumerate(words):
        for i, edge in enumerate(edge_path(table, w), 1):
            if len(w)-1-i >= args.minimum:
                if args.exact_length:
                    if i <= args.exact_length:
                        relevant[table[edge], i].append((t, i))
                else:
                    relevant[table[edge]].append((t, i))
    args.wanted.write_text("".join(
        (" ".join(map(str, q)) if args.exact_length else str(q))+"\n"
        for q in sorted(relevant)))
    found = {}
    tested = set()
    selector = [args.engine, str(args.table), str(args.wanted), str(args.limit)]
    if args.exact_length:
        selector.append(str(args.exact_length))
    representatives = sorted(set(subprocess.check_output(selector, text=True).splitlines()))
    for line in representatives:
        *fields, prefix = line.split()
        key = tuple(map(int, fields)) if args.exact_length else int(fields[0])
        for t, i in relevant[key]:
            if args.exact_length:
                assert len(prefix) == i
            word = prefix + words[t][i:]
            if word == words[t] or (t, word) in tested:
                continue
            tested.add((t, word))
            if result := palindrome_in(word, args.depth):
                steps, palindrome = result
                hit = dict(index=t, window=suffix_bound(table, words[t], word),
                           steps=steps, substitute=word, palindrome=palindrome)
                check(table, words, hit)
                found[t, word] = hit
    ordered = sorted(found.values(), key=lambda r:(-r["window"], r["index"], r["steps"], r["substitute"]))
    meta = dict(terms=args.terms, depth=args.depth, minimum=args.minimum, limit=args.limit)
    if args.exact_length:
        meta["exact_length"] = args.exact_length
    print(json.dumps(dict(meta, representatives=len(representatives), tested=len(tested),
                          obstructions=ordered), indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("table", type=Path)
    p.add_argument("wanted", type=Path)
    p.add_argument("engine")
    p.add_argument("--depth", type=int, default=80)
    p.add_argument("--terms", type=int, default=256)
    p.add_argument("--minimum", type=int, default=1)
    p.add_argument("--limit", type=int, default=48)
    p.add_argument("--mutate", action="store_true")
    p.add_argument("--exact-length", type=int, default=0)
    p.add_argument("--evidence", type=Path)
    args = p.parse_args()
    if args.evidence:
        replay(args)
    elif args.mutate:
        mutate(args)
    else:
        experiment(args)
