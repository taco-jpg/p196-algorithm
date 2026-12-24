"""Eighteen fixed complementary fourteenth-predecessor original-API queries; no graph construction or Lean execution.
Supply the3 W3 sources from commit5f7ca5743b0879454e566107c80a7f2755373e4e.
"""
import argparse, json, re
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('--tree-directory',required=True,type=Path)
args=parser.parse_args()
sub = lambda a, b: max(a - b, 0)


def no_pred(word, x=0, y=0):
    if not word:
        return [[]]
    v, *tail = word
    result = []
    for b, z in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        a = sub(sub(v + 10 * (b + y), x), z) // 2
        if a < 19 and (a + x) // 10 == b and (a + z) // 10 == y and \
                v == (a + x) % 10 + (a + z) % 10:
            result.extend([a] + rest for rest in no_pred(tail, b, z))
    return result


def ov_tail(word, prev, x, y):
    if not word:
        return [[]] if prev // 10 == y or (prev + 1) // 10 == y else []
    v, *tail = word
    result = []
    for b, z in [(0, 0), (0, 1), (1, 0), (1, 1)]:
        a = sub(sub(sub(v + 10 * y, prev), z) + 10 * b, x)
        if a < 19 and (a + x) // 10 == b and (prev + z) // 10 == y and \
                v == (a + x) % 10 + (prev + z) % 10:
            result.extend([a] + rest for rest in ov_tail(tail, a, b, z))
    return result


def pred(word):
    result = [row for row in no_pred(word) if row and row[0] > 0]
    v, *tail = word
    if 0 < v <= 10:
        a = v + 9 if v <= 9 else 9
        result.extend([a] + rest for rest in ov_tail(tail, a, a // 10, 1))
    return result


def parse_tree(expression):
    tokens = re.findall(r"\(|\)|\.node|\.empty|leaf\d+|\d+", expression)
    index = 0

    def parse():
        nonlocal index
        token = tokens[index]
        index += 1
        if token == "(":
            node = parse()
            assert tokens[index] == ")"
            index += 1
            return node
        if token == ".empty":
            return None
        if token.startswith("leaf"):
            return token
        assert token == ".node"
        key, rank = int(tokens[index]), int(tokens[index + 1])
        index += 2
        return key, rank, parse(), parse()

    value = parse()
    assert index == len(tokens)
    return value


tree_files = [args.tree_directory / name for name in
              ["A124W3Data000.lean", "A124W3Data001.lean", "A124W3Tree.lean"]]
trees = {}
for file in tree_files:
    for line in file.read_text().splitlines():
        match = re.match(r"def (leaf\d+|fset) : CodeTree := (.*)$", line)
        if match:
            trees[match[1]] = parse_tree(match[2])


def old_guard(word):
    code = 1
    for value in word:
        code = 19 * code + value
    node, trail = trees["fset"], []
    while node is not None:
        if isinstance(node, str):
            node = trees[node]
            continue
        key, rank, left, right = node
        trail.append(key)
        if code == key:
            return {"word": word, "wordCode": code, "lookup": rank, "path": trail}
        node = left if code < key else right
    return {"word": word, "wordCode": code, "lookup": None, "path": trail}


targets=[[10, 4, 3], [10, 4, 12], [10, 13, 3], [10, 13, 12], [10, 4, 4], [10, 4, 13], [10, 13, 4], [10, 13, 13], [10, 5, 7], [10, 5, 16], [10, 14, 7], [10, 14, 16], [10, 5, 4], [10, 5, 13], [10, 14, 4], [10, 14, 13], [10, 5, 9], [10, 14, 18]]
queries=[]
for target in targets:
    rows=pred(target)
    queries.append({'target':target,'pred2':rows,'old_guards':[old_guard(row) for row in rows]})
print(json.dumps({'status':'SOURCE_ONLY_FIXED_ORIGINAL_API_QUERIES','new_graph_census':False,'lean_compilation_performed':False,'queries':queries},indent=2))
