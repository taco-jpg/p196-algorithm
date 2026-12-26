"""Independent complete finite-source/template/API comparison; no proof invocation."""
from review_common import *

R = Review("finite-source")
idx = exact_index(R)
manifest = exact_manifest(R)
decl_index = R.json(AUTHOR / "DECLARATION_INDEX.json", manifest["complete_declarations"])
parts = R.json(AUTHOR / "PARTITIONS.json", manifest["partitions"])
levels = R.json(AUTHOR / "NEGATIVE_LEVELS.json", manifest["extraction"]["levels"])
public = R.json(AUTHOR / "PUBLIC_API.json", manifest["public_api"])
called = R.json(AUTHOR / "CALLED_API.json", manifest["called_api"])
projection = R.json(AUTHOR / "IMPORTS_AND_PRINTS.json", manifest["imports_and_prints"])
R.eq("declared source count", idx["source_count"], 63)
R.eq("declared namespace", idx["namespace"], NS)
R.eq("exact phase interval", [l["phase"] for l in levels["levels"]], list(range(53, 66)))
level_by = {l["phase"]: l for l in levels["levels"]}

author_records = []
for comp in decl_index["components"]:
    obj = R.json(AUTHOR / comp["path"], comp)
    R.eq("declaration component count " + comp["path"], len(obj["declarations"]), comp["count"])
    author_records.extend(obj["declarations"])
R.eq("all declaration count", len(author_records), 640)
author_by = {(r["module"], r["name"]): r for r in author_records}
R.eq("unique author declarations", len(author_by), 640)

sources = {}
declarations = {}
parsed_records = []
print_order = []
file_projection = {r["module"]: r for r in projection["files"]}
order = idx["build_order"]
R.eq("source order exact", [x["module"] for x in idx["files"]], order)
order_pos = {m: j for j, m in enumerate(order)}
for item in idx["files"]:
    module = item["module"]
    text = R.read(AUTHOR / item["path"], item)
    R.eq("unique source " + module, module not in sources)
    sources[module] = text
    imps = re.findall(r"(?m)^import\s+(\S+)\s*$", text)
    R.eq("source imports " + module, imps, item["imports"])
    R.eq("source status " + module, item["status"], "NOT_INVOKED")
    expected_header = "\n".join("import " + m for m in imps) + (
        "\n\nnamespace " + NS + "\nopen ExceptionalPrefix PrefixTreeMembership\n"
        "set_option autoImplicit false\nset_option Elab.async false\n"
        "set_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n")
    R.eq("complete fixed source header " + module, text.startswith(expected_header))
    R.eq("complete fixed source end " + module, text.endswith("\nend " + NS + "\n"))
    R.eq("no unexpected top-level command " + module,
         set(re.findall(r"(?m)^([A-Za-z_][A-Za-z0-9_]*)\b", text)).issubset(
             {"import", "namespace", "open", "set_option", "def", "theorem", "end"}))
    R.eq("no proof escape " + module,
         re.search(r"\b(?:sorry|admit|sorryAx|native_decide|axiom)\b", text) is None)
    declared = parse_declarations(text)
    for d in declared:
        key = (module, d["name"])
        R.eq("declared name present " + ".".join(key), key in author_by)
        R.eq("declared name unique " + ".".join(key), key not in declarations)
        a = author_by[key]
        for field in ("full", "type", "body"):
            R.eq("complete " + field + " bytes " + d["name"], d[field], a[field])
            R.eq("complete " + field + " identity " + d["name"], d[field + "_pin"], a[field + "_pin"])
        R.eq("complete declaration lossless " + d["name"],
             d["type"] + d["separator"] + d["body"], d["full"])
        d.update({"module": module, "source": three_fields(item), "phase": item["phase"]})
        declarations[key] = d
        parsed_records.append(d)
    prints = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", text)
    qualified = [NS + "." + n for n in prints]
    R.eq("exact source print order " + module, qualified, item["print_commands"])
    print_order.extend(qualified)
    fp = file_projection[module]
    R.eq("separate import projection " + module, fp["imports"], imps)
    R.eq("separate print projection " + module, fp["commands"], qualified)
    R.eq("separate source pin " + module, fp["source"], three_fields(item))
    for dep in imps:
        if dep in order_pos:
            R.eq("strict dependency order " + module + " <- " + dep, order_pos[dep] < order_pos[module])

R.eq("all whole source bytes", sum(len(t.encode()) for t in sources.values()), 529827)
R.eq("all independent declarations", len(declarations), 640)
R.eq("exact declaration set", sorted(declarations), sorted(author_by))
R.eq("exact planned print count", len(print_order), 319)
R.eq("unique planned print names", len(set(print_order)), 319)
external = sorted({d for f in idx["files"] for d in f["imports"] if d not in sources})
R.eq("exact direct original imports", external,
     ["P196.W20ScalarT240.HeadDomains", "P196.W20ScalarT240.PrefixTreeMembership"])
R.eq("public declaration count", len(public["declarations"]), 40)
for a in public["declarations"]:
    d = declarations[(a["module"], a["name"])]
    for field in ("full", "type", "body"):
        R.eq("complete public " + field + " " + a["name"], d[field], a[field])

def get(name):
    hits = [v for (m, n), v in declarations.items() if n == name]
    R.eq("unique finite declaration " + name, len(hits), 1)
    return hits[0]

def claim(s, rows):
    return "treeStepClaim " + str(s) + " " + rows + " tree" + str(s + 1) + " (headGuard " + str(s + 1) + ")"

def tuple_text(names):
    return names[0] if len(names) == 1 else "⟨" + ", ".join(names) + "⟩"

R.eq("head guard complete type", get("headGuard")["type"], "def headGuard (s : Nat) (q : List Nat) : Bool")
R.eq("head guard complete body", get("headGuard")["body"], "decide (q.getD 0 0 ∈ headDomain s)")
trees = []
for s in range(53, 66):
    tree = get("tree" + str(s))
    rows, height = parse_tree(tree["body"])
    level = level_by[s]
    R.eq("complete tree rows " + str(s), rows, level["rows"])
    R.eq("tree type " + str(s), tree["type"], "def tree" + str(s) + " : PrefixTree")
    R.eq("tree fixed source width " + str(s), all(len(q) == level["depth"] for q in rows))
    R.eq("tree digit bounds " + str(s), all(all(type(x) is int and 0 <= x < 19 for x in q) for q in rows))
    R.eq("strict tree row ordering " + str(s), rows, [list(q) for q in sorted(set(map(tuple, rows)))])
    keys = []
    for q in rows:
        value = 0
        for digit in q:
            value = 19 * value + digit
        keys.append(value)
    R.eq("strict accepted contains-key ordering " + str(s), keys, sorted(set(keys)))
    at = get("at" + str(s))
    R.eq("full members alias type " + str(s), at["type"], "def at" + str(s) + " : List (List Nat)")
    R.eq("full members alias body " + str(s), at["body"], "members tree" + str(s))
    trees.append({"phase": s, "depth": level["depth"], "rows": rows, "height": height,
                  "source": tree["source"], "body": tree["body_pin"]})

part_by = {}
for part in parts["parts"]:
    s, n = part["phase"], part["part"]
    R.eq("part source identifier " + str((s,n)), part["source"], "partRows" + str(s) + "_" + str(n).zfill(3))
    R.eq("part theorem identifier " + str((s,n)), part["theorem"], "partStep" + str(s) + "_" + str(n).zfill(3))
    rows_decl = get(part["source"])
    rows = literal_rows(rows_decl["body"])
    expected = level_by[s]["rows"][32*n:32*(n+1)]
    R.eq("whole part row literal " + part["source"], rows, expected)
    R.eq("partition metadata rows " + part["source"], part["rows"], expected)
    R.eq("part size bound " + part["source"], 0 < len(rows) <= 32)
    R.eq("part exact type " + part["source"], rows_decl["type"],
         "def " + part["source"] + " : List (List Nat)")
    thm = get(part["theorem"])
    R.eq("part full theorem type " + part["theorem"], thm["type"],
         "theorem " + part["theorem"] + " :\n    " + claim(s, part["source"]))
    R.eq("part full kernel proof " + part["theorem"], thm["body"],
         "by\n  unfold treeStepClaim\n  decide +kernel")
    part_by[s,n] = part
R.eq("all part metadata count", len(part_by), 258)

groups_by_phase = collections.defaultdict(list)
for g in parts["groups"]:
    s, gi = g["phase"], g["group"]
    expected_ids = list(range(8*gi, min(8*(gi+1), (len(level_by[s]["rows"]) + 31)//32)))
    R.eq("complete group part slice " + g["source"], g["parts"], expected_ids)
    cs = [part_by[s,n] for n in expected_ids]
    expected_rows = [q for c in cs for q in c["rows"]]
    R.eq("complete group rows " + g["source"], g["rows"], expected_rows)
    R.eq("group part bound " + g["source"], 0 < len(cs) <= 8)
    R.eq("group exact alias " + g["source"], get(g["source"])["body"],
         " ++ ".join(c["source"] for c in cs))
    R.eq("group exact type " + g["source"], get(g["source"])["type"],
         "def " + g["source"] + " : List (List Nat)")
    thm = get(g["theorem"])
    R.eq("group complete theorem type " + g["theorem"], thm["type"],
         "theorem " + g["theorem"] + " :\n    " + claim(s, g["source"]))
    if len(cs) == 1:
        proof = "by\n  intro c\n  exact " + cs[0]["theorem"] + " c"
    else:
        proof = ("by\n  intro c\n  simp only [" + g["source"] +
                 ", List.all_append, Bool.and_eq_true]\n  exact " +
                 tuple_text([c["theorem"] + " c" for c in cs]))
    R.eq("group whole proof body " + g["theorem"], thm["body"], proof)
    R.eq("group exact imports " + g["module"],
         next(f["imports"] for f in idx["files"] if f["module"] == g["module"]),
         [STEM + "Tree" + str(s+1)])
    groups_by_phase[s].append(g)

for s in range(53,65):
    gs = sorted(groups_by_phase[s], key=lambda g:g["group"])
    R.eq("phase exact group identifiers " + str(s), [g["group"] for g in gs], list(range(len(gs))))
    R.eq("complete phase group partition " + str(s),
         [q for g in gs for q in g["rows"]], level_by[s]["rows"])
    partition = get("partition" + str(s))
    rhs = " ++ ".join(g["source"] for g in gs)
    R.eq("complete partition statement " + str(s), partition["type"],
         "theorem partition" + str(s) + " : at" + str(s) + " =\n    " + rhs)
    R.eq("complete partition proof " + str(s), partition["body"], "by\n  decide +kernel")
    step = get("step" + str(s))
    R.eq("complete phase-step type " + str(s), step["type"],
         "theorem step" + str(s) + " :\n    " + claim(s, "at" + str(s)))
    proof = "by\n  intro c\n  rewrite [partition" + str(s) + "]\n"
    if len(gs) == 1:
        proof += "  exact " + gs[0]["theorem"] + " c"
    else:
        proof += ("  simp only [List.all_append, Bool.and_eq_true]\n  exact " +
                  tuple_text([g["theorem"] + " c" for g in gs]))
    R.eq("complete phase-step proof " + str(s), step["body"], proof)
    R.eq("phase-step exact imports " + str(s),
         next(f["imports"] for f in idx["files"] if f["module"] == STEM + "Step" + str(s)),
         [STEM + "Tree" + str(s), STEM + "Tree" + str(s+1)] + [g["module"] for g in gs])
R.eq("terminal exact empty tree", get("tree65")["body"], ".empty")
R.eq("terminal exact empty statement", get("empty65")["type"], "theorem empty65 : at65=[]")
R.eq("terminal exact empty proof", get("empty65")["body"], "by\n  rfl")
R.eq("aggregate all phase imports", idx["files"][-1]["imports"], [STEM+"Step"+str(s) for s in range(53,65)])

source_paths = {
 "2f83223eb780074ee8cacee6047fb16f8db62dd2": AUTHOR/"reference/PrefixTreeMembership.lean.txt",
 "de7351243e4138128234e625253cd72c0a45e6e8": PRIOR/"reference/Spec.lean.txt",
 "964b3449b2540a42500384fc6acd7d3fcd5ecbaf": PRIOR/"reference/ExceptionalPrefix.lean.txt",
 "4ff24bf0716b9f395b5ba8ef16223f320932193e": PRIOR/"reference/HeadDomains.lean.txt",
}
called_sources = {}
for r in called["records"]:
    sha = r["source"]["git_blob"]
    if sha not in called_sources:
        called_sources[sha] = R.read(source_paths[sha], r["source"])
    text = called_sources[sha]
    name = r["qualified_name"]
    R.eq("complete original API interval " + name, text.count(r["full"]), 1)
    R.eq("complete original API lossless split " + name,
         r["type"] + r["separator"] + r["body"], r["full"])
    for field in ("full", "type", "body"):
        R.eq("complete original API " + field + " pin " + name, pin(r[field]), r[field+"_pin"])
R.eq("complete called API count", len(called["records"]), 20)
tree_claim = next(r["full"] for r in called["records"] if r["qualified_name"].endswith(".treeStepClaim"))
R.eq("full physical successor retained", "partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →" in tree_claim)
R.eq("full target guard retained", "guard ((partialRaw s q c.val).drop (advance s)) = true →" in tree_claim)
R.eq("both inward bits quantified", "∀ c : Fin 2," in tree_claim)
R.eq("literal members terminal", trees[-1]["rows"], [])
R.eq("initial negative full rows", len(trees[0]["rows"]), 218)

component_pins = []
for name, low, high in [("PARSED_DECLARATIONS_53_56.json",53,56),
                         ("PARSED_DECLARATIONS_57_60.json",57,60),
                         ("PARSED_DECLARATIONS_61_65.json",61,65)]:
    records = [d for d in parsed_records if low <= (53 if d["phase"] is None else d["phase"]) <= high]
    t = encode({"schema":"p196-terminal65-independent-full-declarations-v1","records":records})
    (HERE/name).write_text(t)
    component_pins.append({"path":name,**pin(t),"count":len(records)})
t = encode({"schema":"p196-terminal65-independent-parsed-trees-v1","trees":trees})
(HERE/"PARSED_TREES.json").write_text(t)
out = R.finish("SOURCE_COMPARISON.json", {
    "sources":63,"declarations":640,"partitions":258,"groups":36,"prints":319,
    "complete_original_APIs":20,"public_APIs":40,"parsed_declarations":component_pins,
    "parsed_trees":{"path":"PARSED_TREES.json",**pin(t)},
    "print_commands":print_order,
    "qualification":"All full source bodies and statement/proof templates are checked. No finite proof, arithmetic transition, generator or Lean is executed."
})
print(json.dumps(out, indent=2))
