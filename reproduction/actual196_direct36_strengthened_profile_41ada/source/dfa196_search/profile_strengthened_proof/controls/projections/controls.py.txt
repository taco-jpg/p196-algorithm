"""First controls for the two original-P196 support projections.

Source preparation only. Exact actual Z1/8 and Route1/4 acceptance plus
independent control/binding reviews are required before either adapter loads.
No old constructor, native census, solver, proof or completed control is run.
"""
import argparse
import contextlib
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import struct
import sys
import time
import traceback
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent
TABLE_SHA = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
RC_PRIMARY_SHA = "916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e"
Z_SHA = "9672eaa3e149edb34a311c335d5e23d3e17952b079f534ef3756479e88f19117"
RC_SHA = "878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b"
INIT = ("INIT",)
REP_INDICES = tuple(range(14)) + tuple(range(23, 36))
REP_STATES = (
 ("INIT",),(0,0,0,0),(1,0,0,0),(1,0,0,1),(1,0,0,2),(1,0,0,3),
 (1,0,0,4),(1,0,0,5),(1,0,0,6),(1,0,0,7),(1,0,0,8),(1,0,0,9),
 (0,0,1,0),(1,0,1,0),(0,1,0,0),(1,1,0,0),(1,1,0,1),(1,1,0,2),
 (1,1,0,3),(1,1,0,4),(1,1,0,5),(1,1,0,6),(1,1,0,7),(1,1,0,8),
 (1,1,0,9),(0,1,1,0),(1,1,1,0))
Y_ALIASES = {(1,9):((0,1),18), (12,9):((12,),9),
             (23,9):((23,),9), (34,9):((34,),0)}
PARENT_FLAGS = ("_direct_closure_applied", "_inactive_profile_constraints_applied",
                "_inactive_collector_constraints_applied",
                "_reverse_profile_collectors_applied")
MARKERS = {
 "z": ("_profile_output_projection_started", "_profile_output_projection_applied"),
 "rc": ("_profile_rc_route_projection_started", "_profile_rc_route_projection_applied")}
MODULES, FORBIDDEN = {}, {}
CALLS = {"z":0, "rc":0}
RESULT, OUTPUT, ACTIVE_CALL = None, None, None
MISSING = object()

def need(value, message):
    if not value:
        raise AssertionError(message)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",",":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def read_regular(path, maximum=4*1024*1024):
    need(path.is_file() and not path.is_symlink() and
         0 < path.stat().st_size <= maximum, "Missing bounded regular input: "+str(path))
    return path.read_bytes()

def write_new(path, value):
    with path.open("x") as handle:
        json.dump(value, handle, indent=2, sort_keys=True, allow_nan=False)
        handle.write("\n")

def checkpoint():
    temporary = OUTPUT / "receipt.json.next"
    temporary.write_text(json.dumps(RESULT, indent=2, sort_keys=True, allow_nan=False)+"\n")
    os.replace(temporary, OUTPUT / "receipt.json")

def forbidden(label):
    def fail(*args, **kwargs):
        FORBIDDEN[label] = FORBIDDEN.get(label, 0)+1
        raise RuntimeError("Forbidden old/allocation call: "+label)
    return fail

def input_readback(manifest):
    rows = []
    seen = set()
    for row in manifest["files"]:
        rel = Path(row["path"])
        need(not rel.is_absolute() and ".." not in rel.parts and row["path"] not in seen,
             "Unsafe or repeated input path")
        seen.add(row["path"])
        raw = read_regular(ROOT / rel)
        need(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
             "Bound input differs: "+row["path"])
        rows.append({"path":row["path"], "bytes":len(raw), "sha256":digest(raw)})
    return rows

def actual_proof_gate(binding_raw, binding_review_raw, plan_raw, program_sha):
    binding = json.loads(binding_raw)
    review = json.loads(binding_review_raw)
    need(binding["status"] == "BOUND_ACTUAL_Z_AND_ROUTE_ACCEPTANCE",
         "Z and Route proof bindings remain unbound")
    need(review["status"] == "PASS_PROJECTION_CONTROL_ACTUAL_BINDING_REVIEW" and
         review["program_sha256"] == program_sha and
         review["plan_sha256"] == digest(plan_raw) and
         review["binding_sha256"] == digest(binding_raw),
         "Exact independently reviewed actual proof binding required")
    required = json.loads(read_regular(ROOT / "proof_requirements.json"))
    need(set(binding["groups"]) == {"z","rc"} and set(required["groups"]) == {"z","rc"},
         "Exactly the two new proof groups are required")
    evidence = []
    for key in ("z","rc"):
        pin, req = binding["groups"][key], required["groups"][key]
        path = Path(pin["primary_path"])
        need(str(path) == req["primary_path"] and not path.is_absolute() and
             ".." not in path.parts, "Unexpected proof receipt path")
        need(type(pin["primary_sha256"]) is str and len(pin["primary_sha256"]) == 64 and
             all(c in "0123456789abcdef" for c in pin["primary_sha256"]) and
             type(pin["primary_git_blob"]) is str and len(pin["primary_git_blob"]) == 40 and
             all(c in "0123456789abcdef" for c in pin["primary_git_blob"]),
             "Actual proof receipt identity is missing")
        raw = read_regular(ROOT / path)
        need(type(pin["primary_bytes"]) is int and
             digest(raw) == pin["primary_sha256"] and len(raw) == pin["primary_bytes"],
             "Actual proof receipt bytes differ")
        value = json.loads(raw)
        required_counts = {"module_count":1,"fresh_kernel_replays":1,
                           "fresh_endpoint_audits":len(req["endpoints"]),
                           "accepted_dependency_compiles":0,
                           "accepted_dependency_replays":0,
                           "source_recompiles_during_official_gate":0,
                           "accepted_dependency_modules":req["accepted_dependencies"],
                           "logical_module_count":req["closure_modules"]}
        need(value["status"] == "PASS" and type(value["incomplete_modules"]) is int and
             value["incomplete_modules"] == 0 and
             all(type(value[k]) is int and value[k] == v
                 for k,v in required_counts.items()),
             "A required actual first proof gate is incomplete")
        row, = value["modules"]
        need(row["name"] == req["name"] and row["module"] == req["module"] and
             row["source_sha256"] == req["source_sha256"] and
             row["source_sha256"] == pin["source_sha256"] and
             row["object_sha256"] == pin["object_sha256"] and
             row["official_receipt_sha256"] == pin["official_receipt_sha256"] and
             row["compile_receipt_sha256"] == pin["compile_receipt_sha256"] and
             row["invocation_receipt_sha256"] == pin["invocation_receipt_sha256"] and
             type(row["closure_modules"]) is int and
             row["closure_modules"] == req["closure_modules"] and
             row["endpoints"] == req["endpoints"] and
             set(row["ordered_axiom_audit"]) == set(req["endpoints"]),
             "The actual proof module/source/object/ordered endpoints differ")
        need(type(row["object_bytes"]) is int and row["object_bytes"] >= 64 and
             type(pin["object_bytes"]) is int and row["object_bytes"] == pin["object_bytes"] and
             type(row["object_sha256"]) is str and len(row["object_sha256"]) == 64 and
             all(c in "0123456789abcdef" for c in row["object_sha256"]) and
             row["object_sha256"] != hashlib.sha256(b"").hexdigest() and
             row["first_official_replay"] is True and
             type(row["source_recompiles_during_official_gate"]) is int and
             row["source_recompiles_during_official_gate"] == 0 and
             type(row["old_import_replays"]) is int and row["old_import_replays"] == 0,
             "A genuine first accepted object is required")
        need(all(value[k] == required[k] for k in
                 ("compiler_sha256","checker_sha256","helper_sha256")),
             "Exact accepted runtime/checker/helper identities differ")
        allowed = {"propext","Quot.sound","Classical.choice"}
        need(set(value["allowed_axioms"]) == allowed and
             all(set(xs) <= allowed for xs in row["ordered_axiom_audit"].values()),
             "Unexpected proof axiom")
        need(value["full_native_cnf_equivalence_claimed"] is False and
             value["invariant_existence_asserted"] is False and
             value["all_time_196_claim"] is False, "Proof scope differs")
        evidence.append({"group":key,"primary_path":str(path),
                         "primary_sha256":digest(raw),"primary_bytes":len(raw),
                         "module":row["module"],"source_sha256":row["source_sha256"],
                         "object_sha256":row["object_sha256"],
                         "official_receipt_sha256":row["official_receipt_sha256"],
                         "compile_receipt_sha256":row["compile_receipt_sha256"],
                         "invocation_receipt_sha256":row["invocation_receipt_sha256"],
                         "endpoints":len(req["endpoints"])})
    return evidence

def load_modules():
    sys.dont_write_bytecode = True
    names = ["reachable_cutoff_adapter","inactive_tail_adapter","incoming_profile_adapter",
             "inactive_profile_adapter","folded","profile_output_projection_adapter",
             "profile_rc_route_projection_adapter"]
    need(not any(name in sys.modules for name in names), "Clean module namespace required")
    for name in names:
        spec = importlib.util.spec_from_file_location(name, ROOT / "sources" / (name+".py"))
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        MODULES[name] = module
    for name, functions in {
      "reachable_cutoff_adapter":["add_reachable_cutoff_order"],
      "inactive_tail_adapter":["add_inactive_tail_canonicalization"],
      "incoming_profile_adapter":["add_source_union_closure"],
      "inactive_profile_adapter":["add_inactive_profile_guards"],
      "folded":["states","step","finish","end_letters","F_transducer","unsafe_word",
                "digits","from_digits","rev","fold","is_pal"]}.items():
        for function in functions:
            setattr(MODULES[name], function, forbidden(name+"."+function))

class Domains:
    def __init__(self, raw):
        need(digest(raw) == TABLE_SHA, "Frozen quotient table differs")
        table = json.loads(raw)
        self.reps = tuple(table["representatives"])
        self.native = dict(zip(REP_INDICES, REP_STATES))
        self.groups = tuple(sorted(tuple(xs) for xs in table["source_groups"]))
        self.apps = tuple(sorted((tuple(xs), out) for xs,out in table["applications"]))
        self.pairs = tuple(sorted(tuple(pair) for pair in table["target_inputs"]))
        self.routes = {}
        for pair, app in table["routes"]:
            self.routes.setdefault(tuple(pair), []).append((tuple(app[0]), app[1]))
        self.routes = {pair:tuple(sorted(apps, key=lambda a:a[1]))
                       for pair,apps in self.routes.items()}
        self.letters = {target:tuple(letter for t,letter in self.pairs if t == target)
                        for target in self.reps}
        self.multi_groups = tuple(xs for xs in self.groups if len(xs)>1)
        self.multi_routes = tuple(pair for pair in self.pairs if len(self.routes[pair])>1)
        self.aliases = {pair:apps[0] for pair,apps in self.routes.items() if len(apps)==1}
        need(self.reps == REP_INDICES and len(self.groups) == 38 and len(self.apps) == 248 and
             len(self.pairs) == 62 and len(self.multi_groups) == 12 and
             len(self.multi_routes) == 58 and self.aliases == Y_ALIASES,
             "Frozen symbolic domains or four Y aliases differ")
        need(self.native[0] == INIT and not self.letters[0] and
             all(self.letters[t] for t in self.reps if t != 0),
             "Noninitial target domain differs")
        self.noninitial = tuple(t for t in self.reps if t != 0)

    def group_key(self, sources, a, b):
        if len(sources) == 1:
            return ("Rc",a,b,self.native[sources[0]])
        return ("SuGroup",a,b,sources)

    def route_key(self, target, letter, a, p2):
        apps = self.routes[target,letter]
        if len(apps) == 1:
            sources,out = apps[0]
            return ("SuZ",a,p2,sources,out)
        return ("SuY",a,p2,self.native[target],letter)

class ExistingMap(dict):
    def __missing__(self, key):
        return forbidden("IDPool.__missing__")(key)

class IDPool:
    def __init__(self, pool, top):
        self.obj2id, self.top = pool, top
    def id(self, *args):
        return forbidden("IDPool.id")(*args)

class Inventory:
    def __init__(self, n, domains, order):
        self.n, self.domains, self.order = n, domains, order
        keys = [("unrelated","sentinel")]
        keys.extend(("Rc",a,b,domains.native[t])
                    for t in domains.reps for b in range(n) for a in range(n))
        keys.extend(("SuGroup",a,b,xs)
                    for xs in domains.multi_groups for b in range(n) for a in range(n))
        keys.extend(("SuZ",a,p2,xs,out)
                    for xs,out in domains.apps for p2 in range(n) for a in range(n))
        keys.extend(("SuY",a,p2,domains.native[t],letter)
                    for t,letter in domains.multi_routes for p2 in range(n) for a in range(n))
        need(len(keys) == len(set(keys)) == 345*n*n+1, "Synthetic typed ID domain differs")
        if order == "reversed_gapped":
            keys.reverse()
            pairs = ((key,1009+3*i) for i,key in enumerate(keys))
        else:
            need(order == "linear", "Unknown fixture allocation")
            pairs = ((key,i+1) for i,key in enumerate(keys))
        self.pool = ExistingMap(pairs)
        self.inverse = {value:key for key,value in self.pool.items()}
        self.top = max(self.inverse)+17
        self.seed_id = self.pool["Rc",0,0,INIT]
        self.sentinel_id = self.pool["unrelated","sentinel"]
        self.fingerprint = mapping_digest(self.pool, self.top)

def mapping_digest(pool, top):
    h = hashlib.sha256()
    h.update(repr((type(top).__name__,top,type(pool).__name__)).encode())
    if isinstance(pool, dict):
        for key,value in dict.items(pool):
            h.update(repr((key,type(value).__name__,value)).encode())
            h.update(b"\n")
    else:
        h.update(repr(pool).encode())
    return h.hexdigest()

class InjectedEmissionFailure(RuntimeError):
    pass

class Fixture:
    def __init__(self, inventory, kind, *, copy_pool=False, failure=None, forbid_append=False):
        self.base, self.k, self.seed = inventory, inventory.n, 196
        pool = ExistingMap(inventory.pool) if copy_pool else inventory.pool
        self.ids = IDPool(pool, inventory.top)
        self.closure = MODULES["inactive_profile_adapter"].expected_profile_record(self.k)
        self.table_path = ROOT / "data" / "quotient_table.json"
        self.cnf = StreamJournal(self, kind, failure=failure, forbid_append=forbid_append)
        self.solver = SimpleNamespace(solve=forbidden("solver.solve"),
                                      add_clause=forbidden("solver.add_clause"))
        for flag in PARENT_FLAGS:
            setattr(self, flag, True)
    def clause(self, clause):
        self.cnf.append(clause)
    def v(self, *args):
        return forbidden("learner.v")(*args)

class StreamJournal:
    def __init__(self, fixture, kind, *, failure=None, forbid_append=False):
        self.fixture, self.kind = fixture, kind
        self.failure, self.forbid_append = failure, forbid_append
        self.prefix = ((fixture.base.seed_id,),
                       (fixture.base.sentinel_id, -fixture.base.seed_id))
        self.count = self.literals = self.maximum = 0
        self.raw_hash, self.semantic_hash = hashlib.sha256(), hashlib.sha256()
        self.samples, self.packing = {}, {}
        d, n = fixture.base.domains, fixture.k
        self.coverage = [0]*(len(d.apps) if kind == "z" else len(d.noninitial))
        self.alias_literals = 0
        self.expected_count = (248 if kind == "z" else 26)*n*n

    def __len__(self):
        fault = int(self.failure == "postcondition" and self.count == self.expected_count)
        return len(self.prefix)+self.count+fault

    def __iter__(self):
        return forbidden("old_clause_iteration")()

    def __getitem__(self, index):
        return forbidden("old_clause_access")()

    def append(self, clause):
        if self.forbid_append:
            forbidden("preflight_case_emission")()
        need(type(clause) is list and len(clause)>1 and
             all(type(lit) is int and lit != 0 for lit in clause),
             "A projected clause must be a list of exact nonzero integers")
        f, n, d = self.fixture, self.fixture.k, self.fixture.base.domains
        need(self.count < self.expected_count, "Extra projected clause")
        outer, rem = divmod(self.count, n*n)
        first, second = divmod(rem, n)
        inverse = f.base.inverse
        if self.kind == "z":
            sources, out = d.apps[outer]
            need(len(clause) == n+1, "Z projection width")
            negative = ("SuZ",first,second,sources,out)
            positives = (d.group_key(sources,first,b) for b in range(n))
            descriptor = ["z",list(sources),out,first,second]
            category = ("singleton_group" if len(sources)==1 else "multiple_group",
                        first,second)
            sample = {"kind":"z","sources":sources,"out":out,"a":first,"p2":second}
            if len(sources)==1:
                self.alias_literals += n
        else:
            target = d.noninitial[outer]
            letters = d.letters[target]
            need(len(clause) == 1+n*len(letters), "Rc projection width")
            negative = ("Rc",first,second,d.native[target])
            positives = (d.route_key(target,letter,a,second)
                         for letter in letters for a in range(n))
            descriptor = ["rc",target,first,second]
            alias_pairs = sum((target,letter) in d.aliases for letter in letters)
            category = ("letters"+str(len(letters))+"_aliases"+str(alias_pairs),first,second)
            sample = {"kind":"rc","target":target,"p":first,"p2":second}
            self.alias_literals += n*alias_pairs
        need(clause[0] < 0 and inverse.get(-clause[0]) == negative,
             "Wrong typed negative antecedent")
        seen = 0
        for lit, expected in zip(clause[1:], positives):
            need(lit > 0 and inverse.get(lit) == expected, "Wrong typed positive selector")
            seen += 1
        need(seen == len(clause)-1, "Missing or extra selector")
        self.coverage[outer] += 1
        width = len(clause)
        if width not in self.packing:
            self.packing[width] = struct.Struct(">"+("q"*width))
        packer = self.packing[width]
        self.raw_hash.update(struct.pack(">I",width))
        self.raw_hash.update(packer.pack(*clause))
        self.semantic_hash.update(canonical(descriptor)+b"\n")
        self.count += 1
        self.literals += width
        self.maximum = max(self.maximum,width)
        if first in (0,n-1) and second in (0,n-1) and category not in self.samples:
            sample["category"] = category[0]
            sample["clause"] = tuple(clause)
            self.samples[category] = sample
        if self.failure == "after_first_append" and self.count == 1:
            raise InjectedEmissionFailure("Intentional failure after one validated append")

    def state(self):
        return {"prefix":self.prefix,"count":self.count,"literals":self.literals,
                "maximum":self.maximum,"raw_sha256":self.raw_hash.hexdigest(),
                "semantic_sha256":self.semantic_hash.hexdigest(),
                "failure":self.failure,"forbid_append":self.forbid_append}

def snapshot(fixture):
    return {
      "typed_ids":mapping_digest(fixture.ids.obj2id,fixture.ids.top),
      "journal":fixture.cnf.state(),
      "state_count":repr((type(fixture.k).__name__,fixture.k)),
      "seed":repr((type(fixture.seed).__name__,fixture.seed)),
      "closure_record":repr(fixture.closure),
      "table_path":str(fixture.table_path),
      "flags":sorted((key,repr(value)) for key,value in vars(fixture).items()
                     if key.startswith("_"))}

def invoke(kind, fixture, label, *, positional=False):
    global ACTIVE_CALL
    CALLS[kind] += 1
    number = sum(CALLS.values())
    event = {"number":number,"kind":kind,"case":label,"status":"STARTED",
             "calls":dict(CALLS)}
    ACTIVE_CALL = event
    write_new(OUTPUT / "calls" / (str(number).zfill(4)+"_started.json"),event)
    checkpoint()
    module_name = ("profile_output_projection_adapter" if kind=="z"
                   else "profile_rc_route_projection_adapter")
    name = "add_profile_output_projection" if kind=="z" else "add_profile_rc_route_projection"
    function = getattr(MODULES[module_name],name)
    started = time.monotonic()
    try:
        if positional:
            result = function(fixture, ROOT/"sources", fixture.table_path, fixture.closure)
        else:
            result = function(fixture, ROOT/"sources", fixture.table_path,
                              closure_record=fixture.closure)
    except BaseException as error:
        terminal = dict(event,status="RETURNED_EXCEPTION",seconds=time.monotonic()-started,
                        exception=type(error).__name__,message=str(error),
                        observed_appends=fixture.cnf.count)
        write_new(OUTPUT/"calls"/(str(number).zfill(4)+"_terminal.json"),terminal)
        ACTIVE_CALL = None
        checkpoint()
        raise
    terminal = dict(event,status="RETURNED",seconds=time.monotonic()-started,
                    observed_appends=fixture.cnf.count)
    write_new(OUTPUT/"calls"/(str(number).zfill(4)+"_terminal.json"),terminal)
    ACTIVE_CALL = None
    checkpoint()
    return result

def literal_truth(clause, true_ids):
    return any((lit in true_ids) if lit>0 else (-lit not in true_ids) for lit in clause)

def semantic_keys(fixture, sample):
    d, n = fixture.base.domains, fixture.k
    if sample["kind"]=="z":
        sources,a,p2,out = sample["sources"],sample["a"],sample["p2"],sample["out"]
        return ("SuZ",a,p2,sources,out),tuple(d.group_key(sources,a,b) for b in range(n))
    target,p,p2 = sample["target"],sample["p"],sample["p2"]
    return ("Rc",p,p2,d.native[target]),tuple(
        d.route_key(target,letter,a,p2) for letter in d.letters[target] for a in range(n))

def wrong_selector_keys(fixture, sample, positives):
    d, n = fixture.base.domains, fixture.k
    if sample["kind"]=="z":
        sources, a = sample["sources"],sample["a"]
        other = next(xs for xs in d.groups if xs != sources)
        return [("wrong_source_group",d.group_key(other,a,0)),
                ("wrong_first_coordinate",d.group_key(sources,(a+1)%n,0))]
    target, p2 = sample["target"],sample["p2"]
    wrong_output = d.route_key(target,d.letters[target][0],0,(p2+1)%n)
    other = next(d.route_key(t,d.letters[t][0],0,p2) for t in d.noninitial
                 if t!=target and d.route_key(t,d.letters[t][0],0,p2) not in positives)
    return [("wrong_output_coordinate",wrong_output),("wrong_target",other)]

def truth_checks(fixture):
    results = []
    pool = fixture.ids.obj2id
    for sample in fixture.cnf.samples.values():
        negative, positives = semantic_keys(fixture,sample)
        choices = [
          ("antecedent_false_all_false",set()),
          ("antecedent_false_one_selector",{positives[0]}),
          ("antecedent_true_all_false",{negative})]
        for label,index in (("first",0),("middle",len(positives)//2),("last",len(positives)-1)):
            choices.append(("antecedent_true_"+label,{negative,positives[index]}))
        for label,key in wrong_selector_keys(fixture,sample,positives):
            need(key not in positives and key!=negative, "Invalid wrong-coordinate fixture")
            choices.append((label,{negative,key}))
        for label,true_keys in choices:
            true_ids = {pool[key] for key in true_keys}
            actual = literal_truth(sample["clause"],true_ids)
            expected = negative not in true_keys or any(key in true_keys for key in positives)
            need(actual is expected, "Literal truth differs from the symbolic projection")
            results.append({"case":label,"category":sample["category"],
                            "coordinates":[sample.get("a",sample.get("p")),sample["p2"]],
                            "true_keys_sha256":digest(canonical(sorted(map(repr,true_keys)))),
                            "actual":actual,"expected":expected})
        true_ids = {pool[negative],pool[positives[len(positives)//2]]}
        need(literal_truth(sample["clause"],true_ids) is True,
             "Projection example must hold")
        results.append({"case":"dropped_transition_conjunct","category":sample["category"],
                        "projection":True,"chosen_transition_equality":False,
                        "full_predecessor_for_this_isolated_choice":False,
                        "global_CNF_model_claimed":False})
    return results

def positive(kind, inventory):
    fixture = Fixture(inventory,kind)
    if inventory.n==21:
        for marker in MARKERS[kind]:
            setattr(fixture,marker,False)
    before = snapshot(fixture)
    label = "positive_"+kind+"_"+str(inventory.n)+"_"+inventory.order
    result = invoke(kind,fixture,label)
    n,d,j = inventory.n,inventory.domains,fixture.cnf
    expected_clauses = (248 if kind=="z" else 26)*n*n
    expected_literals = 248*n*n*(n+1) if kind=="z" else 62*n*n*n+26*n*n
    expected_width = n+1 if kind=="z" else 1+10*n
    need(j.count==expected_clauses and j.literals==expected_literals and
         j.maximum==expected_width and all(value==n*n for value in j.coverage),
         "Complete streamed semantic domain/accounting differs")
    need(mapping_digest(fixture.ids.obj2id,fixture.ids.top)==inventory.fingerprint and
         j.prefix==before["journal"]["prefix"] and fixture.closure==MODULES[
             "inactive_profile_adapter"].expected_profile_record(n),
         "Projection mutated original IDs, clauses or parent record")
    started,applied = MARKERS[kind]
    need(getattr(fixture,started,None) is True and getattr(fixture,applied,None) is True,
         "Successful started/applied markers")
    need(type(result) is dict and result["states"]==n and result["clauses"]==expected_clauses,
         "Returned projection record differs")
    if kind=="z":
        need(result["literals"]==expected_literals and result["maximum_clause_length"]==expected_width
             and result["new_variables"]==0 and result["new_variable_allocations"]==0
             and result["source_singleton_aliases_retained"]==26
             and result["output_transition_conjunct_encoded"] is False
             and result["repeat_refusal_includes_interrupted_emission"] is True,
             "Z result accounting or scope")
        expected_alias_literals = sum(len(xs)==1 for xs,out in d.apps)*n*n*n
    else:
        need(result["literal_occurrences"]==expected_literals and
             result["max_clause_length"]==expected_width and result["variables"]==0 and
             result["singleton_Y_to_Z_aliases_retained"]==4 and
             result["INIT_projection_clauses"]==0 and result["positive_seed_reemitted"] is False and
             result["full_predecessor_conjunction_encoded"] is False,
             "Rc result accounting or scope")
        expected_alias_literals = 4*n*n*n
    need(j.alias_literals==expected_alias_literals and result["original_finish_sources"]==45 and
         result["full_numeric_CNF_equivalence_claimed"] is False and
         result["projection_converse_claimed"] is False and result["fixed_reachable_cutoff"] is False,
         "Alias, finish or mathematical scope differs")
    truth = truth_checks(fixture)
    entry = {"kind":kind,"states":n,"allocation_order":inventory.order,
             "clauses":j.count,"literal_occurrences":j.literals,"maximum_clause_length":j.maximum,
             "new_variables":0,"streamed_symbolic_rows":sum(j.coverage),
             "clause_stream_sha256":j.raw_hash.hexdigest(),
             "semantic_stream_sha256":j.semantic_hash.hexdigest(),
             "existing_ID_fingerprint":inventory.fingerprint,
             "alias_literal_occurrences":j.alias_literals,
             "old_prefix_unchanged":True,"truth_cases":truth,"projection_record":result}
    RESULT["positive_cases"].append(entry)
    checkpoint()
    return fixture

@contextlib.contextmanager
def patch(obj, name, value):
    old = getattr(obj,name,MISSING)
    setattr(obj,name,value)
    try:
        yield
    finally:
        if old is MISSING:
            delattr(obj,name)
        else:
            setattr(obj,name,old)

def change_key(fixture, old, new):
    pool = fixture.ids.obj2id
    value = pool.pop(old)
    need(new not in pool, "Invalid corruption fixture collision")
    pool[new] = value

def first_key(fixture, tag):
    return next(key for key in fixture.ids.obj2id
                if type(key) is tuple and key and key[0]==tag)

def change_native(fixture, state):
    key = ("Rc",0,0,fixture.base.domains.native[2])
    change_key(fixture,key,("Rc",0,0,state))

def case_catalog(kind):
    cases = []
    def add(label, mutate=None, positional=False):
        cases.append((label,mutate,positional))
    for label,value in (("boolean",True),("float",20.0),("too_small",19)):
        add("states_"+label,lambda f,s,value=value:setattr(f,"k",value))
    for label,value in (("boolean",True),("float",196.0),("wrong",195)):
        add("seed_"+label,lambda f,s,value=value:setattr(f,"seed",value))
    for flag in PARENT_FLAGS:
        add("missing_"+flag,lambda f,s,flag=flag:delattr(f,flag))
        add("integer_"+flag,lambda f,s,flag=flag:setattr(f,flag,1))
    for which,flag in zip(("started","applied"),MARKERS[kind]):
        for label,value in (("true",True),("integer_zero",0),("integer_one",1),
                            ("float_zero",0.0),("none",None)):
            add(which+"_"+label,lambda f,s,flag=flag,value=value:setattr(f,flag,value))
    add("record_not_dict",lambda f,s:setattr(f,"closure",[]))
    add("record_wrong_support",lambda f,s:setattr(f,"closure",
        {"schema":"inactive-profile-rc-raw-support","states":20}))
    add("record_missing",lambda f,s:f.closure.pop("states"))
    add("record_extra",lambda f,s:f.closure.update(extra=False))
    add("record_changed",lambda f,s:f.closure.update(states=21))
    add("record_float",lambda f,s:f.closure.update(states=20.0))
    add("record_boolean",lambda f,s:f.closure.update(states=True))
    add("positional_record",positional=True)
    for label,value in (("zero",0),("negative",-1),("boolean",True),("float",7.0)):
        add("id_"+label,lambda f,s,value=value:
            f.ids.obj2id.__setitem__(("unrelated","sentinel"),value))
    add("id_above_top",lambda f,s:
        f.ids.obj2id.__setitem__(("unrelated","sentinel"),f.ids.top+1))
    add("id_duplicate",lambda f,s:
        f.ids.obj2id.__setitem__(("extra","unrelated"),next(iter(f.ids.obj2id.values()))))
    add("top_boolean",lambda f,s:setattr(f.ids,"top",True))
    add("top_float",lambda f,s:setattr(f.ids,"top",float(f.ids.top)))
    add("top_negative",lambda f,s:setattr(f.ids,"top",-1))
    add("pool_not_dict",lambda f,s:setattr(f.ids,"obj2id",[]))
    for tag in ("Rc","SuGroup","SuZ","SuY"):
        add("missing_"+tag,lambda f,s,tag=tag:f.ids.obj2id.pop(first_key(f,tag)))
    add("extra_singleton_group",lambda f,s:
        f.ids.obj2id.__setitem__(("SuGroup",0,0,(0,)),f.ids.top-1))
    add("extra_singleton_Y",lambda f,s:
        f.ids.obj2id.__setitem__(("SuY",0,0,f.base.domains.native[1],9),f.ids.top-1))
    for label,value in (("boolean",False),("float",0.0),("high",20),("negative",-1)):
        add("coordinate_"+label,lambda f,s,value=value:
            change_key(f,("Rc",0,0,INIT),("Rc",value,0,INIT)))
    for label,state in (("boolean",(True,0,0,0)),("short",(1,0,0)),
                        ("digit_high",(1,0,0,10)),("nonrepresentative",(1,0,1,1))):
        add("native_"+label,lambda f,s,state=state:change_native(f,state))
    def bad_tuple_boolean(f,s):
        group = next(xs for xs in f.base.domains.multi_groups if xs[0] in (0,1))
        bad = (bool(group[0]),)+group[1:]
        change_key(f,("SuGroup",0,0,group),("SuGroup",0,0,bad))
    def reversed_tuple(f,s):
        group = next(xs for xs in f.base.domains.multi_groups
                     if tuple(reversed(xs)) not in f.base.domains.multi_groups)
        change_key(f,("SuGroup",0,0,group),("SuGroup",0,0,tuple(reversed(group))))
    add("source_tuple_boolean",bad_tuple_boolean)
    add("source_tuple_reversed",reversed_tuple)
    def bad_output(f,s):
        key = first_key(f,"SuZ")
        change_key(f,key,key[:-1]+(19,))
    def bad_route(f,s):
        key = first_key(f,"SuY")
        change_key(f,key,key[:-1]+(19,))
    add("output_letter_high",bad_output)
    add("route_input_high",bad_route)
    profile,narrow,folded = (MODULES[name] for name in
        ("incoming_profile_adapter","inactive_profile_adapter","folded"))
    add("profile_source_pin",lambda f,s:s.enter_context(
        patch(profile,"__file__",ROOT/"sources"/"profile_output_projection_adapter.py")))
    add("narrow_source_pin",lambda f,s:s.enter_context(
        patch(narrow,"__file__",ROOT/"sources"/"profile_output_projection_adapter.py")))
    add("profile_module_identity",lambda f,s:s.enter_context(
        patch(narrow,"profile",SimpleNamespace())))
    def boolean_representative(f,s):
        values=list(profile.REPRESENTATIVES); values[0]=False
        s.enter_context(patch(profile,"REPRESENTATIVES",tuple(values)))
    def extra_init_alias(f,s):
        values=list(profile.REPRESENTATIVES); values[1]=0
        s.enter_context(patch(profile,"REPRESENTATIVES",tuple(values)))
    add("representative_boolean",boolean_representative)
    add("extra_initial_alias",extra_init_alias)
    add("folded_loaded_path",lambda f,s:s.enter_context(
        patch(folded,"__file__",ROOT/"sources"/"profile_output_projection_adapter.py")))
    add("initial_shape",lambda f,s:s.enter_context(patch(folded,"INIT",["INIT"])))
    add("table_changed",lambda f,s:setattr(f,"table_path",OUTPUT/"fixtures"/"table_changed.json"))
    add("table_missing",lambda f,s:setattr(f,"table_path",OUTPUT/"fixtures"/"absent_table.json"))
    add("table_symlink",lambda f,s:setattr(f,"table_path",OUTPUT/"fixtures"/"table_symlink.json"))
    return cases

def refusal(kind, inventory, label, mutate=None, *, positional=False, fixture=None):
    f = fixture or Fixture(inventory,kind,copy_pool=True,forbid_append=True)
    with contextlib.ExitStack() as stack:
        if mutate is not None:
            mutate(f,stack)
        before = snapshot(f)
        old_calls = dict(FORBIDDEN)
        try:
            invoke(kind,f,"refusal_"+kind+"_"+label,positional=positional)
        except (ValueError,TypeError) as error:
            exception,message = type(error).__name__,str(error)
        else:
            raise AssertionError("Expected preflight refusal: "+kind+"/"+label)
        need(snapshot(f)==before and FORBIDDEN==old_calls,
             "Refusal mutated clauses, typed IDs, records or markers")
        RESULT["refusals"].append({"kind":kind,"case":label,"exception":exception,
                                  "message":message,"mutation":False,
                                  "snapshot_sha256":digest(canonical(before))})
        checkpoint()

def emission_failure(kind, inventory, mode):
    f = Fixture(inventory,kind,failure=mode)
    started,applied = MARKERS[kind]
    setattr(f,started,False); setattr(f,applied,False)
    before = snapshot(f)
    expected_error = InjectedEmissionFailure if mode=="after_first_append" else ValueError
    try:
        invoke(kind,f,"emission_failure_"+kind+"_"+mode)
    except expected_error as error:
        failure = {"exception":type(error).__name__,"message":str(error)}
    else:
        raise AssertionError("Injected emission failure did not occur")
    expected_count = 1 if mode=="after_first_append" else f.cnf.expected_count
    need(f.cnf.count==expected_count and getattr(f,started) is True and
         getattr(f,applied) is False and
         mapping_digest(f.ids.obj2id,f.ids.top)==inventory.fingerprint and
         f.cnf.prefix==before["journal"]["prefix"], "Failed-emission retention differs")
    failed_state = snapshot(f)
    try:
        invoke(kind,f,"failed_emission_retry_"+kind+"_"+mode)
    except ValueError as error:
        retry = {"exception":type(error).__name__,"message":str(error)}
    else:
        raise AssertionError("Partial emission was allowed to restart")
    need(snapshot(f)==failed_state, "Retry appended after a failed emission")
    RESULT["emission_failures"].append({
        "kind":kind,"mode":mode,"original_failure":failure,"retry_refusal":retry,
        "retained_appends":f.cnf.count,"started":True,"applied":False,
        "retry_mutation":False,"retained_stream_sha256":f.cnf.raw_hash.hexdigest(),
        "failed_state_sha256":digest(canonical(failed_state)),
        "rollback_claimed":False})
    checkpoint()

def main():
    global RESULT, OUTPUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",required=True)
    parser.add_argument("--binding",required=True)
    args = parser.parse_args()
    OUTPUT = Path(args.output).resolve()
    need(not OUTPUT.exists() and OUTPUT!=ROOT and ROOT not in OUTPUT.parents,
         "Fresh output outside the immutable packet is required")
    OUTPUT.mkdir(parents=True)
    (OUTPUT/"calls").mkdir()
    (OUTPUT/"fixtures").mkdir()
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(300,300))
    started = time.monotonic()
    code = 1
    RESULT = {
      "schema":"p196-first-z-and-rc-projection-controls-v1","status":"RUNNING",
      "program_sha256":digest(Path(__file__).read_bytes()),
      "positive_cases":[],"refusals":[],"emission_failures":[],
      "adapter_calls":CALLS,"forbidden_calls":FORBIDDEN,
      "solver_calls":0,"native_queries":0,"Lean_calls":0,"proof_replays":0,
      "old_controls_repeated":0,"old_clause_emitters_called":0,
      "native_row_census_calls":0,"SAT_variable_allocator_calls":0,
      "full_numeric_CNF_equivalence_claimed":False,
      "joint_witness_acceptance_claimed":False,"synthetic_fixture_is_a_candidate":False,
      "P196":"UNRESOLVED"}
    checkpoint()
    try:
        plan_raw = read_regular(ROOT/"control_plan.json")
        plan = json.loads(plan_raw)
        need(plan["program_sha256"]==RESULT["program_sha256"],"Control program differs")
        review_raw = read_regular(ROOT/"independent_review.json")
        review = json.loads(review_raw)
        need(review["status"]=="PASS_Z_AND_RC_FIRST_PROJECTION_CONTROL_SOURCE_REVIEW" and
             review["program_sha256"]==RESULT["program_sha256"] and
             review["plan_sha256"]==digest(plan_raw),"Exact control-source review required")
        manifest_raw = read_regular(ROOT/"input_manifest.json")
        need(digest(manifest_raw)==plan["input_manifest_sha256"],"Input manifest differs")
        manifest = json.loads(manifest_raw)
        RESULT["inputs_before"] = input_readback(manifest)
        binding_path = Path(args.binding).resolve()
        need(binding_path==ROOT/"actual_proof_binding.json",
             "Only the separately reviewed actual binding path is permitted")
        binding_raw = read_regular(binding_path)
        binding_review_raw = read_regular(ROOT/"actual_proof_binding_review.json")
        RESULT["proof_binding_sha256"] = digest(binding_raw)
        RESULT["proof_binding_review_sha256"] = digest(binding_review_raw)
        RESULT["proof_gates"] = actual_proof_gate(
            binding_raw,binding_review_raw,plan_raw,RESULT["program_sha256"])
        rc_raw = read_regular(ROOT/"proofs"/"accepted_rc_verification.json")
        need(digest(rc_raw)==RC_PRIMARY_SHA,"Accepted Rc baseline changed")
        RESULT["accepted_Rc_primary_sha256"] = digest(rc_raw)
        table_raw = read_regular(ROOT/"data"/"quotient_table.json",1024*1024)
        domains = Domains(table_raw)
        load_modules()
        catalogs = {kind:case_catalog(kind) for kind in ("z","rc")}
        for kind,cases in catalogs.items():
            need([label for label,mutate,positional in cases]==plan["negative_case_names"][kind],
                 "Exact refusal catalog differs before any target invocation")
        need(plan["positive_cases"]==[
             ["z",20,"linear"],["rc",20,"linear"],
             ["z",21,"reversed_gapped"],["rc",21,"reversed_gapped"],
             ["z",23,"linear"],["rc",23,"linear"],
             ["z",36,"reversed_gapped"],["rc",36,"reversed_gapped"]],
             "Exact positive case plan differs")
        (OUTPUT/"fixtures"/"table_changed.json").write_bytes(table_raw+b"\n")
        (OUTPUT/"fixtures"/"table_symlink.json").symlink_to(ROOT/"data"/"quotient_table.json")
        repeated = {}
        for n,order in ((20,"linear"),(21,"reversed_gapped"),(23,"linear"),(36,"reversed_gapped")):
            inventory = Inventory(n,domains,order)
            for kind in ("z","rc"):
                fixture = positive(kind,inventory)
                if n==20:
                    repeated[kind]=fixture
                else:
                    del fixture
            if n!=20:
                del inventory
        small = repeated["z"].base
        for kind in ("z","rc"):
            refusal(kind,small,"already_applied",fixture=repeated[kind])
        del repeated
        for kind in ("z","rc"):
            for label,mutate,positional in catalogs[kind]:
                refusal(kind,small,label,mutate,positional=positional)
        for kind in ("z","rc"):
            for mode in ("after_first_append","postcondition"):
                emission_failure(kind,small,mode)
        need(FORBIDDEN=={} and CALLS=={"z":79,"rc":79} and
             len(RESULT["positive_cases"])==8 and len(RESULT["refusals"])==142 and
             len(RESULT["emission_failures"])==4,"First control execution scope differs")
        RESULT["inputs_after"] = input_readback(manifest)
        need(RESULT["inputs_before"]==RESULT["inputs_after"],"Bound source inputs changed")
        need(read_regular(ROOT/"control_plan.json")==plan_raw and
             read_regular(ROOT/"independent_review.json")==review_raw and
             read_regular(binding_path)==binding_raw and
             read_regular(ROOT/"actual_proof_binding_review.json")==binding_review_raw and
             digest(Path(__file__).read_bytes())==RESULT["program_sha256"],
             "Control/review/proof-binding source changed")
        for row in RESULT["proof_gates"]:
            raw = read_regular(ROOT/row["primary_path"])
            need(len(raw)==row["primary_bytes"] and digest(raw)==row["primary_sha256"],
                 "Accepted proof report changed during controls")
        RESULT["sizes"] = [
          {"states":n,
           "z_record":next(x["projection_record"] for x in RESULT["positive_cases"]
                           if x["kind"]=="z" and x["states"]==n),
           "rc_record":next(x["projection_record"] for x in RESULT["positive_cases"]
                            if x["kind"]=="rc" and x["states"]==n)}
          for n in (20,21,23,36)]
        RESULT["status"]="PASS_FIRST_Z_AND_RC_PROJECTION_CONTROLS"
        code=0
    except BaseException as error:
        RESULT["status"]="FAIL_FIRST_Z_AND_RC_PROJECTION_CONTROLS"
        RESULT["error"]={"type":type(error).__name__,"message":str(error),
                         "traceback":traceback.format_exc()}
    finally:
        RESULT["active_call"]=ACTIVE_CALL
        RESULT["wall_seconds"]=time.monotonic()-started
        RESULT["exit_code"]=code
        checkpoint()
    print(json.dumps({"status":RESULT["status"],"adapter_calls":CALLS,
                      "positive_cases":len(RESULT["positive_cases"]),
                      "refusals":len(RESULT["refusals"]),
                      "emission_failures":len(RESULT["emission_failures"]),
                      "forbidden_calls":FORBIDDEN,"exit_code":code},sort_keys=True))
    return code

if __name__=="__main__":
    raise SystemExit(main())
