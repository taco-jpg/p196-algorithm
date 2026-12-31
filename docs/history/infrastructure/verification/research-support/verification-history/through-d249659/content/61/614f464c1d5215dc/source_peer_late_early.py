"""Read-only intake of the two completed Root1213 source/API peers.
No peer script, finite calculation, compiler, checker or provider action is run.
Original source-only labels are retained; runtime registration is separate.
"""
import json
import re
from pathlib import PurePosixPath

SPECS = json.loads(r'''[{"short":"late1213","module":"P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse","full":2,"checks":25,"assessments":7,"provider_count":26,"node_count":27,"edge_count":42,"accepted":26,"pending":0,"plan_status":"SOURCE_ONLY_UNCOMPILED","map_schema":"p196.late1213.distinct-peer-publication.v1","report_schema":"p196.late1213.distinct-peer.v1","status":"SOURCE_API_PASS_NATIVE_PENDING","pins":{"map":{"bytes":793,"sha256":"39d86e1fa8be565a06f5d00f9cee1f1df6e132a2a937245c478d1ee50d53196f","git_blob":"dbfdb72558ef6bae659e9d2c6c6c5cba6d0ffd5d"},"report":{"bytes":3784,"sha256":"c90e0874ea7a400b7db09ef08d2c76a6ff8e02ea77dbe77014338fbf993185ef","git_blob":"6da55bd2c31c555e221624ca2ebd0d60c07f0158"},"inputs":{"bytes":66538,"sha256":"47a135c2b846a43f2afde8b34ff991204b369c38f79b0c5a42939d1e66fbcf8c","git_blob":"40800839dd6230528279afa25fe573ab687a1837"},"checker":{"bytes":5884,"sha256":"f012d4735842a20c12b3ce38d9fc709234733a40ed841a743c589d068faa6b1f","git_blob":"a99c6d4c4ef520c1db643c9abaf6ed710c574bc2"},"source":{"bytes":2467,"sha256":"eeea62c4cf48c8306a44aa26beac3c2c22bc353ad203c1741813fafcd7cd6802","git_blob":"5bea0d0fbe01252a21001a3e9e41b18be9b912ba"},"audit":{"bytes":892,"sha256":"855ed3c3d1468bbd3983a18a85a15eab1363da12555033169d7fc5b11123fbcc","git_blob":"3fdfb26afb7922946cd3bd0027ac1c2e2b10729d"},"plan":{"bytes":40445,"sha256":"13ee1afe3241321ba2f2c0e47c9cd06ac1b40a88760343d344a2283dadb371c7","git_blob":"a331535c47c0e39a42248c32a13715456af9b8b6"}},"payloads":{"check_peer.mjs":{"bytes":5884,"sha256":"f012d4735842a20c12b3ce38d9fc709234733a40ed841a743c589d068faa6b1f","git_blob":"a99c6d4c4ef520c1db643c9abaf6ed710c574bc2"},"peer_inputs.json":{"bytes":66538,"sha256":"47a135c2b846a43f2afde8b34ff991204b369c38f79b0c5a42939d1e66fbcf8c","git_blob":"40800839dd6230528279afa25fe573ab687a1837"},"peer_report.json":{"bytes":3784,"sha256":"c90e0874ea7a400b7db09ef08d2c76a6ff8e02ea77dbe77014338fbf993185ef","git_blob":"6da55bd2c31c555e221624ca2ebd0d60c07f0158"}},"headers":{"actual_late_twelve_thirteen_three_family_impossible":"\n    (t L j : Nat) (d : Nat → Nat)\n    (hj : j < 2)\n    (hcan : Canonical (orbit 196 t) d L)\n    (ht : 100 ≤ t)\n    (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False","retained_palindrome_entry_membership":" :\n    Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧\n      Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0]"},"audit_checks":["Direct196Overflow.BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible :\n  ∀ (t L j : Nat) (d : Nat → Nat),\n    j < 2 →\n    Canonical (orbit 196 t) d L →\n    100 ≤ t →\n    wordPrefix (columnSum d L) 3 = [12,13,3+9*j] →\n    False","Direct196Overflow.BFwdW3LateTwelveThirteenReuse.retained_palindrome_entry_membership :\n  Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧\n    Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0]"],"endpoints":["Direct196Overflow.BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible","Direct196Overflow.BFwdW3LateTwelveThirteenReuse.retained_palindrome_entry_membership"],"assessments_text":["The time100 lower bound is explicit. No early-time statement follows from the late supplier.","The one actual canonical row d,L is retained through both bit cases. The contradiction uses the exact inherited membership for that row.","The two lookup reductions are new reuse interfaces for existing exclusions, with zero new late-exclusion credit.","The retained entry theorem is abstract set membership only. It does not establish reachability or an actual palindrome.","The full imported checks preserve every quantified parameter and premise of both public statements.","No old closure or initial-membership proof was replayed during this review. Source compilation remains pending.","The original late-prefix theorem was read in full; its width and column representation transfer are consumed unchanged."]},{"short":"early1213","module":"P196.Direct196Overflow.BFwdW3TwelveThirteenReuse","full":1,"checks":22,"assessments":7,"provider_count":27,"node_count":28,"edge_count":43,"accepted":26,"pending":1,"plan_status":"SOURCE_ONLY_UNCOMPILED_PENDING_LATE_PARENT","map_schema":"p196.all-time1213.distinct-peer-publication.v1","report_schema":"p196.all-time1213.distinct-peer.v1","status":"SOURCE_API_PASS_NATIVE_PENDING","pins":{"map":{"bytes":1187,"sha256":"034456097db8912f8728b0e21538cf449df91bc6d88c91b2a0715ac582b5a64f","git_blob":"9aea379efb81b846bc9a0add98dece6c2afc8133"},"report":{"bytes":22558,"sha256":"2534b913d703aa722b34235c142b05c501b23164cecccfc2123ad672a877b379","git_blob":"557a656e3c3cb6aa7368d19127f55aef8121c1a4"},"inputs":{"bytes":57679,"sha256":"8f6ed10212d140edf282f1455be74ec345ba8c7aafbdb31a1b5f43907814f66b","git_blob":"d4b6022e87ed5b3d1fea51f4399d9627b11d5b9a"},"checker":{"bytes":5854,"sha256":"86f6768e18cd7fb6da70247fae4b01d339cb35941772ebd0afe956f0d8e5005e","git_blob":"89113c6fcdc49686def9d07d4b85574edeba86a7"},"source":{"bytes":4151,"sha256":"e657bbbc3a0c8cba49123e5d975e4b79f8877df7e9a9ab633616ec898f502759","git_blob":"fda07fce3e2d965617fc4f6d05c068dace20205f"},"audit":{"bytes":519,"sha256":"eaf4d40d6e6bd9edce9b528ceb2d33b81997c7e6917e147cc2f81139841b7ef2","git_blob":"2f5c380f5435e6910e52b9180b4d36e275962dd2"},"plan":{"bytes":42183,"sha256":"106c6d732d5dd74ee50ea979e1ecdd612e00c05510ed055ab0adb06655f61beb","git_blob":"14608797b8431586aa0ddff6bd284dd3bf2f871e"}},"payloads":{"check_peer.mjs":{"bytes":5854,"sha256":"86f6768e18cd7fb6da70247fae4b01d339cb35941772ebd0afe956f0d8e5005e","git_blob":"89113c6fcdc49686def9d07d4b85574edeba86a7"},"peer_inputs.json":{"bytes":57679,"sha256":"8f6ed10212d140edf282f1455be74ec345ba8c7aafbdb31a1b5f43907814f66b","git_blob":"d4b6022e87ed5b3d1fea51f4399d9627b11d5b9a"},"peer_report.json":{"bytes":22558,"sha256":"2534b913d703aa722b34235c142b05c501b23164cecccfc2123ad672a877b379","git_blob":"557a656e3c3cb6aa7368d19127f55aef8121c1a4"}},"headers":{"actual_twelve_thirteen_three_family_impossible":"\n    (t L j : Nat) (d : Nat → Nat)\n    (hj : j < 2)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False"},"audit_checks":["Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible :\n  ∀ (t L j : Nat) (d : Nat → Nat),\n    j < 2 →\n    Canonical (orbit 196 t) d L →\n    wordPrefix (columnSum d L) 3 = [12,13,3+9*j] →\n    False"],"endpoints":["Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible"],"assessments_text":["The structural fuel48 is a computational choice. Exact value and positive lead are checked inside the closed proposition, so no unchecked width bound becomes a premise.","The finite claim ranges over exactly Fin100. The public split at100 leaves neither a gap nor a repeated need for an unbounded computation.","Modulo10 supplies all numeric digit bounds; the finite positive length, positive lead and exact value supply the other canonical premises.","Canonical uniqueness compares the same orbit value, gives L=W and all in-range digit equalities, including the reflected index.","Both three-column inequalities are transferred through a full prefix equality to the supplied d,L, not to a fresh unrelated witness.","The late family interface remains a pending native dependency. No335/338 result or uncompiled parent is counted as accepted.","Root independently recomputed100 integer rows using arithmetic digit extraction and numeric reversal; this is review evidence, not a replacement for kernel verification."]}]''')

def normal(row):
    return {"bytes": row["bytes"], "sha256": row["sha256"],
            "git_blob": row.get("git_blob", row.get("blob"))}

def verify_source_peers(C, W, exact, need):
    need(len(C["targets"]) == 2, "exact late then early1213 intake scope")
    def read(relative_path, expected):
        p = PurePosixPath(relative_path)
        need(not p.is_absolute() and ".." not in p.parts,
             "owned peer input path " + relative_path)
        data = (W / relative_path).read_bytes()
        exact(data, expected)
        return data

    plans = []
    for target, spec in zip(C["targets"], SPECS):
        short, pins = spec["short"], spec["pins"]
        peer_root = "peers/" + short + "/"
        mp = json.loads(read(peer_root + "path_map.json", pins["map"]))
        need(mp["schema"] == spec["map_schema"] and
             mp["status"] == spec["status"],
             short + " exact completed original peer map")
        names = [r.get("relative_path", r.get("name")) for r in mp["files"]]
        need(names == list(spec["payloads"]) and len(set(names)) == 3,
             short + " all three original peer payloads in order")
        payloads = {}
        for name, row in zip(names, mp["files"]):
            expected = spec["payloads"][name]
            need(row["git_blob"] == expected["git_blob"],
                 short + " original payload identity " + name)
            if "bytes" in row:
                need(row["bytes"] == expected["bytes"],
                     short + " original payload size " + name)
            if "sha256" in row:
                need(row["sha256"] == expected["sha256"],
                     short + " original payload digest " + name)
            # The original maps omit some digest/size fields. The complete,
            # independently fetched bodies are fixed by all three pins here.
            payloads[name] = read(peer_root + name, expected)

        report = json.loads(payloads["peer_report.json"])
        inputs = json.loads(payloads["peer_inputs.json"])
        need(report["schema"] == spec["report_schema"] and
             report["status"] == spec["status"] and
             report["reviewer"] == "root",
             short + " completed independent review identity")
        author_key = "source_author" if short == "late1213" else "author"
        need(report[author_key] == "retained169_scope_check",
             short + " source author distinct from reviewer")
        checks, assessments = report["checks"], report["assessments"]
        need(isinstance(checks, list) and len(checks) == spec["checks"] and
             report["passed"] == spec["checks"] and report["failed"] == 0 and
             all(x["pass"] is True and isinstance(x["name"], str) and x["name"]
                 for x in checks),
             short + " complete original check list and counts")
        need(assessments == spec["assessments_text"] and
             len(assessments) == spec["assessments"] and
             all(isinstance(x, str) and x for x in assessments),
             short + " complete seven original assessment bodies")
        if short == "late1213":
            need(mp["passed"] == spec["checks"] and mp["failed"] == 0 and
                 mp["assessments"] == 7,
                 short + " original map count schema")
            need(inputs["pins"] == report["input_pins"],
                 short + " whole reviewed input identity table")
            for key in ("source", "audit", "plan"):
                need(mp[key] == report["input_pins"][key] ==
                     pins[key]["git_blob"], short + " original " + key + " join")
        else:
            need(mp["checks"] == {"passed": 22, "failed": 0, "assessments": 7},
                 short + " original map count schema")
            for key in ("source", "audit"):
                need(normal(mp[key]) == normal(report[key]) ==
                     normal(inputs[key + "_pin"]) == pins[key],
                     short + " original " + key + " join")
            need(isinstance(report["numeric_rows"], list) and
                 len(report["numeric_rows"]) == 100,
                 short + " retained original finite review rows without rerun")
        for key in ("native_actions", "accepted_provider_rebuilds",
                    "accepted_provider_replays"):
            need(report[key] == 0, short + " original review action count " + key)
        need(mp["native_actions"] == 0, short + " original map has no native action")
        # These reports have no findings array. Do not invent one or reconstruct
        # any old result: the complete fixed reports and actual schemas are bound.

        need(target["module"] == spec["module"],
             short + " exact ordered target module")
        source = read(target["source_path"], pins["source"])
        audit = read(target["audit_path"], pins["audit"])
        for key, data in (("source", source), ("audit", audit)):
            need(normal(target[key]) == pins[key],
                 short + " selected complete " + key + " pin")
            need(inputs[key].encode("utf-8") == data,
                 short + " entire reviewed " + key + " body")
        pb = read("input/source_plans/" + short + ".json", pins["plan"])
        plan = json.loads(pb)
        plans.append(plan)
        need(inputs["plan"] == plan, short + " complete reviewed frozen plan")
        need(plan["status"] == spec["plan_status"] and
             plan["native_actions"] == plan["accepted_dependency_rebuilds"] ==
             plan["accepted_dependency_replays"] == 0,
             short + " unchanged source-only provenance and action counts")
        for key in ("source", "audit"):
            need(normal(plan["target"][key]) == pins[key],
                 short + " frozen target " + key + " pin")
        need(plan["target"]["module"] == spec["module"] and
             plan["target"]["full_theorem_assertions"] == spec["full"] and
             plan["target"]["definition_signatures"] == 0 and
             plan["target"]["definition_body_assertions"] == 0,
             short + " complete full type and no-predicate contract")

        s, a = source.decode("utf-8"), audit.decode("utf-8")
        headers = dict(re.findall(r"^theorem (\w+)([\s\S]*?) := by", s, re.M))
        need(headers == spec["headers"] and len(headers) == spec["full"] and
             not re.findall(r"^(?:def|abbrev) ", s, re.M),
             short + " complete public source headers")
        audited = re.findall(r"^#check \(([\s\S]*?)\)\s*(?=\n\n|\Z)", a, re.M)
        need(audited == spec["audit_checks"] and
             len(re.findall(r"^#check\b", a, re.M)) == spec["full"] and
             not re.findall(r"^example\b", a, re.M),
             short + " entire full-type audit assertions")
        namespace = spec["module"].removeprefix("P196.")
        source_prints = re.findall(r"^#print axioms (.+)$", s, re.M)
        source_prints = [x if "." in x else namespace + "." + x
                         for x in source_prints]
        audit_prints = re.findall(r"^#print axioms (.+)$", a, re.M)
        need(target["theorem_endpoints"] == target["endpoints"] ==
             source_prints == audit_prints == spec["endpoints"] ==
             plan["target"]["axiom_endpoints"],
             short + " complete source/audit/current theorem-only endpoints")
        need(re.findall(r"^import (.+)$", a, re.M) == [spec["module"]] and
             re.findall(r"^import (.+)$", s, re.M) == plan["target"]["imports"],
             short + " exact source and audit imports")

        rows, graph, order = plan["providers"], plan["graph"], plan["topological_order"]
        nodes = set(rows) | {spec["module"]}
        need(len(rows) == spec["provider_count"] and
             plan["accepted_provider_count"] == spec["accepted"] and
             plan["pending_provider_count"] == spec["pending"] and
             len(nodes) == len(graph) == len(order) == plan["node_count"] ==
             spec["node_count"] and len(set(order)) == len(order) and
             nodes == set(graph) == set(order),
             short + " complete literal frozen graph")
        position = {m: i for i, m in enumerate(order)}
        edge_count = 0
        for module, deps in graph.items():
            row = plan["target"] if module == spec["module"] else rows[module]
            need(row["imports"] == deps and len(deps) == len(set(deps)),
                 short + " exact import row " + module)
            for dep in deps:
                need(dep in ("Lean", "Std") or
                     (dep in nodes and position[dep] < position[module]),
                     short + " topological import " + module + " -> " + dep)
                edge_count += int(dep in nodes)
        need(edge_count == plan["project_import_edges"] == spec["edge_count"] and
             plan["standard_runtime_roots"] == ["Std"],
             short + " exact project edges and standard roots")
        seen = set()
        def visit(m):
            if m in seen:
                return
            seen.add(m)
            for dep in graph[m]:
                if dep in nodes:
                    visit(dep)
        visit(spec["module"])
        need(seen == nodes, short + " minimal frozen source closure")

    late, early = plans
    late_module = SPECS[0]["module"]
    need({m: r for m, r in early["providers"].items() if m != late_module} ==
         late["providers"], "all 26 inherited provider rows remain literal")
    pending = early["providers"][late_module]
    need(pending["module"] == late_module and
         pending["imports"] == late["target"]["imports"] and
         normal(pending["source"]) == SPECS[0]["pins"]["source"] and
         normal(pending["audit"]) == SPECS[0]["pins"]["audit"] and
         pending["object"] is None and
         pending["verification_status"] == "SOURCE_ONLY_PENDING_NATIVE_AT_AUTHOR_FREEZE" and
         pending["authority"]["native_acceptance_imputed"] is False and
         pending["authority"]["source_plan_git"] == SPECS[0]["pins"]["plan"]["git_blob"] and
         normal(early["inherited_late_plan"]) == SPECS[0]["pins"]["plan"],
         "early packet retains its original pending late-parent qualification")
    # Only source/API intake is certified here. The native runner registers the
    # two targets and supplies actual parent evidence separately in target order.
