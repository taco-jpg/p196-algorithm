#!/usr/bin/env python3
"""Validate original custody schemas without executing accepted proof processes."""
import hashlib, io, json
from pathlib import Path, PurePosixPath
from types import SimpleNamespace

CHUNK = 1048576
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PHASE_LOGS = {"build":"strict-build-0.log", "replay":"official-same-object-replay-0.log",
              "endpoint_audit":"audit-imported-endpoints-0.log"}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def native_actions(name, native, local, old_policy, runtime, dest, utility):
    b = old_policy["targets"][name]
    need(native["module"] == name and native["status"] == "passed" and
         native["stage"] == "complete" and native["source_sha256"] == b["source_sha256"] and
         native["endpoints"] == b["endpoints"] and native["completed_predecessors"] == [] and
         native["predecessor_objects"] == {}, "one original passed native target")
    for flag in ("source_unchanged","object_unchanged","object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(native[flag] is True, "original same-object flag")
    need(native["axioms"] == native["build_axioms"] and
         set(native["axioms"]) == set(b["endpoints"]) and
         all(set(v) <= ALLOWED for v in native["axioms"].values()), "standard exact axiom map")
    original_out = Path(native["source"]).parents[4]
    need(native["source"] == str(original_out/"payload"/b["source"]) and
         native["object"] == str(original_out/"payload"/b["object"]), "one original payload")
    def verify_action(a, relative, command):
        need(a["status"] == "passed" and a["exit_code"] == 0 and a["wall_timeout"] is False and
             a["LEAN_NUM_THREADS"] == "1" and a["cpu_limit_seconds"] == 1200 and
             a["wall_limit_seconds"] == 1200 and a["address_space_limit_bytes"] == 8589934592 and
             len(a["cpu_affinity"]) == 1 and a["name"] == Path(relative).stem and
             a["cwd"] == str(original_out/"payload/sources") and
             a["LEAN_PATH"] == str(original_out/"payload/lib") and
             a["log"] == str(original_out/relative) and a["command"] == command and
             digest(dest/relative) == a["log_sha256"], "exact bounded original action")
    index = old_policy["target_order"].index(name)
    prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
    commands = {
        "build":[runtime["compiler"],"-j1","-DwarningAsError=true","-o",
                 native["object"],native["source"]],
        "replay":[runtime["checker"],name],
        "endpoint_audit":[runtime["compiler"],"-j1","-DwarningAsError=true",
                          str(original_out/prefix/"AuditTarget0.lean")]}
    for key, filename in PHASE_LOGS.items():
        verify_action(native[key], prefix+filename, commands[key])
    generated = dest/prefix/"AuditTarget0.lean"
    need(digest(generated) == native["audit_source_sha256"] and
         generated.read_text() == "import "+name+"\n"+
             "".join("#print axioms "+e+"\n" for e in b["endpoints"]), "original imported audit")
    for key in ("build","endpoint_audit"):
        need(utility.audit_axioms((dest/prefix/PHASE_LOGS[key]).read_text(),b["endpoints"]) ==
             native["axioms"], "original native axiom log")
    if local is not None:
        need(local["status"] == "ISOLATED_ACCEPTANCE" and local["completed_targets"] == [name] and
             local["targets"] == {name:native} and local["actions"] ==
             [native["build"],native["replay"],native["endpoint_audit"]], "original ordered actions")
        audit = "audits/"+name.rsplit(".",1)[1]+".lean"
        log = prefix+"explicit-full-type-and-axiom-audit.log"
        verify_action(local["full_type_audit"], log,
                      [runtime["compiler"],"-j1","-DwarningAsError=true",str(original_out/audit)])
        need(digest(dest/audit) == b["audit_sha256"] and
             utility.audit_axioms((dest/log).read_text(),b["endpoints"]) == native["axioms"],
             "original full expected-type audit")
    return native["axioms"]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def acceptance_source(name, row, ledger, prior_report, policy):
    require(row["source_matches_report"] is True, "original report source: " + name)
    declared = policy["prior_acceptance"]["module_bindings"]
    if name not in declared:
        require(name in ledger and ledger[name] == row["computed_kernel_key"],
                "original native ledger key absent/mismatched: " + name)
        return "original_history_native_ledger"
    require(name not in ledger, "declared prior-only module unexpectedly in History ledger: " + name)
    pin = declared[name]
    trace = next(item for item in row["files"] if item["path"].endswith(".trace"))
    require(pin["source_sha256"] == row["source_sha256"]
            and pin["object_sha256"] == row["olean_sha256"]
            and pin["trace_sha256"] == trace["sha256"]
            and pin["kernel_key"] == row["computed_kernel_key"],
            "declared original Gate12 binding mismatch: " + name)
    require(prior_report["source_modules_sha256"].get(name) == row["source_sha256"]
            and prior_report["phases"]["kernel_replay"]["accepted_module_keys"].get(name)
                == row["computed_kernel_key"], "original Gate12 proof key/source mismatch: " + name)
    return "original_Gate12_official_report"


class OriginalMember:
    """Read-only view of an already authenticated original carrier member."""
    def __init__(self, context, member):
        self.context = context
        self.member = str(member)
    def __truediv__(self, component):
        value = str(component).rstrip("/")
        self.context.relative(value)
        return OriginalMember(self.context, self.member + "/" + value)
    def read_bytes(self):
        return self.context.read(self.member)
    def read_text(self):
        return self.read_bytes().decode("utf-8")
    def open(self, mode):
        need(mode == "rb", "original member is read-only")
        return io.BytesIO(self.read_bytes())

class OriginalSchemas:
    def __init__(self, deps, manifest, reports, read_original, audit, root, relative, match):
        self.deps, self.manifest = deps, manifest
        self.read_original, self.relative, self.match = read_original, relative, match
        self.utility = SimpleNamespace(audit_axioms=audit)
        self.cfg = deps["original_schema_adapter"]["context"]
        def local(pin):
            path = root / relative(pin["path"])
            need(path.is_file() and not path.is_symlink(), "pinned original metadata file")
            raw = path.read_bytes()
            match(raw, pin, pin["path"])
            return json.loads(raw)
        self.custody = local(self.cfg["custody_report"])
        publication = local(self.cfg["custody_publication"])
        self.policy = local(self.cfg["original_policy"])
        need(self.custody["status"] == "AUTHENTICATED_ORIGINAL_INPUTS_ONLY" and
             self.custody["verified_original_provider_count"] == 7 and
             self.custody["original_history_ledger_bytes_unchanged"] is True and
             self.custody["original_isolated_status_preserved"] == "ISOLATED_ACCEPTANCE",
             "original custody validation status")
        need(all(self.custody[k] == 0 for k in ("compiler_invocations","checker_invocations",
             "audit_processes","fresh_native_modules","ref_updates")) and
             self.custody["ledger_entries_created_or_modified"] is False and
             self.custody["receipt_kind_relabeling"] is False and
             self.custody["traces_created"] is False and
             self.custody["new_mathematical_acceptance"] is None, "custody has no new proof claim")
        need(publication["status"] == "ORIGINAL_PROVIDER_CUSTODY_PUBLISHED" and
             publication["source_commit"] == self.cfg["custody_source_commit"] and
             str(publication["run_id"]) == str(self.cfg["custody_run_id"]) and
             str(publication["run_attempt"]) == "1" and publication["proof_processes"] == 0 and
             publication["new_mathematical_acceptance"] is None and publication["ref_updates"] == 0,
             "exact original custody publication")
        need(publication["report"]["canonical"]["sha256"] == self.cfg["custody_report"]["sha256"] and
             publication["report"]["canonical"]["bytes"] == self.cfg["custody_report"]["bytes"] and
             publication["bundle_sha256"] == self.custody["bundle_sha256"], "published report identity")
        self.archive_id = self.cfg["archive_id"]
        archive = next(r for r in deps["archives"] if r["id"] == self.archive_id)
        carrier = self.custody["carrier"]
        need(archive["format"] == carrier["format"] == publication["archive"]["format"] == "tar.gz" and
             archive["bytes"] == carrier["bytes"] == publication["archive"]["bytes"] and
             archive["sha256"] == carrier["sha256"] == publication["archive"]["sha256"],
             "same original compact carrier")
        need(len(archive["parts"]) == len(publication["archive"]["parts"]) == 7 and
             [{k:r[k] for k in ("blob","bytes","sha256","offset")} for r in archive["parts"]] ==
             publication["archive"]["parts"], "same seven original carrier parts")
        self.members = {}
        for row in carrier["members"]:
            relative(row["member"])
            need(row["member"] not in self.members, "unique original carrier members")
            self.members[row["member"]] = dict(archive_id=self.archive_id, **row)
        need(len(self.members) == 365, "exact original carrier inventory")
        original_providers = self.custody["selected_original_providers"]
        selected_modules = {"P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Agent107FoldedTransducer.Agent107TransducerOutput","P196.Agent107FoldedTransducer.Agent107TransducerPath","P196.Direct196Overflow.AZeroAbsorbingHigh","P196.Direct196Overflow.AZeroAbsorbingPair","P196.Direct196Overflow.AZeroFullColumns","P196.Foundations.LychrelDigitSums"}
        expected_raw_modules = {"P196.Direct196Overflow.AZeroFullHighTrap","P196.Direct196Overflow.AZeroGrowingLowerBoundary","P196.Direct196Overflow.AZeroJ4ElevenAPOneContinuation","P196.Direct196Overflow.AZeroJ4ElevenAZeroFPositiveContinuation","P196.Direct196Overflow.AZeroJ4FirstSixteenUpper","P196.Direct196Overflow.AZeroJ4P1CrossedNine","P196.Direct196Overflow.AZeroJ4P1CrossedUpperDefinitions","P196.Direct196Overflow.AZeroJ4P1MixedSixAfterTen","P196.Direct196Overflow.AZeroJ4P1MixedSixAfterTenPhysical","P196.Direct196Overflow.AZeroJ4P1MixedSixNineContinuation","P196.Direct196Overflow.AZeroJ4P1MixedSixNinePhysical","P196.Direct196Overflow.AZeroJ4P1MixedSixNoEleven","P196.Direct196Overflow.AZeroJ4P1SixAfterTenFourthObstruction","P196.Direct196Overflow.AZeroJ4P1SixAfterTenFourthPhysical","P196.Direct196Overflow.AZeroJ4P1SixAfterTenNineTracked","P196.Direct196Overflow.AZeroJ4P1TerminalEightColumnLocalBoundaryWitness","P196.Direct196Overflow.AZeroJ4PNineLowerContinuation","P196.Direct196Overflow.AZeroJ4UpperBoundaryHCarry","P196.Direct196Overflow.AZeroJ4UpperModEleven","P196.Direct196Overflow.AZeroJ4ZeroFLowerPhysical","P196.Direct196Overflow.AZeroJ4ZeroFLowerRun","P196.Direct196Overflow.AZeroJ4ZeroFLowerTransport","P196.Direct196Overflow.AZeroJ4ZeroFZeroFollower","P196.Direct196Overflow.AZeroLowPositiveTailHighTrap","P196.Direct196Overflow.AZeroNongrowingHighMargin","P196.Direct196Overflow.AZeroUpperBalanceConservation"}
        raw_rows = [r for r in deps["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"]
        need(len(original_providers) == 7 and len(deps["modules"]) == 33 and
             {r["module"] for r in deps["modules"]} == selected_modules | expected_raw_modules and
             len(raw_rows) == 26 and {r["module"] for r in raw_rows} == expected_raw_modules and
             selected_modules <= set(original_providers),
             "exact seven historical providers plus twenty-six original raw providers")
        self.providers = {module:original_providers[module] for module in selected_modules}
        self.runtime = self.policy["runtime"]
        need(self.runtime["toolchain"] == manifest["runtime"]["toolchain"] and
             self.runtime["compiler_sha256"] == manifest["runtime"]["compiler_sha256"] and
             self.runtime["checker_commit"] == manifest["runtime"]["checker_source_commit"] and
             self.runtime["checker_sha256"] ==
             "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
             "same fixed native compiler and checker")
        history = self.cfg["history"]
        self.history_manifest = self.json_pin(history["manifest"])
        self.report = self.json_pin(history["report"])
        binding = self.json_pin(history["binding"])
        self.ledger = self.json_pin(history["ledger"])
        need(self.report == reports[history["original_report_id"]] and
             self.report["source_commit"] == self.history_manifest["source_commit"] ==
             history["source_commit"] and self.report["toolchain"] == self.runtime["toolchain"],
             "original report/source/toolchain")
        need(str(self.history_manifest["run_id"]) == str(history["run_id"]) and
             str(self.history_manifest["run_attempt"]) == str(history["run_attempt"]) and
             self.history_manifest["source_closure_complete"] is True and
             self.history_manifest["object_closure_complete"] is True and
             not self.history_manifest["missing_sources"] and not self.history_manifest["missing_objects"],
             "complete original History closure")
        need(binding["status"] == "EXACT_OFFICIAL_LEDGER_COPY" and
             binding["entries_created_or_modified"] is False, "literal original ledger copy")
        for field in ("source_commit","run_id"):
            need(str(binding[field]) == str(history[field]), "original ledger identity")
        need(binding["ledger_sha256"] == history["ledger"]["sha256"] and
             binding["report_sha256"] == history["report"]["sha256"], "original ledger/report hashes")
        accepted = self.report["phases"]["kernel_replay"]["accepted_module_keys"]
        need(len(accepted) == binding["accepted_selected_modules"] == history["selected_module_count"] == 46 and
             all(self.ledger.get(m) == key for m,key in accepted.items()), "original selected report agrees with ledger")
        self.history_rows = {r["module"]:r for r in self.history_manifest["modules"]}
        need(len(self.history_rows) == len(self.history_manifest["modules"]) ==
             self.history_manifest["module_count"] == 289, "unique original History rows")
        for row in deps["modules"]:
            if row["module"] in self.providers:
                self.check_metadata(row)
        self.negative_checks = self.negative_guards()

    def read(self, member):
        self.relative(member)
        need(member in self.members, "member absent from authenticated custody inventory")
        return self.read_original(self.members[member])

    def json_pin(self, pin):
        need(pin == self.members[pin["member"]], "exact original metadata member pin")
        return json.loads(self.read(pin["member"]))

    def check_metadata(self, row):
        module = row["module"]
        need(module in self.providers, "unknown original provider")
        original = self.providers[module]
        need(row["original_custody_provider"] == original and row["new_proof_acceptance"] is None,
             "literal original custody row")
        need(row["acceptance_kind"] == original["proof_evidence_schema"] in
             {"original_history_native_ledger","ISOLATED_ACCEPTANCE"}, "preserve original receipt schema")
        need(row["source"] == self.members[original["files"]["sources"]["member"]] and
             row["object"] == self.members[original["files"]["lib"]["member"]] and
             row["direct_imports"] == original["original_descriptor"]["imports"],
             "same original source/object/import tuple")
        if row["acceptance_kind"] == "original_history_native_ledger":
            need(row["trace"] == self.members[original["files"]["traces"]["member"]] and
                 row["replay_key"] == original["original_ledger_key"] and
                 row["report_id"] == self.cfg["history"]["original_report_id"],
                 "original stored ledger/trace binding")
            old = original["original_history_row"]
            need(old == self.history_rows[module] and old["selected_by_report"] is False and
                 old["current_gate_kernel_acceptance"] is False and old["reported_kernel_key"] is None and
                 old["fresh_replay_status"] == "not_claimed" and
                 old["verification_status"] == "present_unselected_cache_object",
                 "preserve unselected History status")
            need(acceptance_source(module, old, self.ledger, self.report, self.policy) ==
                 "original_history_native_ledger", "original acceptance-source decision")
        else:
            need(row["trace"] is None and row["replay_key"] is None and row["report_id"] is None and
                 original["trace"] is None and original["canonical_ledger_key"] is None and
                 original["original_receipt_status"] == "ISOLATED_ACCEPTANCE",
                 "isolated acceptance has no invented ledger key or trace")

    def negative_guards(self):
        ledger = next(r for r in self.deps["modules"] if r["acceptance_kind"] == "original_history_native_ledger")
        isolated = next(r for r in self.deps["modules"] if r["acceptance_kind"] == "ISOLATED_ACCEPTANCE")
        trials = []
        def trial(name, base, edit):
            altered = json.loads(json.dumps(base))
            edit(altered)
            try:
                self.check_metadata(altered)
            except (AssertionError, ValueError):
                trials.append({"name":name,"status":"REJECTED_EXPECTED"})
            else:
                raise AssertionError("negative schema guard accepted " + name)
        trial("receipt-kind-relabel", isolated, lambda r:r.update(acceptance_kind="RAW_OFFICIAL_CHECKER_RECEIPTS"))
        trial("source-hash", ledger, lambda r:r["source"].update(sha256="0"*64))
        trial("object-length", isolated, lambda r:r["object"].update(bytes=r["object"]["bytes"]+1))
        trial("stored-ledger-key", ledger, lambda r:r.update(replay_key="0"*64))
        trial("selected-report-relabel", ledger,
              lambda r:r["original_custody_provider"]["original_history_row"].update(selected_by_report=True))
        trial("isolated-status-relabel", isolated,
              lambda r:r["original_custody_provider"].update(original_receipt_status="passed"))
        return trials

    def bind(self, row, source, object_data, trace, key):
        self.check_metadata(row)
        module, original = row["module"], row["original_custody_provider"]
        self.match(source, row["source"], module+" original source")
        self.match(object_data, row["object"], module+" original object")
        descriptor = original["original_descriptor"]
        need(descriptor["source_sha256"] == hashlib.sha256(source).hexdigest() and
             descriptor["object_sha256"] == hashlib.sha256(object_data).hexdigest() and
             descriptor["new_compilation"] is False and descriptor["new_replay"] is False,
             "original source/object identities")
        if row["acceptance_kind"] == "original_history_native_ledger":
            self.match(trace, row["trace"], module+" original trace")
            old = original["original_history_row"]
            need(key == hashlib.sha256(self.runtime["toolchain"].encode()+object_data+trace).hexdigest() ==
                 self.ledger[module] == row["replay_key"] == old["computed_kernel_key"] and
                 self.report["source_modules_sha256"][module] == row["source"]["sha256"],
                 "existing original ledger key and source identity")
            old_files = {r["path"]:r for r in old["files"]}
            for suffix, pin in ((".lean",row["source"]),(".olean",row["object"]),(".trace",row["trace"])):
                old_pin = old_files["lean/"+module.replace(".","/")+suffix]
                need(old_pin["bytes"] == pin["bytes"] and old_pin["sha256"] == pin["sha256"],
                     "literal original History member tuple")
            return {"proof_evidence_schema":"original_history_native_ledger",
                    "original_ledger_key":key,"original_history_row":old,
                    "current_report_selected":False,"new_proof_acceptance":None,
                    "source_recompiled":False,"object_replayed":False}
        need(trace is None and key is None, "isolated receipt must retain null trace/key")
        cfg = self.cfg["isolated"][module]
        local_raw = self.read(cfg["receipt"]["member"])
        local = self.json_pin(cfg["receipt"])
        full = self.json_pin(cfg["parent"])
        policy = self.json_pin(cfg["policy"])
        runtime = self.json_pin(cfg["runtime"])
        audit_raw = self.read(cfg["full_type_audit"]["member"])
        need(local_raw.decode("utf-8") == original["original_receipt"]["raw"] and
             audit_raw.decode("utf-8") == original["original_full_type_audit"]["raw"],
             "literal original receipt and full type audit")
        summary = full["targets"][module]
        need(module in full["completed_targets"] and module in full["completed_full_type_audits"] and
             full["status"] == cfg["original_parent_status"] == original["original_parent_status"] and
             str(full["run_id"]) == str(cfg["original_native_run"]) == str(original["original_native_run"]) and
             full["source_commit"] == cfg["source_commit"] and full["run_attempt"] == cfg["run_attempt"] == 1 and
             full["canonical_full_gate_pass"] is False, "original completed module inside its original parent status")
        need(full["policy_sha256"] == cfg["policy"]["sha256"] and
             full["utility_sha256"] == policy["utility_sha256"] == self.policy["utility_sha256"] and
             policy["runtime"] == self.runtime and runtime["status"] == "passed" and
             runtime["compiler_sha256"] == self.runtime["compiler_sha256"] and
             runtime["checker_sha256"] == self.runtime["checker_sha256"], "same original strict runtime")
        for field,wanted in (("threads",1),("cpu_affinity_count",1),("address_space_bytes",8589934592),
                             ("proof_action_cpu_seconds",1200),("proof_action_wall_seconds",1200)):
            need(policy["limits"][field] == wanted, "original resource limit")
        need(summary["status"] == local["status"] == "ISOLATED_ACCEPTANCE" and
             summary["receipt_sha256"] == hashlib.sha256(local_raw).hexdigest() ==
             original["original_receipt"]["pin"]["sha256"] and
             cfg["receipt"]["member"] == cfg["root"]+"/"+summary["receipt"] and
             summary["source_sha256"] == row["source"]["sha256"] and
             summary["object_sha256"] == row["object"]["sha256"] and
             summary["full_type_audit_sha256"] == hashlib.sha256(audit_raw).hexdigest() ==
             policy["targets"][module]["audit_sha256"], "original parent summary binds the complete target receipt")
        native = local["targets"][module]
        need(native["source_sha256"] == row["source"]["sha256"] and
             native["object_sha256"] == row["object"]["sha256"] and
             policy["targets"][module]["imports"] == row["direct_imports"],
             "same original isolated input bytes")
        axioms = native_actions(module, native, local, policy, runtime,
                                OriginalMember(self,cfg["root"]), self.utility)
        need(axioms == summary["axioms"] and native["endpoints"] == summary["endpoints"],
             "original full audited endpoint map")
        return {"proof_evidence_schema":"ISOLATED_ACCEPTANCE",
                "original_parent_status":full["status"],"original_native_run":full["run_id"],
                "original_source_commit":full["source_commit"],"original_receipt":cfg["receipt"],
                "original_full_type_audit":cfg["full_type_audit"],"original_receipt_status":local["status"],
                "original_full_type_stage":local["full_type_audit"],"original_axioms":axioms,
                "canonical_ledger_key":None,"trace":None,"new_proof_acceptance":None,
                "source_recompiled":False,"object_replayed":False}

def prepare(deps, manifest, reports, read_original, audit, root, relative, match, save):
    context = OriginalSchemas(deps,manifest,reports,read_original,audit,root,relative,match)
    save("original-schema-adapter-validation.json", {
        "status":"ORIGINAL_SCHEMA_METADATA_VALIDATED",
        "selected_providers":sorted(context.providers),
        "receipt_kinds":{"original_history_native_ledger":4,"ISOLATED_ACCEPTANCE":3},
        "negative_guards":context.negative_checks,
        "accepted_proof_processes":0,"ledger_writes":0,"receipt_kind_relabeling":False,
        "original_history_current_selected_claim":False,"fresh_mathematical_acceptance":None})
    return context
