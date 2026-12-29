#!/usr/bin/env python3
"""16-module/25-endpoint gate; restore exactly122 originals with immutable historical validation and no original proof reruns."""
import argparse, hashlib, importlib.util, io, json, os, pathlib, re, resource, shutil, signal, stat, subprocess, tarfile, time, zipfile
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
WORK=OUT/"target-work"
SOURCES=WORK/"sources"
OBJECTS=WORK/"objects"
AUDITS=WORK/"audits"
OUT.mkdir(parents=True,exist_ok=True)
MANIFEST=json.loads((HERE/"gate_manifest.json").read_text())
DEPS=json.loads((HERE/"dependency-carriers.json").read_text())
TARGETS=["P196.Direct196Nongrowth.CorrelatedTailHistoryData","P196.Direct196Nongrowth.ActualSuppliedTwentySixWidthClock","P196.Direct196Nongrowth.ActualTailZeroZeroGrowingBoundary","P196.Direct196Nongrowth.ElevenSevenTwoElevenIncoming","P196.Direct196Nongrowth.FiveThirteenTenFifteenIncoming","P196.Direct196Nongrowth.CanonicalTwoNineNineGrowingIncomingChain","P196.Direct196Nongrowth.TwoSixteenFourteenSeventeenIncoming","P196.Direct196Nongrowth.CanonicalTwoNineNineNongrowingFourthIncoming","P196.Direct196Nongrowth.FourteenEightSeventeenIncoming","P196.Direct196Nongrowth.CanonicalTwoNineNineGrowingFourthIncoming","P196.Direct196Nongrowth.CanonicalSevenFourOne","P196.Direct196Nongrowth.CanonicalSevenFourFive","P196.Direct196Nongrowth.CanonicalSevenEightEleven","P196.Direct196Nongrowth.CanonicalSevenFourEightFamily","P196.Direct196Nongrowth.CanonicalTwoNineNineFourthForcedNongrowing","P196.Direct196Nongrowth.CanonicalTwoNineNineNongrowingIncomingChain"]
ALLOWED={"propext","Classical.choice","Quot.sound"}
TOOLCHAIN="leanprover/lean4:v4.19.0"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
ARCHIVES={}
def sha(data): return hashlib.sha256(data).hexdigest()
def save(name,value):
    path=OUT/name;path.parent.mkdir(parents=True,exist_ok=True)
    temporary=path.with_name(path.name+".tmp")
    temporary.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    os.replace(temporary,path)
def relative(name):
    assert isinstance(name,str) and name and "\\" not in name
    path=pathlib.PurePosixPath(name)
    assert not path.is_absolute() and all(p not in ("",".","..") for p in name.split("/")),name
    return path
def match(data,pin,label,archived=False):
    assert re.fullmatch(r"[0-9a-f]{64}",pin["sha256"]) is not None,label
    if pin.get("bytes") is None:
        assert archived and pin.get("size_provenance")=="original_archive_index_before_native",label
    else: assert len(data)==pin["bytes"],"Byte count mismatch: "+label
    assert sha(data)==pin["sha256"],"Hash mismatch: "+label
def module_path(root,module,suffix):
    assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module),module
    return root/(module.replace(".","/")+suffix)
def source_parser():
    pin=MANIFEST["source_parser"];path=ROOT/relative(pin["path"])
    match(path.read_bytes(),pin,"canonical source parser")
    spec=importlib.util.spec_from_file_location("r94_original_lean_source",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module
def active_tree_unchanged():
    base=MANIFEST["base_commit"]
    assert base==os.environ["BASE_COMMIT"]=="65c04074009dfc15152cc169b9ed002d34653964"
    changed=subprocess.check_output(["git","diff","--name-only","--no-renames",base,"--","lean"],cwd=ROOT,text=True)
    assert not changed.strip(),"TARGET_ONLY gate cannot change the active Lean tree"
    assert not subprocess.check_output(["git","ls-files","--others","--exclude-standard","--","lean"],cwd=ROOT,text=True).strip()
    for name in ["AGENTS.md","tools/verify.py","tools/lean_source.py",".github/workflows/verify.yml"]:
        original=subprocess.check_output(["git","show",base+":"+name],cwd=ROOT)
        assert (ROOT/name).read_bytes()==original,name
# SOURCE_ONLY_UNSELECTED: fixed original-full report routing for the future205 proposal.
# This file performs no IO, restore, compilation, replay, or acceptance.
# Invoke only after the unchanged accepted_report loader validates the whole report.

def canonical_report_legacy_view(deps, legacy, reports, manifest):
    """Preserve the complete current report dictionary and isolate the legacy view."""
    expected_report = {
        "id": "original-full",
        "path": "research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/original-accepted-report.json",
        "blob_sha": "fe957dc781a172e73ced728f21e2f10a62d5a337",
        "bytes": 4009636,
        "sha256": "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
        "source_commit": "92af573a93dc23479019fd189ca711318fb086a1"
    }
    expected_module = {
        "module": "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
        "direct_imports": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "replay_key": "f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9",
        "report_id": "original-full",
        "original_acceptance_kind": "EXACT_ORIGINAL_CANONICAL_KEY_WITH_PRESERVED_R92_CARRIER",
        "source": {
            "archive_id": "prefix-foundation",
            "member": "actual-files/lean/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean",
            "bytes": 11637,
            "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da"
        },
        "object": {
            "archive_id": "prefix-foundation",
            "member": "actual-files/lean/.lake/build/lib/lean/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.olean",
            "bytes": 967728,
            "sha256": "d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92"
        },
        "trace": {
            "archive_id": "prefix-foundation",
            "member": "actual-files/lean/.lake/build/lib/lean/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.trace",
            "bytes": 550,
            "sha256": "9e462fb842e38f60ae8793e0501dfdc8929e909ad5fa66d3c0d7f88b91ea7972"
        },
        "acceptance_kind": "ORIGINAL_CANONICAL_REPORT"
    }
    assert legacy["reports"] == [], "The exact historical legacy166 report list must remain empty"
    assert deps["reports"] == [expected_report], "Only the pinned whole original-full report is authorized"
    canonical_rows = [row for row in deps["modules"] if row["acceptance_kind"] == "ORIGINAL_CANONICAL_REPORT"]
    assert canonical_rows == [expected_module], "The canonical original row must remain byte-derived and exact"
    assert set(reports) == {expected_report["id"]}, "The current parsed report dictionary must retain the whole report"
    files = {row["path"]: row for row in manifest["files"]}
    assert len(files) == len(manifest["files"]), "Current manifest paths must be unique"
    expected_pin = {
        "path": expected_report["path"],
        "blob": expected_report["blob_sha"],
        "bytes": expected_report["bytes"],
        "sha256": expected_report["sha256"],
    }
    assert expected_report["path"] in files, "The current manifest must bind the complete original report"
    actual_pin = files[expected_report["path"]]
    assert all(actual_pin[key] == value for key, value in expected_pin.items()), "Original report file identity mismatch"
    legacy_reports = {row["id"]: reports[row["id"]] for row in legacy["reports"]}
    assert legacy_reports == {}, "The unchanged legacy adapter requires its empty parsed report dictionary"
    return legacy_reports

def future_original_closure_binding(DEPS):
    expected = {
        "basis_ready": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c208-next67-selected-READY.json",
            "blob": "ffa72fb7defdbb6520e33b1bd25636ca8ba1a06d",
            "bytes": 6051381,
            "sha256": "716caeeee4f50a12b258810a2168730fbf8b39e4b4572aa5a5e47f8bee338448"
        },
        "historical_five_provider": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c203-c55-c70-physical-fourth-original-custody-proposal.json",
            "blob": "85703594b98b013976205e1d759cc7e1eca51fbf",
            "bytes": 3585361,
            "sha256": "5a5b45886a1ce54c208030b5e1d499c72ac5c7e30222f925667bfcccf509a355"
        },
        "original_custody_review": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c205-c55-c70-original-closure-independent54.json",
            "blob": "e4e9afdd08512392f5ac9e5946cf0f75bc8a77f5",
            "bytes": 50876,
            "sha256": "205631fe7d8a6ecdc2bd73f179162b7f1589d95c71fbdc633d2111d08ae77f50"
        },
        "rebase_review": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c207-fourth17-current200-original-closure-independent37.json",
            "blob": "7be0c43ab4f66b49fbb36fe57f98a8fbc2d9936c",
            "bytes": 168404,
            "sha256": "5c28c0c49e7a8aea512b18ee9f17ea575644f868f3315837fe017e6313119579"
        },
        "frozen_historical_closure": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/inventories/c210-future13-current205-complete-source-closure-UNSELECTED.json",
            "blob": "bd250fa26a0914e31fc2c4517c0ca9b415783212",
            "bytes": 2774418,
            "sha256": "e1a9da485004b0eb025b0c9d32d7ef038c7e28971448b74fec6abbc1a3bcd77e"
        },
        "measured_original_provider": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c210-next67-original-partial-one.json",
            "blob": "533b22a920feec4ad3bb4d71b429cb1d3a6f87be",
            "bytes": 49993,
            "sha256": "2722f02e2e4f8100328ba659d0c82c362ae3571aa87230be9d811275db1fc08f"
        },
        "measured_original_peer": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c210-next67-original-partial-one-independent51.json",
            "blob": "02c8a0cefbe1dcc797bbbcf17b160bfce5240a34",
            "bytes": 908065,
            "sha256": "40f06ce4df78b65094873d8c2c81670025c2e12575de0c8181eed4c7b925ee74"
        },
        "root_admission316": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c210-next67-exact-one-root-admission316.json",
            "blob": "666f68d7c43e74210fc2677871a79bff19f31216",
            "bytes": 43813,
            "sha256": "7f7951459654494cfb9595f833edacec14c8434ad28d7afb34e9a9cc8c8b8631"
        },
        "accepted_bound_c60_c70_review": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c207-accepted-initial-six-earlier-bound-and-head11-reuse-independent60.json",
            "blob": "dd83c8d944c46c4ec8059c8bf90e9f7c527033f8",
            "bytes": 922819,
            "sha256": "416253709ac806e7bd37658eeade32cba59995b4d0571cf97a8e537dd3ebae8e"
        }
    }
    assert DEPS["original_closure_extension"] == expected
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def original_json(pin, label):
        blob = pin.get("blob") or pin["blob_sha"]
        assert pin["path"] in files
        assert files[pin["path"]]["blob"] == blob
        assert all(files[pin["path"]][key] == pin[key] for key in ["bytes", "sha256"])
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), pin["path"]
        data = path.read_bytes()
        match(data, pin, label)
        return json.loads(data)
    basis = original_json(expected["basis_ready"], "literal current205 executed original basis")
    prior = original_json(expected["historical_five_provider"], "whole reviewed historical five provider")
    custody = original_json(expected["original_custody_review"], "independent original custody54")
    rebase = original_json(expected["rebase_review"], "independent current200 rebase37")
    assert custody["all_checks_pass"] is True and rebase["all_checks_pass"] is True
    frozen = original_json(expected["frozen_historical_closure"], "frozen original214 historical basis")
    measured = original_json(expected["measured_original_provider"], "original67 measured one provider")
    measured_peer = original_json(expected["measured_original_peer"], "independent original67 peer51")
    admission = original_json(expected["root_admission316"], "root exact one admission316")
    accepted_reuse = original_json(expected["accepted_bound_c60_c70_review"], "accepted original bound and head11 custody60")
    assert measured_peer["all_checks_pass"] is True and accepted_reuse["all_checks_pass"] is True
    assert admission["provider"] == expected["measured_original_provider"]
    assert admission["independent_review"] == expected["measured_original_peer"]
    assert frozen["whole_c70_context"] == accepted_reuse["whole_original_c70_context"]
    assert frozen["whole_c60_context"] == accepted_reuse["required_c60_context"]
    assert admission["decision"]["previous_admitted_total"] == 315
    assert admission["decision"]["new_admitted_total"] == 316 and admission["decision"]["additions"] == 1
    assert len(basis["modules"]) == 205 and len(basis["archives"]) == 23 and len(basis["raw_intakes"]) == 13
    assert basis["reports"] == []
    historical = frozen["required_original_collections"]
    assert historical["modules"][:205] == basis["modules"]
    assert historical["archives"][:23] == basis["archives"]
    assert historical["raw_intakes"][:13] == basis["raw_intakes"]
    extra_modules = historical["modules"][205:]
    extra_archives = historical["archives"][23:]
    extra_intakes = historical["raw_intakes"][13:]
    assert len(extra_modules) == 9 and len(extra_archives) == 5 and len(extra_intakes) == 4
    assert len(measured["rows"]) == len(measured["archives"]) == len(measured["raw_intakes"]) == 1
    assert measured["rows"][0]["module"] == "P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory"
    assert admission["decision"]["accepted_modules"] == [measured["rows"][0]["module"]]
    assert DEPS["modules"] == basis["modules"] + measured["rows"] + extra_modules
    assert DEPS["archives"] == basis["archives"] + measured["archives"] + extra_archives
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + measured["raw_intakes"] + extra_intakes
    assert DEPS["reports"] == historical["reports"] == prior["missing_canonical_reports"]
    assert extra_modules[:5] == prior["missing_original_rows"]
    assert extra_archives[:4] == prior["missing_archives"]
    assert extra_intakes[:3] == prior["missing_raw_intakes"]
    assert DEPS["original_schema_adapter"] == basis["original_schema_adapter"]
    assert len(prior["missing_original_rows"]) == 5
    assert len(prior["missing_archives"]) == 4 and len(prior["missing_raw_intakes"]) == 3
    assert len(prior["missing_canonical_reports"]) == 1
    assert DEPS["conserved_original_restore_roots"] == basis["requested_roots"]
    assert len(DEPS["conserved_original_restore_roots"]) == 23
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["requested_roots"] == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["requested_roots"] == sorted(set(DEPS["conserved_original_restore_roots"]) | set(DEPS["fresh_import_roots"]) | set(DEPS["retained_original_restore_roots"]))
    additions = {row["module"]: row for row in extra_modules}
    raw_names = ["P196.Prefix10171.Branch1279.PhysicalTransport","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineSmallIncomingObstructions","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoFourSeventeenPrefixIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming"]
    assert [row["module"] for row in extra_modules if row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"] == raw_names
    canonical_rows = [row for row in extra_modules if row["acceptance_kind"] == "ORIGINAL_CANONICAL_REPORT"]
    assert len(canonical_rows) == 1 and canonical_rows[0]["module"] == "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
    assert canonical_rows[0]["report_id"] == "original-full"
    intake_pins = {row["id"]: row for row in DEPS["raw_intakes"]}
    assert len(intake_pins) == len(DEPS["raw_intakes"]) == 18
    branch = original_json(intake_pins["branch89"], "whole original branch89 intake")
    assert branch == prior["branch89_whole_custody"]["complete_intake"]
    assert branch["status"] == "ACCEPTED_TARGET_ONLY_IMPORT_CLOSURE_PINNED"
    assert branch["accepted_run"]["source_commit"] == "3495011088c1c02e29cb819702212b92821bf194"
    assert branch["accepted_run"]["run_id"] == 51664402618 and branch["accepted_run"]["run_attempt"] == 1
    assert branch["accepted_run"]["status"] == "PASSED_TARGET_ONLY"
    assert branch["accepted_run"]["dependency_rebuilds"] == branch["accepted_run"]["dependency_replays"] == 0
    assert branch["scope"]["module_count"] == len(branch["modules"]) == 3
    physical = additions["P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert physical["raw_provenance"]["kind"] == "branch89" and physical["raw_provenance"]["intake_id"] == "branch89"
    assert physical["raw_provenance"]["source_commit"] == branch["accepted_run"]["source_commit"]
    assert int(physical["raw_provenance"]["run_id"]) == branch["accepted_run"]["run_id"]
    physical_records = [row for row in branch["modules"] if row["module"] == physical["module"]]
    assert len(physical_records) == 1
    for kind in ["source", "object"]:
        assert all(physical_records[0][kind][key] == physical[kind][key] for key in ["bytes", "sha256"])
    assert physical_records[0]["imports"] == physical["direct_imports"]
    whole_globals = {}
    for cohort_key, intake_id, count, endpoint_count, source_commit, run_id, chosen in [
        ("c55_complete_cohort", "r94-direct-after-four-five-twelve-accepted", 5, 12, "85b0fe62b615d9511dfd1aaaff668214fa8cee72", 51772936476,
         ["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming", "P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineSmallIncomingObstructions"]),
        ("c70_complete_cohort", "r94-direct-requests-seven-ten-retry2-accepted", 7, 10, "44b4f8e27278546423d5e72dca16a601b48d452c", 51805610265,
         ["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound", "P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixIncoming", "P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory", "P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming"])
    ]:
        cohort = prior[cohort_key]
        intake = original_json(intake_pins[intake_id], "whole original " + cohort_key)
        assert intake == cohort["original_complete_global"]["body"]
        assert intake == json.loads(cohort["original_complete_global"]["complete_raw"])
        assert intake["status"] == "passed" and intake["verification_scope"] == "TARGET_ONLY"
        assert intake["source_commit"] == source_commit == cohort["original_run"]["source_commit"]
        assert cohort["original_run"]["run_id"] == run_id and cohort["original_run"]["run_attempt"] == 1
        assert len(intake["modules"]) == len(intake["targets"]) == cohort["original_module_count"] == count
        assert intake["fresh_target_compilations"] == intake["fresh_target_official_replays"] == count
        assert intake["endpoint_count"] == intake["explicit_imported_type_audits"] == endpoint_count
        assert intake["accepted_dependency_rebuilds"] == intake["accepted_dependency_replays"] == 0
        assert intake["canonical_verifier_invoked"] is False
        assert [row["module"] for row in intake["modules"]] == intake["targets"]
        historical_chosen = chosen if cohort_key == "c55_complete_cohort" else ["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound"]
        assert cohort["selected_members_in_this_proposal"] == historical_chosen
        if cohort_key == "c70_complete_cohort":
            assert cohort["whole_original_rows"] == frozen["whole_c70_context"]["whole_original_rows"]
            assert cohort["original_complete_global"]["body"] == frozen["whole_c70_context"]["global"]["body"]
        original_rows = {row["module"]: row for row in cohort["whole_original_rows"]}
        assert len(original_rows) == count
        for module in chosen:
            row = additions[module]
            assert row == original_rows[module]
            raw = row["raw_provenance"]
            assert raw["kind"] == "pair94" and raw["intake_id"] == intake_id
            assert raw["source_commit"] == source_commit and int(raw["run_id"]) == run_id
            members = [member for member in intake["modules"] if member["module"] == module]
            assert len(members) == 1
            member = members[0]
            assert member["status"] == "passed" and member["verification_scope"] == "TARGET_ONLY"
            assert member["source_commit"] == source_commit and int(member["run_id"]) == run_id and member["attempt"] == "1"
            assert member["same_object_preserved"] is True
            assert member["target_lake_trace"] is None and member["canonical_accepted_module_key"] is None
            for kind in ["source", "object"]:
                assert all(member[kind][key] == row[kind][key] for key in ["bytes", "sha256"])
            assert all(member["imported_audit_source"][key] == raw["audit_source"][key] for key in ["bytes", "sha256"])
            assert member["endpoints"] == raw["endpoints"] and member["observed_axioms"] == raw["observed_axioms"]
        whole_globals[cohort_key] = intake
    c60 = frozen["whole_c60_context"]
    c60_intake = original_json(intake_pins["r94-neutral-left-right-four-six-accepted"], "whole original c60 intake")
    assert c60_intake == c60["whole_original_global"]["body"] == json.loads(c60["whole_original_global"]["complete_raw"])
    assert c60_intake["status"] == "passed" and c60_intake["verification_scope"] == "TARGET_ONLY"
    assert c60_intake["source_commit"] == "6a1a0d57aad113d7a148fe242d15dfb446f70bcc"
    assert len(c60_intake["modules"]) == len(c60_intake["targets"]) == 4
    assert c60_intake["fresh_target_compilations"] == c60_intake["fresh_target_official_replays"] == 4
    assert c60_intake["endpoint_count"] == c60_intake["explicit_imported_type_audits"] == 6
    assert c60_intake["accepted_dependency_rebuilds"] == c60_intake["accepted_dependency_replays"] == 0
    assert c60_intake["canonical_verifier_invoked"] is False
    assert [row["module"] for row in c60_intake["modules"]] == c60_intake["targets"]
    c60_row = additions["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoFourSeventeenPrefixIncoming"]
    assert c60_row == c60["row"]
    c60_raw = c60_row["raw_provenance"]
    assert c60_raw["kind"] == "pair94" and c60_raw["intake_id"] == "r94-neutral-left-right-four-six-accepted"
    assert c60_raw["source_commit"] == c60_intake["source_commit"] and int(c60_raw["run_id"]) == 51791185841
    c60_members = [member for member in c60_intake["modules"] if member["module"] == c60_row["module"]]
    assert len(c60_members) == 1
    c60_member = c60_members[0]
    assert c60_member["status"] == "passed" and c60_member["verification_scope"] == "TARGET_ONLY"
    assert c60_member["source_commit"] == c60_intake["source_commit"] and int(c60_member["run_id"]) == 51791185841 and c60_member["attempt"] == "1"
    assert c60_member["same_object_preserved"] is True
    assert c60_member["target_lake_trace"] is None and c60_member["canonical_accepted_module_key"] is None
    for kind in ["source", "object"]:
        assert all(c60_member[kind][key] == c60_row[kind][key] for key in ["bytes", "sha256"])
    assert all(c60_member["imported_audit_source"][key] == c60_raw["audit_source"][key] for key in ["bytes", "sha256"])
    assert c60_member["endpoints"] == c60_raw["endpoints"] and c60_member["observed_axioms"] == c60_raw["observed_axioms"]
    whole_globals["c60_complete_cohort"] = c60_intake
    assert prior["c70_complete_cohort"]["historical_root_independent_review_field"] is None
    binding = {
        "status": "EXACT_CURRENT205_MEASURED_ONE_AND_NINE_HISTORICAL_ORIGINALS_BOUND",
        "input_pins": expected,
        "selected_new_RAW_modules": raw_names,
        "canonical_original_module": canonical_rows[0]["module"],
        "complete_canonical_report_pin": DEPS["reports"][0],
        "whole_branch89_intake": branch,
        "whole_original_pair_globals": whole_globals,
        "historical_c70_root_review_remains_null": True,
        "requested_roots": DEPS["requested_roots"],
        "conserved_current205_roots": DEPS["conserved_original_restore_roots"],
        "fresh_import_roots": DEPS["fresh_import_roots"],
        "selected_original_modules": 215,
        "measured_original_admission": expected["root_admission316"],
        "accepted_dependency_rebuilds": 0,
        "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0
    }
    save("priority14-original-ten-context-binding.json", binding)
    return binding


def next15_original_closure_binding(DEPS):
    expected = {"basis_ready":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c211-priority14-selected-READY.json","blob":"456e94b74397f499683ebc128bc735bbec5a8a1e","bytes":6429300,"sha256":"82d6bf42ab29f74cdcd3adfa4f548ade2c6f748bb95195ea97e3264b2a4a0eda"},"provider":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c212-priority14-original-partial-ten.json","blob":"fb212e1a8fc2e429b4fe3b376e521bb10fa8079f","bytes":134431,"sha256":"c5ced4a06dbe01e0b04022dab21a71df86be3a7d7cfe5387c46d602bfafd8798"},"provider_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c212-priority14-original-partial-ten-independent58.json","blob":"37c618f4236a5c339391205ebc22808669c1786c","bytes":1870916,"sha256":"10e7eef6f4dec20f048788af3ff1be6b2bcc30232ad7f9da7c18a99e07fbbced"},"root_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c212-priority14-original-partial-ten-root162.json","blob":"849a0a74e6b4ae3a2613b3838516d7ff8161adde","bytes":567811,"sha256":"b4949720a8044eb8e83fad389ba2e0d0d6a4509c46a3de0f4e622fde5c9a046d"},"root_admission":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c213-priority14-exact-ten-root-admission326.json","blob":"0517352f9e3a6d604eb99cfd81a45882b17379d4","bytes":264084,"sha256":"a9d9f4d7236e6c0f7ddd9f648cca204d02247a8b181e4a08bb5cbca126ecdac7"}}
    assert DEPS["current_original_extension"] == expected
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_json(pin, label):
        assert pin["path"] in files
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"])
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), pin["path"]
        data = path.read_bytes()
        match(data, pin, label)
        return json.loads(data)
    basis = exact_json(expected["basis_ready"], "whole executed priority14 original215 basis")
    provider = exact_json(expected["provider"], "original priority14 ten-module partial94 provider")
    peer = exact_json(expected["provider_peer"], "genuine independent original-ten provider review")
    intake = exact_json(expected["root_intake"], "whole original priority14 intake162")
    admission = exact_json(expected["root_admission"], "root exact ten admission326")
    assert peer["all_checks_pass"] is True and intake["all_checks_pass"] is True
    for field_path, value in [[["all_checks_pass"],True],[["decision","previous_admitted_total"],316],[["decision","new_admitted_total"],326],[["decision","additions"],10],[["decision","accepted_modules"],["P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FourFourteenFifteenFourthPorts","P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth","P196.Direct196Nongrowth.FourNineFifteenLargeFourthIncoming","P196.Direct196Nongrowth.FourNineFifteenLargeFourthObstruction","P196.Direct196Nongrowth.NineNineElevenFourthPorts","P196.Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction","P196.Direct196Nongrowth.NineNineElevenFourStepFourthRefinement","P196.Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth"]]]:
        actual = admission
        for key in field_path:
            assert key in actual
            actual = actual[key]
        assert actual == value, field_path
    assert provider["root_intake"] == expected["root_intake"]
    assert intake["source_inputs"]["ready"] == expected["basis_ready"]
    assert intake["source_commit"] == "5e2923f24a9cdf6d53f3151176fce803a12622f0"
    assert int(intake["run_id"]) == 52150348435 and int(intake["job_id"]) == 161259576206 and int(intake["attempt"]) == 1
    assert intake["evidence_commit"] == "9e923393d0882be1597d602d299431812229d371"
    assert intake["scope"]["completed_modules"] == 10 and intake["scope"]["completed_endpoints"] == 15 and intake["scope"]["completed_explicit_inputs"] == 162
    assert intake["scope"]["original_imports"] == 215 and intake["global_acceptance"] is None
    assert len(basis["modules"]) == 215 and len(basis["archives"]) == 29 and len(basis["raw_intakes"]) == 18 and len(basis["reports"]) == 1
    assert len(provider["rows"]) == 10 and len(provider["archives"]) == len(provider["raw_intakes"]) == 1 and provider["reports"] == []
    assert provider["completed_modules"] == 10 and provider["completed_endpoints"] == 15 and provider["completed_explicit_inputs"] == 162
    assert provider["global_acceptance"] is None
    expected_names = ["P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FourFourteenFifteenFourthPorts","P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth","P196.Direct196Nongrowth.FourNineFifteenLargeFourthIncoming","P196.Direct196Nongrowth.FourNineFifteenLargeFourthObstruction","P196.Direct196Nongrowth.NineNineElevenFourthPorts","P196.Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction","P196.Direct196Nongrowth.NineNineElevenFourStepFourthRefinement","P196.Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth"]
    assert provider["accepted_modules"] == [row["module"] for row in provider["rows"]] == expected_names
    assert provider["unattempted_modules"] == intake["unattempted_modules"] == ["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine"]
    assert DEPS["modules"] == basis["modules"] + provider["rows"]
    assert DEPS["archives"] == basis["archives"] + provider["archives"]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + provider["raw_intakes"]
    for key in ["reports", "original_schema_adapter", "legacy_original_view", "canonical_report_routing", "original_closure_extension"]:
        assert DEPS[key] == basis[key], key
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 225
    assert len(DEPS["archives"]) == 30 and len(DEPS["raw_intakes"]) == 19 and len(DEPS["reports"]) == 1
    assert DEPS["original_current_accepted_total"] == 326
    assert DEPS["conserved_original_restore_roots"] == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {"P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory"})
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["requested_roots"] == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["requested_roots"] == sorted(set(DEPS["fresh_import_roots"]) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    previous_available = basis["available_R94_originals"]
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == previous_available["available_rows"] + provider["rows"]
    assert available["available_archives"] == previous_available["available_archives"] + provider["archives"]
    assert available["available_raw_intakes"] == previous_available["available_raw_intakes"] + provider["raw_intakes"]
    assert available["reports"] == previous_available["reports"]
    assert len(available["available_rows"]) == available["available_row_count"] == 103
    assert len(available["available_raw_intakes"]) == available["available_whole_context_count"] == 39
    assert available["current_accepted_total"] == 326 and available["active_R94_rows"] == 58 and available["archival_only_R94_rows"] == 45
    assert available["active_R94_fields_describe_current215_proposal"] is False and available["active_R94_fields_describe_current225_proposal"] is True
    for key in basis:
        if key.startswith("original_failed_"):
            assert DEPS[key] == basis[key], key
    assert DEPS["pending_source_queue"] == basis["pending_source_queue"]
    historical_binding = future_original_closure_binding(basis)
    binding = {
        "status": "EXACT_CURRENT215_PLUS_ORIGINAL_PRIORITY14_TEN_BOUND",
        "input_pins": expected,
        "complete_historical215_binding": historical_binding,
        "original_new_modules": expected_names,
        "whole_new_global_acceptance": None,
        "original_failed_module": "P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory",
        "original_unattempted_modules": ["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine"],
        "selected_original_modules": 225,
        "selected_archives": 30, "selected_raw_intakes": 19, "selected_full_reports": 1,
        "available_original_rows": 103, "available_whole_contexts": 39,
        "conserved_original_restore_roots": DEPS["conserved_original_restore_roots"],
        "requested_roots": DEPS["requested_roots"],
        "admitted_pool": 326,
        "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0
    }
    save("next15-original-ten-context-binding.json", binding)
    return binding

def repair14_original_closure_binding(DEPS):
    expected = {"basis_ready":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c213-next15-selected-READY-runtime-precision-R1.json","blob":"47c844e2440f9bda476dd54d59a312a00753f51b","bytes":6719871,"sha256":"fbd6dad53c58d22a400f1426461b801592e9d004e2e85f7896d860c1ceed3efc"},"provider":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c215-next15-original-partial-one.json","blob":"765b4983c7eb7325a9b65555e31838ffce7659d6","bytes":44887,"sha256":"679675646b3ceb655e8cf156b9772d6690a955167eeccd552c0f3273a6620bed"},"provider_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c215-next15-original-partial-one-independent56.json","blob":"cc6d8ab8393fda71d1ab34b6c8bfd71afc3c9c00","bytes":2056369,"sha256":"36db995ef1a1b56210cbfa10fe0e17d716ebc1f93974b06ff6083477bdeaa09c"},"root_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c215-next15-original-partial-one-root38.json","blob":"931100030696af2ebd9f96412c6a9f1f2fc9c927","bytes":486774,"sha256":"140b1a8b176d9312b6808a33257571d869a65c008f1e76fb22c89982c5f3626f"},"root_admission":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c215-next15-exact-one-root-admission327.json","blob":"5c40535ef2f0a438de72f449ecd7e506ab9ff9ba","bytes":53407,"sha256":"07c63afc622625fa11af3625dc260b692f626ed1e4147e95ea695a89542e2a14"}}
    assert DEPS["current_original_extension"] == expected
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_json(pin, label):
        assert pin["path"] in files
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"])
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), pin["path"]
        data = path.read_bytes()
        match(data, pin, label)
        return json.loads(data)
    basis = exact_json(expected["basis_ready"], "whole executed current15 original225 basis")
    provider = exact_json(expected["provider"], "original current15 one-module provider")
    peer = exact_json(expected["provider_peer"], "genuine independent original-one provider review")
    intake = exact_json(expected["root_intake"], "whole original current15 intake38")
    admission = exact_json(expected["root_admission"], "root exact one admission327")
    assert peer["all_checks_pass"] is True and intake["all_checks_pass"] is True and admission["all_checks_pass"] is True
    assert peer["subjects"]["root_intake"] == expected["root_intake"] and peer["subjects"]["provider"] == expected["provider"]
    assert admission["root_intake"] == expected["root_intake"] and admission["independent_review"] == expected["provider_peer"] and admission["provider"] == expected["provider"]
    assert admission["decision"]["previous_admitted_total"] == 326 and admission["decision"]["new_admitted_total"] == 327 and admission["decision"]["additions"] == 1
    expected_names = ["P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory"]
    assert admission["decision"]["accepted_modules"] == expected_names
    assert provider["root_intake"] == expected["root_intake"]
    assert intake["source_inputs"]["ready"] == expected["basis_ready"]
    assert intake["source_commit"] == "56413d13bb2787a06e2a3660401c7eda9453677e"
    assert int(intake["run_id"]) == 52158936186 and int(intake["job_id"]) == 161287033956 and int(intake["attempt"]) == 1
    assert intake["evidence_commit"] == "6c7d565fc29986966031a1c13dcfdef01c9e77db"
    assert intake["scope"]["completed_modules"] == 1 and intake["scope"]["completed_endpoints"] == 1 and intake["scope"]["completed_explicit_inputs"] == 6
    assert intake["scope"]["original_imports"] == 225 and intake["global_acceptance"] is None
    assert intake["original_log"]["state"] == "CLOSED1" and intake["original_log"]["acquisitions"] == 1
    assert len(basis["modules"]) == 225 and len(basis["archives"]) == 30 and len(basis["raw_intakes"]) == 19 and len(basis["reports"]) == 1
    assert len(provider["rows"]) == 1 and len(provider["archives"]) == len(provider["raw_intakes"]) == 1 and provider["reports"] == []
    assert provider["completed_modules"] == 1 and provider["completed_endpoints"] == 1 and provider["completed_explicit_inputs"] == 6 and provider["global_acceptance"] is None
    assert provider["accepted_modules"] == [row["module"] for row in provider["rows"]] == expected_names
    assert provider["unattempted_modules"] == intake["unattempted_modules"] == ["P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.FiveLargeFourthIncoming","P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"]
    assert intake["failed_module"]["module"] == "P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming"
    assert DEPS["modules"] == basis["modules"] + provider["rows"]
    assert DEPS["archives"] == basis["archives"] + provider["archives"]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + provider["raw_intakes"]
    for key in ["reports", "original_schema_adapter", "legacy_original_view", "canonical_report_routing", "original_closure_extension"]:
        assert DEPS[key] == basis[key], key
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 226
    assert len(DEPS["archives"]) == 31 and len(DEPS["raw_intakes"]) == 20 and len(DEPS["reports"]) == 1
    assert DEPS["original_current_accepted_total"] == 327
    assert DEPS["conserved_original_restore_roots"] == basis["conserved_original_restore_roots"] == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["requested_roots"] == sorted(basis["requested_roots"] + expected_names) == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert set(DEPS["requested_roots"]) == set(DEPS["fresh_import_roots"]) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"])
    previous_available = basis["available_R94_originals"]
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == previous_available["available_rows"] + provider["rows"]
    assert available["available_archives"] == previous_available["available_archives"] + provider["archives"]
    assert available["available_raw_intakes"] == previous_available["available_raw_intakes"] + provider["raw_intakes"]
    assert available["reports"] == previous_available["reports"]
    assert len(available["available_rows"]) == available["available_row_count"] == 104
    assert len(available["available_raw_intakes"]) == available["available_whole_context_count"] == 40
    assert available["current_accepted_total"] == 327 and available["active_R94_rows"] == 59 and available["archival_only_R94_rows"] == 45
    assert available["active_R94_fields_describe_current225_proposal"] is False and available["active_R94_fields_describe_current226_proposal"] is True
    for key in basis:
        if key.startswith("original_failed_"):
            assert DEPS[key] == basis[key], key
    assert DEPS["pending_source_queue"] == basis["pending_source_queue"]
    historical_binding = next15_original_closure_binding(basis)
    binding = {
        "status": "EXACT_CURRENT225_PLUS_ORIGINAL_NEXT15_ONE_BOUND",
        "input_pins": expected,
        "complete_historical225_binding": historical_binding,
        "original_new_modules": expected_names,
        "whole_new_global_acceptance": None,
        "original_failed_module": "P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming",
        "original_unattempted_modules": ["P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.FiveLargeFourthIncoming","P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"],
        "selected_original_modules": 226,
        "selected_archives": 31, "selected_raw_intakes": 20, "selected_full_reports": 1,
        "available_original_rows": 104, "available_whole_contexts": 40,
        "conserved_original_restore_roots": DEPS["conserved_original_restore_roots"],
        "requested_roots": DEPS["requested_roots"],
        "admitted_pool": 327,
        "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0
    }
    save("repair14-original-one-context-binding.json", binding)
    return binding

# Exact measured source repair; no general target substitution is permitted.
# The existing current331 original validator calls this after its historical
# evidence checks. This function reads ordinary pinned files only.
def same9_strict_simp_repair_binding(r2_targets):
    """Bind the one measured strict-simp correction after all historical R2 checks."""
    expected = json.loads(r'''{"overlay":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c239-same9-strict-simp-R3-overlay.json","blob":"a60f43b09695f3f339b9fdaa096aeb7fa9391c62","bytes":68516,"sha256":"5f790133dc512e75181a1497d6966430218ee5b5ad410cc80653bde49e667373"},"runtime_inputs":{"repair":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/repairs/c238-three-eleven-strict-simp-R3.json","blob":"7468e064d9e1fdb238570dc78f68ae6c5b68c829","bytes":31546,"sha256":"217e8e58217e68e785b07928d60be0cf38f0f4728ddd308b94eb288c49c2b0e4"},"peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c238-three-eleven-strict-simp-R3-independent31.json","blob":"4207bbc824c8a3af7c75acba2222bc1e00b9344c","bytes":102771,"sha256":"fa028c9b8b1fb433939b6874aac4961ef1189034e14d9143d80ff65820d3dd17"},"old_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c233-ThreeElevenFifteenSixOlderIncoming-unused-binders-and-low-carry-R2.lean.txt","blob":"9ba484550455f9bad6acc66257e37eed9ff2cc8c","bytes":13441,"sha256":"38573d855f1f11bd01160f035fdbcc35c1fe7eced1d9bbe9ebc6ddf8e8874c85"},"new_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c238-ThreeElevenFifteenSixOlderIncoming-strict-simp-R3.lean.txt","blob":"18379bfb0083776f7c822eb47e1e5be929e55076","bytes":13381,"sha256":"1f21a9369197e8f071ec3d47f4bdef4d703e10b7c99e8b08c67be7269e476f36"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c224-ThreeElevenFifteenSixOlderIncoming-full8-12-5.lean.txt","blob":"9d07d697776e6ab9e9765675d06e65d007a38196","bytes":1399,"sha256":"ab2868839daee960fdd7331bc7ae2e53c15a6e4341d5a064e548c51bd6b30c24"},"intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c238-same9-strict-simpa-zero-admission-intake.json","blob":"14218c7a64c0a56f392a2df6d446545f3d6d9ef3","bytes":11497,"sha256":"e4293d321b5e4bd20700ec5d5e954f47a2c16f1812b3642fd9a72dc70d4f83ed"},"closure":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c238-run52222593828-original-CLOSED1.json","blob":"134fd55cad8c233ab77adc33d9c9ba3d966f3b55","bytes":1031,"sha256":"0d45ad606ef0852d20b3c0e94606adc5f698e4cdfde86a6cd4e75683393e9675"},"original":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c238-run52222593828-job161491789988-original.log.txt","blob":"6e7fa849e5059746ecbe5eff95055f57b98932ad","bytes":73842,"sha256":"c26160bea3a958f5a53d81f053d1d87204dc7e913b99563fc0fdb2aeefeec46f"},"terminal":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c238-run52222593828-job161491789988-terminal.json","blob":"e6f190862343a03cefb69bbe79cae071de0e18f0","bytes":17418,"sha256":"1248d95160b648f8442bd3f7148fb3a6bdeb1bbc39eebbc7b33cd328378ea1d7"},"diagnostic":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52222593828-1/compile-ThreeElevenFifteenSixOlderIncoming.log","blob":"3dc9f38b95b748164aadce374cd994d0ed479977","bytes":247,"sha256":"f49887d9386e653e38f7acbfaa0ea73c9d307637476952fba08a07a3ea879fad"},"compile":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52222593828-1/compile-ThreeElevenFifteenSixOlderIncoming.json","blob":"7b9333eef0f3b25b5074f4efacab990cea62cce4","bytes":1137,"sha256":"7b462de90708d6d07a8fc77db84943169bba7f8f9f21b6a0b52ebb2cd1e1695b"},"outcomes":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52222593828-1/job-outcomes.json","blob":"fcddc956a25df452063dff4a7d2fb7953c6adc94","bytes":544,"sha256":"08ff68943c38e4895e98ee80e5d9b5c13c247d8e084fc5f615e42d192cc42ade"},"publication":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52222593828-1/PUBLICATION.json","blob":"cf11898dda42bea7f5e3cc5d948f74296a3fab8c","bytes":22529,"sha256":"3b80bdb7348a339aa24541dfa28a5c43ca2cadcc09514f3f8f4677e11705a945"},"measured_source_binding":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52222593828-1/same9-measured-first-source-repair-binding.json","blob":"0614b27e8ef1035b778caf304d33b6e7850ba11f","bytes":3536,"sha256":"de5f36e718da9bd532f89e3aa35ae7b3a166dbac16f2d1fe51cdafcb4ca8b0c1"},"READY":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/dependency-carriers.json","blob":"fca0ea365fffd58420dc8b4dc38b1e0669ce5b49","bytes":7129184,"sha256":"129a7d2cf4ad79a9af67c3d410ca55c79e3656524649fba3e2c486c62dff9f7e"}}}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"]), "Duplicate manifest path"
    def exact_bytes(pin, label):
        assert pin["path"] in files, label
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"]), label
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), label
        raw = path.read_bytes()
        match(raw, pin, label)
        assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"], label
        return raw
    def exact_json(pin, label):
        return json.loads(exact_bytes(pin, label))
    overlay = exact_json(expected["overlay"], "exact strict-simp source overlay")
    pins = expected["runtime_inputs"]
    assert overlay["schema"] == "P196_SAME9_STRICT_SIMP_R3_SOURCE_BINDING_V1"
    assert overlay["runtime_inputs"] == pins
    assert MANIFEST["provenance"]["strict_simp_R3_source_binding"]["overlay"] == expected["overlay"]
    assert overlay["unchanged_READY"] == pins["READY"]
    assert exact_json(pins["READY"], "unchanged whole READY") == DEPS
    repair = exact_json(pins["repair"], "complete strict-simp source repair")
    peer = exact_json(pins["peer"], "genuine strict-simp source review31")
    intake = exact_json(pins["intake"], "complete zero-admission intake")
    closure = exact_json(pins["closure"], "closed sole original")
    original = exact_bytes(pins["original"], "saved whole closed original")
    terminal = exact_json(pins["terminal"], "terminal run and job identity")
    diagnostic = exact_bytes(pins["diagnostic"], "ordinary measured diagnostic").decode("utf-8")
    compiled = exact_json(pins["compile"], "ordinary failed compile")
    outcomes = exact_json(pins["outcomes"], "ordinary job outcomes")
    publication = exact_json(pins["publication"], "ordinary evidence publication")
    measured = exact_json(pins["measured_source_binding"], "ordinary historical R2 binding")
    old_source = exact_bytes(pins["old_source"], "historical R2 source").decode("utf-8")
    new_source = exact_bytes(pins["new_source"], "reviewed strict-simp R3 source").decode("utf-8")
    audit = exact_bytes(pins["audit"], "unchanged complete full8/12/5 audit").decode("utf-8")
    assert peer["genuine_independent"] is True and peer["all_checks_pass"] is True
    assert peer["subject"] == pins["repair"] and peer["source"] == pins["new_source"]
    assert peer["baseline"] == pins["old_source"] and peer["audit"] == pins["audit"]
    assert peer["independent_checks"] == peer["execution"]["check_count"] == 31
    assert len(peer["execution"]["checks"]) == 31
    assert all(row["pass"] is True for row in peer["execution"]["checks"])
    assert peer["findings"] == peer["execution"]["findings"] == []
    assert peer["native"] == "NOT_RUN_ON_R3" and peer["new_admissions"] == 0
    assert peer["complete_repair"] == repair and peer["complete_audit"] == audit
    assert peer["complete_diagnostic"] == diagnostic
    assert peer["complete_saved_compile"] == compiled
    assert peer["complete_original_closure"] == closure
    assert peer["complete_measured_source_binding"] == measured
    assert repair["baseline"] == pins["old_source"] and repair["selected"] == pins["new_source"]
    assert repair["unchanged_audit"] == pins["audit"]
    assert repair["complete_old_source"] == old_source and repair["complete_new_source"] == new_source
    op = repair["operation"]
    assert op == overlay["source_operation"]
    assert old_source.count(op["before"]) == new_source.count(op["after"]) == 1
    assert old_source.replace(op["before"], op["after"], 1) == new_source
    assert new_source.replace(op["after"], op["before"], 1) == old_source
    outside = old_source.replace(op["before"], "", 1).encode("utf-8")
    assert len(outside) == op["unchanged_outside_bytes"] == 13345
    assert sha(outside) == op["unchanged_outside_sha256"]
    assert repair["public_declarations_identical"] is True
    assert repair["strict_settings_unchanged"] is True
    assert repair["linter_disabled"] is False and repair["axiom_policy_changed"] is False
    assert repair["proof_escape_added"] is False
    assert repair["accepted_dependency_reruns"] == repair["new_admissions"] == 0
    assert closure["state"] == "CLOSED_1_PRESERVED" and closure["original_endpoint_calls"] == 1
    assert closure["live_original_reacquisition_forbidden"] is True
    assert closure["opaque_body_acquisitions"] == closure["new_admissions"] == 0
    assert closure["original"] == pins["original"] and closure["terminal_identity"] == pins["terminal"]
    assert terminal["run"]["id"] == closure["run"] == intake["run"] == 52222593828
    assert terminal["job"]["id"] == closure["job"] == intake["job"] == 161491789988
    assert closure["attempt"] == intake["attempt"] == 1
    assert terminal["run"]["status"] == terminal["job"]["status"] == "completed"
    assert terminal["run"]["conclusion"] == terminal["job"]["conclusion"] == "failure"
    assert closure["head_commit"] == terminal["candidate"] == intake["candidate"] == "542d7c7df0849229a4a983b1f28d7c37d7607bd5"
    assert original and intake["original"] == pins["original"]
    assert intake["closure"] == pins["closure"] and intake["terminal"] == pins["terminal"]
    assert intake["ordinary_compile"] == pins["compile"] and intake["complete_compile"] == compiled
    assert intake["diagnostic"] == pins["diagnostic"] and intake["diagnostic_complete"] == diagnostic
    assert intake["status"] == "TERMINAL_FIRST_SOURCE_FAILURE_ZERO_ADMISSIONS"
    assert intake["all_checks_pass"] is True and len(intake["checks"]) == 19
    assert all(row["pass"] is True for row in intake["checks"])
    assert intake["current_pool"] == 331 and intake["new_module_admissions"] == intake["new_endpoint_admissions"] == 0
    assert intake["attempted"] == 1 and intake["failed_target"] == r2_targets[0]
    assert intake["unattempted"] == [row["module"] for row in r2_targets[1:]]
    assert compiled["status"] == "failed" and compiled["returncode"] == 1
    assert compiled["log_bytes"] == 247 and compiled["log_sha256"] == sha(diagnostic.encode("utf-8"))
    assert "ThreeElevenFifteenSixOlderIncoming.lean:170:6: error: try 'simp' instead of 'simpa'" in diagnostic
    assert all(flag in compiled["command"] for flag in ["-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false"])
    assert compiled["address_space_bytes"] == 8589934592 and compiled["stack_bytes"] == 67108864
    assert compiled["wall_seconds_limit"] == 1200 and len(compiled["cpu_affinity"]) == 1
    assert repair["measured_failure"]["compile"] == dict(compiled, stage="compile-ThreeElevenFifteenSixOlderIncoming")
    assert outcomes["module_acceptances"] == [] and outcomes["mathematical_acceptance_present"] is False
    assert publication["source_commit"] == intake["candidate"] and publication["run_id"] == intake["run"]
    assert publication["attempt"] == 1 and publication["mathematical_acceptance"] is None
    assert measured["runtime_inputs"]["new_source"] == pins["old_source"]
    assert measured["selected_originals"] == 229 and measured["current_module_pool"] == 331
    assert overlay["complete_R2_targets"] == r2_targets
    assert len(r2_targets) == 9 and r2_targets[0]["source"] == pins["old_source"]
    assert r2_targets[0]["audit"] == pins["audit"]
    current_targets = json.loads(json.dumps(r2_targets))
    current_targets[0]["source"] = pins["new_source"]
    assert overlay["complete_R3_targets"] == current_targets
    assert overlay["target_operation"] == {"op": "replace", "path": "/targets/0/source", "before": pins["old_source"], "after": pins["new_source"]}
    assert overlay["complete_historical_source_authorities"] == MANIFEST["provenance"]["source_authorities"]
    assert overlay["complete_effective_source_authorities"] == MANIFEST["provenance"]["strict_simp_R3_source_binding"]["effective_source_authorities"]
    assert MANIFEST["targets"] == current_targets
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 229
    assert DEPS["resource_limits"]["native_targets"] == 9
    assert DEPS["resource_limits"]["explicit_imported_type_examples"] == 13
    assert DEPS["resource_limits"]["full_explicit_audit_arguments"] == 197
    save("same9-strict-simp-R3-source-binding.json", {
        "status": "EXACT_STRICT_SIMP_R3_BOUND_NATIVE_PENDING",
        "overlay": expected["overlay"], "runtime_inputs": pins,
        "changed_target_index": 0, "changed_target_field": "source",
        "unchanged_other_targets": 8, "unchanged_audits": 9,
        "targets": 9, "endpoints": 13, "full_explicit_inputs": 197,
        "selected_originals": 229, "current_pool": 331,
        "new_original_admissions": 0, "accepted_source_rebuilds": 0,
        "accepted_kernel_replays": 0, "original_endpoint_calls": 0,
        "opaque_body_reads": 0
    })
    return current_targets

def same9_measured_source_repair_binding(historical_targets):
    expected = json.loads(r'''{"overlay":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c233-same9-current331-first-source-repair-overlay.json","blob":"b717db2ff2f9dd197f511a72725afc6351266181","bytes":67024,"sha256":"06e72cd68e8b30c9c9abc7856ace62f1595b4eccf8382abedba3fc08761afb64"},"runtime_inputs":{"repair_contract":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/repairs/c233-three-eleven-fifteen-six-native-sites-R2.json","blob":"9c215ba95e66f641f9cf1f0944f1345df39fc9b1","bytes":709835,"sha256":"93d443456870becfabac18f9994c4cc8b834d8551dc860d0ef9585e00790c615"},"repair_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c233-three-eleven-measured-repair-root-independent.json","blob":"2fcba10c95810e69744e8f4e6e1c981a2502e2e9","bytes":14891,"sha256":"c9aa47257d6eb0e6442204f81ceb1a84e9ced53c642edcdf613d1bd94594ff80"},"zero_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c233-next9-current331-native-zero-admission-intake.json","blob":"85141b1bfc85b6c0dd456edaf1e392749e8743c7","bytes":155937,"sha256":"30443a4e9ce73603aa17eeff4cf2a8d422ce9726e66331330602341cbb3bfb19"},"zero_closure":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c233-next9-current331-original-CLOSED1.json","blob":"1500a614c276679f457c4ee4026b7244654a79a9","bytes":653,"sha256":"afc4bd9846d77e1e27f8f42f8b1a6976409dcb2f50d2ba144cd698e30656df25"},"ordinary_diagnostic":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52207162352-1/compile-ThreeElevenFifteenSixOlderIncoming.log","blob":"03405d86a645f60698163bcec39292eae0541291","bytes":1777,"sha256":"46fa7a5c755575475c8d5ec33d06f7a15c2b0fe52ebf51dbcbc2e60409203da5"},"old_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c224-ThreeElevenFifteenSixOlderIncoming-public-bound-R1.lean.txt","blob":"0faa2c0062ea3629950652f68ad6715718769930","bytes":13415,"sha256":"1db65a2699600e0d9953d2e7216f78b6b4c594968918b8dd06792e934ec735e8"},"new_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c233-ThreeElevenFifteenSixOlderIncoming-unused-binders-and-low-carry-R2.lean.txt","blob":"9ba484550455f9bad6acc66257e37eed9ff2cc8c","bytes":13441,"sha256":"38573d855f1f11bd01160f035fdbcc35c1fe7eced1d9bbe9ebc6ddf8e8874c85"},"unchanged_audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c224-ThreeElevenFifteenSixOlderIncoming-full8-12-5.lean.txt","blob":"9d07d697776e6ab9e9765675d06e65d007a38196","bytes":1399,"sha256":"ab2868839daee960fdd7331bc7ae2e53c15a6e4341d5a064e548c51bd6b30c24"}},"peer_assertions":[{"path":["status"],"expected":"PASS_SOURCE_API_ONLY_NATIVE_PENDING"},{"path":["genuine_independent"],"expected":true},{"path":["findings"],"expected":[]},{"path":["subject_corrections"],"expected":[]},{"path":["pool"],"expected":331},{"path":["new_admissions"],"expected":0},{"path":["result","count"],"expected":32},{"path":["result","all_pass"],"expected":true},{"path":["source_assessment_count"],"expected":7}],"READY_binding":{"overlay":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c233-same9-current331-first-source-repair-overlay.json","blob":"b717db2ff2f9dd197f511a72725afc6351266181","bytes":67024,"sha256":"06e72cd68e8b30c9c9abc7856ace62f1595b4eccf8382abedba3fc08761afb64"},"module":"P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming","old_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c224-ThreeElevenFifteenSixOlderIncoming-public-bound-R1.lean.txt","blob":"0faa2c0062ea3629950652f68ad6715718769930","bytes":13415,"sha256":"1db65a2699600e0d9953d2e7216f78b6b4c594968918b8dd06792e934ec735e8"},"new_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c233-ThreeElevenFifteenSixOlderIncoming-unused-binders-and-low-carry-R2.lean.txt","blob":"9ba484550455f9bad6acc66257e37eed9ff2cc8c","bytes":13441,"sha256":"38573d855f1f11bd01160f035fdbcc35c1fe7eced1d9bbe9ebc6ddf8e8874c85"},"unchanged_audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c224-ThreeElevenFifteenSixOlderIncoming-full8-12-5.lean.txt","blob":"9d07d697776e6ab9e9765675d06e65d007a38196","bytes":1399,"sha256":"ab2868839daee960fdd7331bc7ae2e53c15a6e4341d5a064e548c51bd6b30c24"},"repair":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/repairs/c233-three-eleven-fifteen-six-native-sites-R2.json","blob":"9c215ba95e66f641f9cf1f0944f1345df39fc9b1","bytes":709835,"sha256":"93d443456870becfabac18f9994c4cc8b834d8551dc860d0ef9585e00790c615"},"repair_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c233-three-eleven-measured-repair-root-independent.json","blob":"2fcba10c95810e69744e8f4e6e1c981a2502e2e9","bytes":14891,"sha256":"c9aa47257d6eb0e6442204f81ceb1a84e9ced53c642edcdf613d1bd94594ff80"},"zero_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c233-next9-current331-native-zero-admission-intake.json","blob":"85141b1bfc85b6c0dd456edaf1e392749e8743c7","bytes":155937,"sha256":"30443a4e9ce73603aa17eeff4cf2a8d422ce9726e66331330602341cbb3bfb19"},"original_CLOSED1":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c233-next9-current331-original-CLOSED1.json","blob":"1500a614c276679f457c4ee4026b7244654a79a9","bytes":653,"sha256":"afc4bd9846d77e1e27f8f42f8b1a6976409dcb2f50d2ba144cd698e30656df25"},"source_operation":"/targets/0/source only","fresh_modules":9,"endpoints":13,"full_explicit_inputs":197,"new_original_admissions":0,"global_original_pool":331,"selected_originals":229},"current331_original_overlay":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c231-next9-current331-original-availability-PREPARATION_ONLY.json","blob":"193c60b3a33d9d5f4771d320148a7fdf7d64fb97","bytes":4687953,"sha256":"4e08d21292786aa7671673e18c6120d578afb7da9acb745268a60c5dcfc64d6e"}}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"]), "Duplicate manifest path"
    def exact_bytes(pin, label):
        assert pin["path"] in files, label
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"]), label
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), label
        raw = path.read_bytes()
        match(raw, pin, label)
        assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"], label
        return raw
    def exact_json(pin, label):
        return json.loads(exact_bytes(pin, label))
    overlay = exact_json(expected["overlay"], "exact measured-source repair overlay")
    assert overlay["schema"] == "P196_SAME9_CURRENT331_ONE_MEASURED_SOURCE_REPAIR_V1"
    assert overlay["runtime_inputs"] == expected["runtime_inputs"]
    assert overlay["peer_assertions"] == expected["peer_assertions"]
    assert DEPS["same9_measured_source_repair"] == expected["READY_binding"]
    assert DEPS["global_original_availability"] == expected["current331_original_overlay"]
    assert DEPS["original_current_accepted_total"] == DEPS["available_R94_originals"]["current_accepted_total"] == 331
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 229
    pins = expected["runtime_inputs"]
    repair = exact_json(pins["repair_contract"], "complete measured repair contract")
    peer = exact_json(pins["repair_peer"], "genuine independent repair review")
    intake = exact_json(pins["zero_intake"], "saved root zero-admission intake")
    closure = exact_json(pins["zero_closure"], "saved CLOSED1 custody")
    diagnostic = exact_bytes(pins["ordinary_diagnostic"], "saved ordinary compile diagnostic").decode("utf-8")
    old_source = exact_bytes(pins["old_source"], "historical failed source").decode("utf-8")
    new_source = exact_bytes(pins["new_source"], "exact reviewed repaired source").decode("utf-8")
    audit_source = exact_bytes(pins["unchanged_audit"], "unchanged full8/12/5 audit").decode("utf-8")
    for assertion in expected["peer_assertions"]:
        value = peer
        for key in assertion["path"]:
            value = value[key]
        assert value == assertion["expected"], assertion["path"]
    assert peer["subject"] == pins["repair_contract"]
    assert peer["source"] == pins["new_source"] and peer["baseline"] == pins["old_source"]
    assert peer["audit"] == pins["unchanged_audit"] and peer["native_intake"] == pins["zero_intake"]
    assert len(peer["result"]["checks"]) == 32
    assert repair["source"] == pins["new_source"] and repair["baseline_source"] == pins["old_source"]
    assert repair["audit"] == pins["unchanged_audit"]
    assert repair["complete_source"] == new_source and repair["complete_baseline_source"] == old_source
    assert repair["complete_audit"] == audit_source
    assert repair["failure"]["ordinary_diagnostic"] == pins["ordinary_diagnostic"]
    assert repair["failure"]["complete_ordinary_diagnostic"] == diagnostic
    assert intake["diagnostic"] == pins["ordinary_diagnostic"] and intake["diagnostic_complete"] == diagnostic
    assert intake["status"] == "TERMINAL_FIRST_SOURCE_FAILURE_ZERO_ADMISSIONS"
    assert intake["candidate"] == "94d79eec3289312c2036d08723009c120e01a946"
    assert intake["evidence_commit"] == "83b9341d33c62922c00f18918e74aa94c734a12e"
    assert intake["evidence_tree"] == "e657a434640913104e3a571529f6b24558d48082"
    assert intake["run"] == 52207162352 and intake["job"] == 161442230052 and intake["attempt"] == 1
    assert intake["attempted"] == 1 and intake["current_pool"] == 331
    assert intake["new_module_admissions"] == intake["new_endpoint_admissions"] == 0
    assert intake["all_checks_pass"] is True and len(intake["checks"]) == 18
    assert all(check["pass"] is True for check in intake["checks"])
    assert closure["state"] == "CLOSED_1_PRESERVED" and closure["acquisitions"] == 1
    assert closure["future_original_endpoint_calls"] == "FORBIDDEN"
    for key in ["candidate", "run", "job", "attempt"]:
        assert closure[key] == intake[key], key
    assert overlay["complete_historical_targets"] == historical_targets
    assert len(historical_targets) == 9
    assert historical_targets[0]["module"] == "P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"
    assert historical_targets[0]["source"] == pins["old_source"]
    assert historical_targets[0]["audit"] == pins["unchanged_audit"]
    assert intake["failed_target"] == historical_targets[0]
    assert intake["unattempted"] == [row["module"] for row in historical_targets[1:]]
    repaired_targets = json.loads(json.dumps(historical_targets))
    repaired_targets[0]["source"] = pins["new_source"]
    assert overlay["target_operation"] == {"op": "replace", "path": "/targets/0/source", "before": pins["old_source"], "after": pins["new_source"]}
    assert overlay["complete_repaired_targets"] == repaired_targets
    assert repair["complete_conservation"]["complete_preserved_target_records"] == historical_targets
    assert repair["complete_conservation"]["complete_prospective_target_records"] == repaired_targets
    current_targets = same9_strict_simp_repair_binding(repaired_targets)
    assert MANIFEST["targets"] == current_targets
    assert DEPS["selection_review"]["selected_source_reviews"] == overlay["complete_repaired_source_authorities"]
    assert DEPS["resource_limits"]["native_targets"] == 9
    assert DEPS["resource_limits"]["explicit_imported_type_examples"] == 13
    assert DEPS["resource_limits"]["full_explicit_audit_arguments"] == 197
    save("same9-measured-first-source-repair-binding.json", {
        "status": "EXACT_MEASURED_FIRST_SOURCE_REPAIR_BOUND_NATIVE_PENDING",
        "module": historical_targets[0]["module"], "overlay": expected["overlay"],
        "runtime_inputs": pins, "changed_target_index": 0,
        "changed_target_field": "source", "unchanged_other_targets": 8,
        "unchanged_audits": 9, "endpoints": 13, "full_explicit_inputs": 197,
        "current_module_pool": 331, "selected_originals": 229,
        "new_original_admissions": 0, "new_native_acceptance_credit": 0,
        "original_endpoint_calls": 0, "opaque_body_reads": 0
    })
    return current_targets

# Current pool331 validation is mandatory before every stage dispatch.
# The historical helper receives a named two-counter projection only after this
# independent current evidence boundary succeeds. No original/object is fetched.
def next9_current331_original_binding():
    expected = json.loads(r'''{"basis_READY":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c228-same11-reflected-bit-R2-selected-READY.json","blob":"3bce1c9041ef20895a12581730808c5db4901525","bytes":7074804,"sha256":"023fd06c1dd240816aa819ec88131976079796738f7dd46d205b59e5ef86e5da"},"historical_candidate_input":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c228-next9-strict-native-candidate-input-PREPARATION_ONLY.json","blob":"94c79007c943b6a9ec6527c319e75728c826ccba","bytes":2727414,"sha256":"6a7304a8b5542ca90b484363bef84e110ea5bf6cdf9c33724ad5ab91a718d35b"},"historical_preparation_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c228-next9-strict-native-preparation-independent84.json","blob":"67bee0b8d42774e985fdc5ba3e653686aa5ca489","bytes":274262,"sha256":"abbc19e2a363257152d671a4e094ff11676c1d19401ea9ffcc0e8e14a603aafd"},"root_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c230-same11-R2-original-partial-intake87-pool331.json","blob":"84311be3756af13c37ab65aea13db9ef1c0a5661","bytes":58633,"sha256":"0e6dfb76288318fc9ed99b26599ada981f5416f994113a3fc46ac534546d66cd"},"independent_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c230-same11-R2-original-partial-one-independent58.json","blob":"32942474a448f48fc88cec0fe97ab30c7213937f","bytes":187804,"sha256":"4463c9dabfd668d1cb6d29454c2877ecdfc3c4725ea61e002a9f8a0868e7a877"},"acceptance":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/acceptance-FiveLargeFourthIncoming.json","blob":"15d079527eb2c032f7c3b29b0170595fd0649cd3","bytes":3260,"sha256":"fcb6eaab0b1dd359fe8c59f6691928fe625850331915fa2d437c899a95ac97ed"},"compile":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/compile-FiveLargeFourthIncoming.json","blob":"921c74b9f228b666e0c2195493f1400ed772846e","bytes":1112,"sha256":"0f2e1a4c08d306aa752bb537afede46da87285b97d8b1cb3e457639689b499c5"},"replay":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/official-replay-FiveLargeFourthIncoming.json","blob":"59395dfdbbd79b29d4460df873242458159cf15a","bytes":782,"sha256":"beee463294053f4b102e02d02b0801242536aa27603409969120ee9188353312"},"audit_stage":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/imported-type-audit-FiveLargeFourthIncoming.json","blob":"9f69eac8571ca7142e0ee8ed370cca7261bd73f1","bytes":1077,"sha256":"1be3a9dad8eea3748244288524b6c53c69605c9143f1cd105f2a5e0722543e36"},"outcome":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/job-outcomes.json","blob":"09200525dc3c070b0ea0671e49464eee87533273","bytes":593,"sha256":"c9bf6c69e90754715b8432e3a160d7738b8bb67ed8d68dcc7eb9268fb2a7a0ec"},"compiler":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/runtime-identity.json","blob":"350ee7b31240ab55f0aa4874c5cff8c68270610b","bytes":299,"sha256":"c93176567946616d8b61a2ded94163e911d1795285f958ea6dd6749e68bc1dbf"},"checker":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/official-checker-identity.json","blob":"f7fb47a5ef1acc3dd90ee5b224c48920edca367b","bytes":233,"sha256":"e808b4d29bce71a5a8445968d830c0a92ef3a653c2ea8eca37816f0cb847a9f0"},"closure":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c230-same11-R2-original-CLOSED1.json","blob":"d96337e7b89422870d5255bb06e727b49d6e6be6","bytes":993,"sha256":"e676f81e22bfbc7dd877c93adfdd8309a09a7f7e02627ae911e47c77fd9636c8"},"publication":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/PUBLICATION.json","blob":"d6771b059a7b24e317257d30a295b019132c2979","bytes":24520,"sha256":"312e33b921368edb2036bd6420eeb68f3a8d6175c8fb0c27d613a828125e2310"},"actual_metadata":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c230-same11-R2-evidence-actual63.json","blob":"33536fa84e97a03a496c7776daccaeaf32b7e385","bytes":156995,"sha256":"0269760f9d07d98e8f3bb1425b04909b06ef6a894c79e7d87f2de5f3961bb315"},"carrier":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/persistence-carrier.json","blob":"fca83eaed8800361b5327ec7cd56923e95a9edd3","bytes":5053,"sha256":"bfe834d70e09ed6c1182cd59256c9d27fe8e5d350b19cd0448bc5850b6ebfd6a"},"postcheck":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/import-postcheck.json","blob":"16ee945159e106f41d814250cc6892b87412574b","bytes":12136,"sha256":"50c833becb218ef617ec8905aca81126d5d3e9a7941b96082efd7246924a0627"},"checksums":{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52198149390-1/SHA256SUMS.json","blob":"f2dcf057a48f0732ba5fa859b3d548810e47e870","bytes":234882,"sha256":"dfb7cdfba5b9f60bf9c59aef0c558010255c62fb2a1f75b615a9692cd020fdc2"},"pending_repair":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/repairs/c229-FiveLargeFourthThreeStepObstruction-isolated-scalar-R1.json","blob":"417fb4292246a8ef4d408abe573a29348f1b4fca","bytes":804317,"sha256":"ca59582f2932146267419e7aedd9b8c57def254571d8e6f020ae9ada1364107b"},"pending_repair_source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c229-FiveLargeFourthThreeStepObstruction-isolated-scalar-R1.lean.txt","blob":"cadd67902dfd1dcb917e4007144e00f401e27dc9","bytes":11713,"sha256":"f7adb19a6eefb8c38bff22b0a09ac33183abc9c7f484c2167f708208cf427707"},"pending_repair_peer":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/reviews/c230-FiveLargeFourthThreeStepObstruction-isolated-scalar-R1-independent60.json","blob":"2e2fcd0d92d462c967472ac8874bb8204b9add8d","bytes":485872,"sha256":"637c134cf2023e41b07d1a3d5d046db23fbfb89bf9d7715e90d843357c6b13fb"}}''')
    expected_overlay = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c231-next9-current331-original-availability-PREPARATION_ONLY.json","blob":"193c60b3a33d9d5f4771d320148a7fdf7d64fb97","bytes":4687953,"sha256":"4e08d21292786aa7671673e18c6120d578afb7da9acb745268a60c5dcfc64d6e"}''')
    assert DEPS["global_original_availability"] == expected_overlay
    assert DEPS["current_global_original_admission"] == {
        "root_intake": expected["root_intake"],
        "independent_intake": expected["independent_intake"],
        "prior_module_pool": 330, "current_module_pool": 331,
        "added_modules": ["P196.Direct196Nongrowth.FiveLargeFourthIncoming"],
        "selected_original_count": 229, "selected_new_originals": 0,
        "global_available_rows": 108, "global_whole_contexts": 42,
        "historical_selected_available_rows": 107,
        "historical_selected_whole_contexts": 41
    }
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_bytes(pin, label):
        assert pin["path"] in files, label
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"]), label
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), label
        raw = path.read_bytes()
        match(raw, pin, label)
        assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"], label
        return raw
    def exact_json(pin, label):
        return json.loads(exact_bytes(pin, label))
    docs = {}
    for label, pin in expected.items():
        if label == "pending_repair_source":
            exact_bytes(pin, label)
        else:
            docs[label] = exact_json(pin, label)
    overlay = exact_json(expected_overlay, "complete current331 original availability")
    assert overlay["input_pins"] == expected
    basis = docs["basis_READY"]
    historical = docs["historical_candidate_input"]
    root = docs["root_intake"]
    peer = docs["independent_intake"]
    acceptance = docs["acceptance"]
    publication = docs["publication"]
    closure = docs["closure"]
    actual = docs["actual_metadata"]
    sums = docs["checksums"]
    module = "P196.Direct196Nongrowth.FiveLargeFourthIncoming"
    assert root["owner"] == "root/R94" and root["result"]["all_checks_pass"] is True
    assert root["result"]["check_count"] == 87 and all(x["pass"] is True for x in root["result"]["checks"])
    assert root["result"]["accepted_module"] == module
    assert root["result"]["prior_admitted_pool"] == 330
    assert root["result"]["new_admitted_pool"] == 331 and root["result"]["accepted_new_modules"] == 1
    assert peer["reviewer"] == "proof_inventory" and peer["all_checks_pass"] is True
    assert peer["check_count"] == 58 and peer["findings"] == []
    assert all(peer["subjects"]["root_intake87"][k] == expected["root_intake"][k] for k in ["blob", "bytes", "sha256"])
    assert peer["scope"] == {"accepted_modules": 1, "accepted_endpoints": 2, "full_inputs": 15, "failed_modules": 1, "unattempted_modules": 9, "old_originals": 229, "previous_pool": 330, "resulting_pool": 331}
    assert peer["decision_supported"]["accepted_modules"] == [module]
    assert peer["decision_supported"]["previous_module_pool"] == 330 and peer["decision_supported"]["resulting_module_pool"] == 331
    assert peer["decision_supported"]["global_acceptance"] is None
    assert docs["historical_preparation_peer"]["all_checks_pass"] is True and docs["historical_preparation_peer"]["check_count"] == 84
    assert docs["pending_repair_peer"]["all_checks_pass"] is True and docs["pending_repair_peer"]["findings"] == []
    assert acceptance == root["acceptance"] == peer["complete_actual_acceptance"]
    assert acceptance["module"] == module and acceptance["status"] == "passed"
    assert acceptance["verification_scope"] == "TARGET_ONLY" and acceptance["same_object_preserved"] is True
    assert acceptance["accepted_dependency_rebuilds"] == acceptance["accepted_dependency_replays"] == 0
    assert acceptance["canonical_accepted_module_key"] is None and acceptance["canonical_active_integration"] == "BLOCKED_SEPARATE_GATE_REQUIRED"
    assert acceptance["source_commit"] == root["candidate"] == "a9e9e0cb6e982b2b3c1308949a9135d71857188a"
    assert int(acceptance["run_id"]) == 52198149390 and int(acceptance["attempt"]) == 1
    assert acceptance["object"] == {"bytes": 817896, "sha256": "ace1dda20e1533c2c1750caf5a920c1c1fece4de327ad5cb7bfc16cd4acde835"}
    exact_bytes(acceptance["source"], "accepted source ordinary bytes only")
    exact_bytes(acceptance["imported_audit_source"], "accepted full6+9 audit ordinary bytes only")
    assert acceptance["official_checker"] == docs["checker"]
    assert docs["checker"]["toolchain"] == TOOLCHAIN and docs["checker"]["source_commit"] == CHECKER_COMMIT
    assert closure["owner"] == "root" and closure["state"] == "CLOSED_1" and closure["original_calls"] == 1
    assert closure["head"] == root["candidate"] and closure["run"] == 52198149390 and closure["job"] == 161413454468 and closure["attempt"] == 1
    assert closure["original"] == root["original"] and closure["reacquisition"] == "PROHIBITED"
    assert closure["complete_original_preserved"] is True and closure["no_filtering"] is True
    assert peer["original_state"] == {"state": "CLOSED_1", "original_calls_by_root": 1, "original_calls_by_reviewer": 0, "reacquisition": "PROHIBITED"}
    assert actual["commit"]["sha"] == root["evidence_commit"] == "110cabf7e5d4ed451704d7307e600bc045b58fa6"
    assert [x["sha"] for x in actual["commit"]["parents"]] == [root["candidate"]]
    assert actual["publication"] == expected["publication"]
    assert len(actual["comparison"]["diffs"]) == 63 and all(x["change"] == "ADD" and x["before"] is None for x in actual["comparison"]["diffs"])
    assert publication["source_commit"] == root["candidate"] and publication["run_id"] == 52198149390 and publication["attempt"] == 1
    assert publication["mathematical_acceptance"] is None
    carrier = docs["carrier"]
    assert len(publication["archive"]["parts"]) == 12
    assert publication["archive"]["parts"] == carrier["parts"]
    assert publication["archive"]["bytes"] == carrier["bytes"] and publication["archive"]["sha256"] == carrier["sha256"]
    for name, pin in acceptance["actual_stage_receipts"].items():
        assert sums[name] == pin
        assert all(publication["readable_files"][name][k] == pin[k] for k in ["bytes", "sha256"])
    for label, name in [("compile", "compile-FiveLargeFourthIncoming"), ("replay", "official-replay-FiveLargeFourthIncoming"), ("audit_stage", "imported-type-audit-FiveLargeFourthIncoming")]:
        stage = docs[label]
        assert stage["status"] == "passed" and stage["returncode"] == 0
        assert stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
        assert stage["wall_seconds_limit"] == 1200 and len(stage["cpu_affinity"]) == 1
        assert acceptance["actual_stage_receipts"][name + ".json"] == {k: expected[label][k] for k in ["bytes", "sha256"]}
        assert acceptance["actual_stage_receipts"][name + ".log"] == {"bytes": stage["log_bytes"], "sha256": stage["log_sha256"]}
        if label != "replay":
            assert all(x in stage["command"] for x in ["-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false"])
        else:
            assert stage["command"][-1] == module and stage["command"][0].endswith("/lean4checker")
    assert docs["outcome"]["source_commit"] == root["candidate"]
    assert docs["outcome"]["module_acceptances"] == ["acceptance-FiveLargeFourthIncoming.json"]
    assert docs["outcome"]["mathematical_acceptance_present"] is False
    for endpoint in acceptance["endpoints"]:
        assert set(acceptance["observed_axioms"][endpoint]) <= ALLOWED
    old_selected = basis["modules"]
    assert len(old_selected) == 229 and basis["original_current_accepted_total"] == 330
    assert docs["postcheck"]["status"] == "passed" and docs["postcheck"]["canonical_active_tree_changed"] is False
    assert sorted(docs["postcheck"]["selected_modules"]) == sorted(x["module"] for x in old_selected)
    assert all(DEPS[k] == basis[k] for k in ["modules", "archives", "raw_intakes", "reports", "original_schema_adapter", "legacy_original_view", "canonical_report_routing", "original_closure_extension", "current_original_extension", "pending_source_queue"])
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 229
    assert len(DEPS["archives"]) == 32 and len(DEPS["raw_intakes"]) == 21 and len(DEPS["reports"]) == 1
    assert DEPS["status"] == "READY_EXACT_ORIGINAL_INPUTS"
    assert DEPS["original_current_accepted_total"] == DEPS["available_R94_originals"]["current_accepted_total"] == 331
    old_available = basis["available_R94_originals"]
    current_available = json.loads(json.dumps(DEPS["available_R94_originals"]))
    current_available["current_accepted_total"] = 330
    assert current_available == old_available
    assert len(DEPS["available_R94_originals"]["available_rows"]) == 107
    assert len(DEPS["available_R94_originals"]["available_raw_intakes"]) == 41
    assert DEPS["requested_roots"] == basis["requested_roots"] and len(DEPS["requested_roots"]) == 35
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    for op in historical["operative_READY_field_projection"]["operations"]:
        key = op["path"][1:]
        assert "/" not in key
        if key not in ["schema", "preparation_status"]:
            assert DEPS[key] == op["after"], key
    assert [x["module"] for x in MANIFEST["targets"]] == TARGETS == [x["module"] for x in historical["targets"]]
    assert MANIFEST["targets"] == same9_measured_source_repair_binding(historical["targets"])
    assert module not in TARGETS and module not in {x["module"] for x in DEPS["modules"]}
    assert all(module not in x["imports"] for x in MANIFEST["targets"])
    assert DEPS["resource_limits"]["native_targets"] == 9
    assert DEPS["resource_limits"]["explicit_imported_type_examples"] == 13
    assert DEPS["resource_limits"]["full_explicit_audit_arguments"] == 197
    assert overlay["current_admitted_module_pool"] == 331 and overlay["prior_admitted_module_pool"] == 330
    assert overlay["actual_original_additions"] == 1 and overlay["actual_added_endpoints"] == 2
    assert overlay["selected_original_modules"] == 229 and overlay["selected_RAW_modules"] == 62 and overlay["globally_unselected_RAW_rows"] == 46
    row = overlay["new_original_row"]
    context = overlay["new_original_context"]
    assert row["module"] == module and row["complete_original_acceptance"] == acceptance
    assert row["source"] == acceptance["source"] and row["object"] == acceptance["object"]
    assert row["audit_source"] == acceptance["imported_audit_source"] and row["audit_object"] == acceptance["audit_object"]
    assert row["endpoints"] == acceptance["endpoints"] and row["full_explicit_inputs"] == 15
    assert row["root_admission"] == expected["root_intake"] and row["independent_original_review"] == expected["independent_intake"]
    assert row["selected_for_restoration"] is False and row["selected_as_fresh_target"] is False
    assert row["provider_selected"] is False and row["restore_adapter"] is None and row["opaque_bytes_acquired"] == 0
    for label, member in row["original_member_metadata"].items():
        value = row["source"] if label == "source" else row["object"] if label == "object" else row["audit_source"] if label == "audit_source" else row["audit_object"]
        assert sums[member["member"]] == {k: value[k] for k in ["bytes", "sha256"]} == {k: member[k] for k in ["bytes", "sha256"]}
    assert context["complete_original_root_intake"] == root and context["complete_acceptance"] == acceptance
    assert context["complete_publication"] == publication and context["complete_actual_evidence_metadata"] == actual
    assert context["complete_closure"] == closure and context["complete_import_postcheck"] == docs["postcheck"]
    assert context["complete_persistence_carrier_metadata"] == carrier
    assert context["complete_runtime_identity"] == docs["compiler"] and context["complete_checker_identity"] == docs["checker"]
    assert context["complete_stage_receipts"] == {"compile": docs["compile"], "official_replay": docs["replay"], "imported_type_audit": docs["audit_stage"]}
    assert context["selected_restore_adapter"] is None and context["selected_archive_added"] is False
    assert overlay["global_available_rows"] == old_available["available_rows"] + [row]
    assert overlay["global_whole_contexts"] == old_available["available_raw_intakes"] + [context]
    assert len(overlay["global_available_rows"]) == overlay["global_available_row_count"] == 108
    assert len(overlay["global_whole_contexts"]) == overlay["global_whole_context_count"] == 42
    assert overlay["historical_available_archives_literal"] == old_available["available_archives"]
    assert overlay["whole_full_canonical_reports_literal"] == basis["reports"]
    pending = overlay["pending_source_preservation"]
    old_pending = historical["pending_queues"]["current_same11"]
    assert pending["historical_complete_same11"] == old_pending
    assert pending["admitted_target_record"] == old_pending["complete_target_records"][0]
    assert pending["admitted_source_record"] == old_pending["complete_source_records"][0]
    assert pending["original_failed_target"] == old_pending["complete_target_records"][1]
    assert pending["original_unattempted_targets"] == old_pending["complete_target_records"][2:]
    assert root["pending_targets"] == old_pending["complete_target_records"][1:]
    expected_pending = json.loads(json.dumps(root["pending_targets"]))
    expected_pending[0]["source"] = expected["pending_repair_source"]
    assert pending["complete_target_records"] == expected_pending
    assert pending["complete_source_records"][1:] == old_pending["complete_source_records"][2:]
    assert pending["complete_public_interfaces"] == [x for x in old_pending["complete_public_interfaces"] if x["module"] != module]
    assert pending["current_pending_modules"] == 10 and pending["current_pending_endpoints"] == 16 and pending["current_pending_explicit_inputs"] == 171
    assert pending["repaired_second_source"]["review"] == expected["pending_repair_peer"]
    assert pending["preserved_earlier65"] == historical["pending_queues"]["earlier65"] and pending["preserved_future25"] == historical["pending_queues"]["future25"]
    assert pending["remaining_unique_pending_names"] == [x for x in historical["pending_queues"]["unique_pending_names"] if x != module]
    assert len(pending["remaining_unique_pending_names"]) == pending["remaining_unique_pending_count"] == 100
    assert DEPS["next9_pending_source_preservation"] == {
        "overlay": expected_overlay, "current_pending_same11_suffix": 10,
        "earlier_pending": 65, "separate_future": 25, "named_pending_union": 100,
        "admitted_module_excluded": module,
        "repaired_second_source": expected["pending_repair_source"],
        "repair_independent_review": expected["pending_repair_peer"]
    }
    projection = json.loads(json.dumps(DEPS))
    projection["original_current_accepted_total"] = 330
    projection["available_R94_originals"]["current_accepted_total"] = 330
    assert projection == NEXT9_HISTORICAL_POOL330_RESTORE_VIEW
    restored_current = json.loads(json.dumps(NEXT9_HISTORICAL_POOL330_RESTORE_VIEW))
    restored_current["original_current_accepted_total"] = 331
    restored_current["available_R94_originals"]["current_accepted_total"] = 331
    assert restored_current == DEPS
    assert DEPS["historical_restore_view_interface"] == {
        "name": "NEXT9_HISTORICAL_POOL330_RESTORE_VIEW",
        "current_global_state": False,
        "replacement_paths": ["/original_current_accepted_total", "/available_R94_originals/current_accepted_total"],
        "current_value": 331, "historical_value": 330,
        "mandatory_current_validator": "next9_current331_original_binding",
        "historical_validator": "retry11_original_closure_binding",
        "historical_binding_output": "retry11-original-three-context-binding.json",
        "current_binding_output": "next9-current331-original-context-binding.json"
    }
    save("next9-current331-original-context-binding.json", {
        "status": "CURRENT331_GLOBAL_ORIGINAL_ACCEPTANCE_BOUND_SELECTED229_UNCHANGED",
        "current_module_pool": 331, "global_available_rows": 108, "global_whole_contexts": 42,
        "selected_originals": 229, "selected_raw_rows": 62,
        "historical_selected_available_rows": 107, "historical_selected_whole_contexts": 41,
        "new_original_module": module, "new_original_selected": False,
        "input_pins": expected, "complete_global_availability": expected_overlay,
        "historical_pool330_output": "retry11-original-three-context-binding.json",
        "historical_pool330_is_current_global_state": False,
        "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0, "opaque_body_reads": 0,
        "canonical_active_integration": "BLOCKED_SEPARATE_GATE_REQUIRED"
    })

# Mandatory current239 validation, with explicit historical232 legacy routing.
# Complete canonical reports remain available to the actual restoration loop.
def canonical239_exact_bytes(pin, label):
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"]) and pin["path"] in files, label
    assert all(files[pin["path"]][k] == pin[k] for k in ["blob", "bytes", "sha256"]), label
    path = ROOT / relative(pin["path"])
    assert path.is_file() and not path.is_symlink(), label
    raw = path.read_bytes()
    match(raw, pin, label)
    assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"], label
    return raw

def canonical239_exact_json(pin, label):
    return json.loads(canonical239_exact_bytes(pin, label))

CANONICAL239_HISTORICAL232_PIN = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c243-remaining6-original-success-READY-PREPARATION_ONLY.json","blob":"c90356600d6f1f26aa0a70944b6dc21ada8c6308","bytes":7577630,"sha256":"f665ac62089351bc84b1ac68dcbda0cc54b8f173bb5e2e5dab6e6cfc119698e6"}''')
CANONICAL239_HISTORICAL232_READY = canonical239_exact_json(CANONICAL239_HISTORICAL232_PIN, "whole authenticated historical232 READY")

def canonical239_original_binding():
    expected = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c248-canonical-current239-original-overlay.json","blob":"43981130086b86be47ce887e41d7868d2e45b39e","bytes":497602,"sha256":"64860aa04afb4531ffa0002d8c08613016ee21b1c326f332058c72042a272353"}''')
    overlay = canonical239_exact_json(expected, "mandatory current239 restoration and selected-source overlay")
    assert overlay["schema"] == "P196_CANONICAL239_ORIGINAL_RESTORATION_V1"
    assert DEPS["current239_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current239_original_restoration"]["overlay"] == expected
    pins = overlay["input_pins"]
    basis = canonical239_exact_json(pins["READY"], "whole executed historical232 READY")
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed six-target manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed six-target runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed six-target source inventory")
    assert basis == CANONICAL239_HISTORICAL232_READY and pins["READY"] == CANONICAL239_HISTORICAL232_PIN
    assert len(basis["modules"]) == 232 and len(basis["archives"]) == 34 and len(basis["raw_intakes"]) == 23 and len(basis["reports"]) == 1
    assert old_runner and old_manifest["targets"] == overlay["complete_historical_targets"]
    assert len(old_manifest["targets"]) == 6 and old_manifest["execution"]["full_explicit_audit_arguments"] == 113
    for label, suffix in [("READY", "dependency-carriers.json"), ("runner", "run_gate.py"), ("registry", "target-registry.json")]:
        pin = next(x for x in old_manifest["files"] if x["path"] == str(HERE.relative_to(ROOT)) + "/" + suffix)
        assert all(pin[k] == pins[label][k] for k in ["blob", "bytes", "sha256"])
    assert old_manifest["provenance"]["source_inventory"] == pins["inventory"]
    assert old_manifest["provenance"]["current_controls"] == pins["controls"]
    assert old_manifest["runtime"] == MANIFEST["runtime"] == DEPS["fixed_runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"]
    assert old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["base_commit"] == MANIFEST["base_commit"] == DEPS["comparison_base_commit"] == "65c04074009dfc15152cc169b9ed002d34653964"
    assert MANIFEST["pending_later_targets"] == old_manifest["pending_later_targets"]
    historical = overlay["historical_validation"]
    assert historical["READY"] == pins["READY"] and historical["manifest"] == pins["manifest"] and historical["runner"] == pins["runner"]
    prior_binding = canonical239_exact_json(historical["current232_execution"], "saved original current232 validation")
    prior_scope = canonical239_exact_json(historical["historical230_execution"], "saved original historical230 routing")
    prior_preflight = canonical239_exact_json(historical["preflight"], "saved original six-target preflight")
    assert prior_binding["status"] == "CURRENT232_EXACT_ORIGINAL_RESTORATION_AND_REMAINING6_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 232
    assert prior_binding["targets"] == [r["module"] for r in old_manifest["targets"]]
    assert prior_binding["endpoints"] == 6 and prior_binding["full_explicit_inputs"] == 113
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_binding["current_overlay"] == basis["remaining6_original_success"]["overlay"]
    previous_overlay = canonical239_exact_json(prior_binding["current_overlay"], "whole prior two-success overlay")
    assert previous_overlay["complete_current_targets"] == old_manifest["targets"]
    assert previous_overlay["historical_validation"] == prior_binding["historical_validation"]
    assert prior_scope["status"] == "EXACT_HISTORICAL230_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 232
    assert prior_scope["historical_READY"] == basis["historical230_validation_interface"]["historical_READY"]
    assert prior_preflight["status"] == "passed" and prior_preflight["targets"] == prior_binding["targets"] and prior_preflight["endpoint_count"] == 6
    root = canonical239_exact_json(pins["root_intake"], "root exact whole six-success intake")
    publication = canonical239_exact_json(pins["publication"], "whole original successful publication")
    whole = canonical239_exact_json(pins["acceptance.json"], "whole original passed target acceptance")
    sums = canonical239_exact_json(pins["SHA256SUMS.json"], "whole original archive member metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original custody")
    postcheck = canonical239_exact_json(pins["import-postcheck.json"], "original unchanged import postcheck")
    outcomes = canonical239_exact_json(pins["job-outcomes.json"], "whole original job outcomes")
    assert root == overlay["complete_root_intake"] and root["all_checks_pass"] is True and root["check_count"] == 110
    assert root["failures"] == [] and all(x["pass"] is True for x in root["checks"])
    assert root["registry_pool"] == basis["original_current_accepted_total"] == DEPS["original_current_accepted_total"] == 331
    assert root["registry_mutations"] == 0 and root["new_originals"] == 6 and root["restored_original_count"] == 232 and root["future_original_count"] == 238
    assert root["whole_gate_passed"] is True
    assert root["evidence_commit"]["sha"] == "a4ba4476054b587589d276b460a2a27294d69c7e"
    assert root["evidence_commit"]["tree"]["sha"] == "f56d0dad813ec64403d8a53c8c1dd60db20b88ad"
    assert closure["candidate"] == publication["source_commit"] == whole["source_commit"] == root["candidate"] == "f020f40682be822e8084eb72851ed6a7e10694aa"
    assert closure["state"] == "CLOSED_1_PRESERVED" and closure["original_acquisitions"] == 1 and closure["opaque_acquisitions"] == 0
    assert closure["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert closure["run"] == 52249845421 and closure["job"] == 161578316415 and closure["attempt"] == 1
    assert closure["original"] == root["original"]
    assert publication["run_id"] == 52249845421 and publication["attempt"] == 1
    assert publication["mathematical_status"] == "passed" and publication["mathematical_acceptance"] == whole
    assert whole["status"] == "passed" and whole["verification_scope"] == "TARGET_ONLY"
    assert whole["targets"] == [r["module"] for r in old_manifest["targets"]] and whole["endpoint_count"] == 6
    assert whole["fresh_target_compilations"] == whole["fresh_target_official_replays"] == whole["explicit_imported_type_examples"] == 6
    assert outcomes["mathematical_acceptance_present"] is True and all(v == "success" for v in outcomes["outcomes"].values())
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    checker = canonical239_exact_json(pins["official-checker-identity.json"], "original official checker")
    compiler = canonical239_exact_json(pins["runtime-identity.json"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 6 and [r["module"] for r in rows] == whole["targets"]
    assert [r["module"] for r in root["accepted"]] == [r["module"] for r in rows]
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    acceptance_names = []
    for index, row in enumerate(rows):
        module = row["module"]
        short = module.split(".")[-1]
        acceptance_name = "acceptance-" + short + ".json"
        acceptance_names.append(acceptance_name)
        accepted = canonical239_exact_json(pins[acceptance_name], "whole original individual acceptance")
        assert accepted == overlay["complete_original_acceptances"][index] == whole["modules"][index]
        target = old_manifest["targets"][index]
        assert accepted["module"] == module and accepted["status"] == "passed"
        assert accepted["source_commit"] == closure["candidate"] and accepted["run_id"] == str(closure["run"]) and accepted["attempt"] == "1"
        assert accepted["verification_scope"] == "TARGET_ONLY" and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and len(accepted["endpoints"]) == 1
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        assert accepted["canonical_active_integration"] == "BLOCKED_SEPARATE_GATE_REQUIRED"
        assert accepted["official_checker"] == checker
        canonical239_exact_bytes(accepted["source"], "accepted source restored only")
        canonical239_exact_bytes(accepted["imported_audit_source"], "unchanged original full-input audit")
        assert root["accepted"][index]["source"] == accepted["source"] and root["accepted"][index]["audit"] == accepted["imported_audit_source"]
        assert root["accepted"][index]["acceptance"] == pins[acceptance_name]
        assert {k:root["accepted"][index]["object"][k] for k in ["bytes","sha256"]} == accepted["object"]
        assert root["accepted"][index]["future_recompile_or_replay"] is False
        for prefix in ["compile-","official-replay-","imported-type-audit-"]:
            stage = prefix + short
            record = canonical239_exact_json(pins[stage+".json"], "original strict stage")
            assert record["status"] == "passed" and record["returncode"] == 0
            assert record["address_space_bytes"] == 8589934592 and record["stack_bytes"] == 67108864
            assert record["wall_seconds_limit"] == 1200 and len(record["cpu_affinity"]) == 1
            if prefix == "official-replay-":
                assert record["command"][0].endswith("/lean4checker") and record["command"][-1] == module
            else:
                assert all(v in record["command"] for v in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            for suffix in [".json",".log"]:
                name = stage + suffix
                assert accepted["actual_stage_receipts"][name] == sums[name]
                assert all(publication["readable_files"][name][k] == sums[name][k] for k in ["bytes","sha256"])
            assert accepted["actual_stage_receipts"][stage+".json"] == {k:pins[stage+".json"][k] for k in ["bytes","sha256"]}
            assert accepted["actual_stage_receipts"][stage+".log"] == {"bytes":record["log_bytes"],"sha256":record["log_sha256"]}
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original imported audit output").decode("utf-8")
        assert audit_axioms(audit_log, accepted["endpoints"]) == accepted["observed_axioms"]
        assert all(set(v) <= ALLOWED for v in accepted["observed_axioms"].values())
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["trace"] is row["replay_key"] is row["report_id"] is None
        assert row["selected_source"] == accepted["source"] and row["selected_audit"] == accepted["imported_audit_source"]
        assert row["original_individual_acceptance"] == pins[acceptance_name] and row["restoration_authority"] == pins["root_intake"]
        assert row["registry_admission_claim"] is False and row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["kind"] == "pair94" and row["raw_provenance"]["source_commit"] == closure["candidate"]
        assert row["raw_provenance"]["endpoints"] == accepted["endpoints"] and row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        members = [row["source"],row["object"],row["raw_provenance"]["summary"],row["raw_provenance"]["runtime"],row["raw_provenance"]["compiler_runtime"],row["raw_provenance"]["postcheck"],row["raw_provenance"]["audit_source"]]
        members += [p for stage in row["raw_provenance"]["stages"].values() for p in stage.values()]
        for p in members:
            assert p["archive_id"] == archive["id"] == intake["id"]
            assert sums[p["member"]] == {k:p[k] for k in ["bytes","sha256"]}
        assert {k:row["source"][k] for k in ["bytes","sha256"]} == {k:accepted["source"][k] for k in ["bytes","sha256"]}
        assert {k:row["object"][k] for k in ["bytes","sha256"]} == accepted["object"]
        assert module not in TARGETS and module not in {r["module"] for r in basis["modules"]}
    assert sorted(outcomes["module_acceptances"]) == sorted(acceptance_names)
    assert archive["bytes"] == publication["archive"]["bytes"] == 50548839
    assert archive["sha256"] == publication["archive"]["sha256"]
    assert len(archive["parts"]) == len(publication["archive"]["parts"]) == 13
    assert sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert archive["parts"] == [{**{k:p[k] for k in ["path","bytes","sha256","index","offset"]},"blob":p["blob_sha"]} for p in publication["archive"]["parts"]]
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original parts metadata")
    assert parts["bytes"] == archive["bytes"] and parts["sha256"] == archive["sha256"]
    assert intake["raw"] == whole and all(intake[k] == pins["acceptance.json"][k] for k in ["path","blob","bytes","sha256"])
    assert intake["whole_publication"] == pins["publication"] and intake["whole_original_custody"] == pins["closure"]

    custody_document = canonical239_exact_json(pins["incoming_custody"], "whole original Incoming custody lookup")
    custody = custody_document["original_incoming_custody"]
    incoming = overlay["incoming_original_descriptor"]
    incoming_report = overlay["incoming_complete_report"]
    incoming_raw = canonical239_exact_bytes(pins["incoming_report"], "whole original Incoming canonical report")
    incoming_full = json.loads(incoming_raw)
    incoming_acceptance = canonical239_exact_json(pins["incoming:acceptance.json"], "whole original Incoming acceptance")
    module = incoming["module"]
    assert module == "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"
    assert custody["full_original_canonical_report"]["complete_raw"].encode("utf-8") == incoming_raw
    assert custody["full_original_canonical_report"]["pin"] == pins["incoming_report"]
    assert incoming_full["status"] == "passed" and incoming_full["errors"] == [] and incoming_full["toolchain"] == TOOLCHAIN
    assert incoming_full["source_commit"] == custody["source_commit"] == incoming["original_source_commit"] == "a082a2560803c28970e9e931f28af6fbc3590ba7"
    assert all(incoming_full["phases"][k]["status"] == "passed" for k in ["rules","build","kernel_replay","axioms"])
    assert incoming_full["phases"]["kernel_replay"]["errors"] == []
    assert incoming_full["source_modules_sha256"][module] == incoming["source"]["sha256"]
    assert incoming_full["phases"]["kernel_replay"]["accepted_module_keys"][module] == incoming["replay_key"] == custody["accepted_module_key"]
    assert incoming_acceptance["status"] == "passed" and incoming_acceptance["target_key"] == incoming["replay_key"]
    assert incoming_acceptance["source_commit"] == incoming["original_source_commit"] and incoming_acceptance["source_sha256"] == incoming["source"]["sha256"]
    assert all(set(v) <= ALLOWED for v in incoming_acceptance["axioms"].values())
    assert incoming["acceptance_kind"] == "ORIGINAL_CANONICAL_REPORT" and incoming["report_id"] == "incoming-original-full"
    assert incoming["original_custody_lookup"] == pins["incoming_custody"]
    assert incoming["original_acceptance"] == pins["incoming:acceptance.json"] and incoming["registry_admission_claim"] is False
    assert incoming["original_evidence_commit"] == custody["evidence_commit"] == "37e939127d4b814595dfe62a9826050ade0133ec"
    assert incoming["direct_imports"] == ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]
    original_archive = next(r for r in basis["archives"] if r["id"] == "prefix-foundation")
    assert original_archive["bytes"] == custody["original_archive_metadata"]["bytes"]
    assert original_archive["sha256"] == custody["original_archive_metadata"]["sha256"]
    assert len(original_archive["parts"]) == 1 and original_archive["parts"][0]["blob"] == custody["original_archive_metadata"]["blob"]
    for label in ["source","object","trace"]:
        member = incoming[label]
        assert member["archive_id"] == "prefix-foundation"
        assert custody["exact_member_metadata"][member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
    assert incoming_report == {"id":"incoming-original-full","path":pins["incoming_report"]["path"],"blob_sha":pins["incoming_report"]["blob"],"bytes":pins["incoming_report"]["bytes"],"sha256":pins["incoming_report"]["sha256"],"source_commit":custody["source_commit"]}
    assert overlay["incoming_publication_qualification"] == custody["publication_qualification"]
    assert module not in TARGETS and module not in {r["module"] for r in basis["modules"]}
    assert DEPS["modules"] == basis["modules"] + rows + [incoming]
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"] + [incoming_report]
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 239
    assert len(DEPS["archives"]) == 35 and len(DEPS["raw_intakes"]) == 24 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree"]:
        assert DEPS[key] == basis[key], key
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] = 9
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] = 117
    global_overlay["combined_whole_contexts"] = 45
    assert DEPS["global_native_success_overlay"] == global_overlay
    assert DEPS["external_original_canonical_extension"]["descriptor"] == incoming
    assert DEPS["external_original_canonical_extension"]["whole_report"] == incoming_report
    assert DEPS["external_original_canonical_extension"]["registered_pool_mutation"] is False
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    scope = overlay["scope"]
    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == scope["fresh_modules"]
    assert len(interfaces) == sum(len(r["endpoints"]) for r in targets) == scope["endpoints"]
    assert sum(p["explicit_inputs"] for p in interfaces) == scope["explicit_inputs"]
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == scope["explicit_inputs"]
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == len(targets)
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"] + " exact source")
        audit = canonical239_exact_bytes(target["audit"], target["module"] + " exact audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] is True for p in selected_interfaces)
        assert all(p["source_audit_type_equal_after_exact_owning_qualification"] is True for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":len(TARGETS),"endpoints":len(interfaces),"explicit_inputs":scope["explicit_inputs"],"full_argument_counts":[[p["explicit_inputs"] for p in interfaces if p["module"] == t["module"]] for t in targets],"imported_audit_processes":len(TARGETS),"visibility_only_helpers":0}
    limits = json.loads(json.dumps(basis["resource_limits"]))
    limits.update(native_targets=len(TARGETS),official_target_replays=len(TARGETS),explicit_imported_type_examples=len(interfaces),accepted_dependency_modules=239,selected_dependency_modules=239,full_explicit_audit_arguments=scope["explicit_inputs"],fresh_target_imported_audit_processes=len(TARGETS))
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows} | {incoming["module"]})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 239
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == len(names) + len(TARGETS)
    assert set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 239 + len(TARGETS)
    assert graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == graph["project_node_count"] + 2
    assert graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges) + 1
    counts = dict(basis["actual_current_kind_counts"])
    counts.update(RAW_OFFICIAL_CHECKER_RECEIPTS=71,ORIGINAL_CANONICAL_REPORT=2)
    assert DEPS["actual_current_kind_counts"] == counts
    assert DEPS["available_R94_originals"]["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert DEPS["available_R94_originals"]["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert DEPS["available_R94_originals"]["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert DEPS["available_R94_originals"]["active_R94_rows"] == 71
    assert DEPS["available_R94_originals"]["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert DEPS["available_R94_originals"]["available_row_count"] == 116 and DEPS["available_R94_originals"]["available_whole_context_count"] == 44
    assert DEPS["available_R94_originals"]["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert DEPS["available_R94_originals"]["archival_only_R94_rows"] == 45
    historical_interface = DEPS["historical232_validation_interface"]
    assert historical_interface["current_global_state"] is False
    assert historical_interface["historical_READY"] == pins["READY"]
    assert historical_interface["historical_originals"] == 232 and historical_interface["current_originals"] == 239
    assert DEPS["canonical239_report_routing"]["current_report_ids"] == ["original-full","incoming-original-full"]
    assert DEPS["canonical239_report_routing"]["historical_single_report_helper_changed"] is False
    save("canonical239-original-restoration-binding.json",{
        "status":"CURRENT239_EXACT_ORIGINAL_RESTORATION_AND_SOURCE_COHORT_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":239,"new_original_successes":[r["module"] for r in rows],
        "external_original_canonical_supplier":incoming["module"],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "new_original_objects":[r["object"] for r in rows],
        "targets":TARGETS,"endpoints":len(interfaces),"full_explicit_inputs":scope["explicit_inputs"],
        "current_overlay":expected,"historical_validation":historical,
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical239_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:232] == CANONICAL239_HISTORICAL232_READY["modules"]
    assert len(current["modules"]) == 239
    try:
        DEPS = CANONICAL239_HISTORICAL232_READY
        legacy, historical = remaining6_historical_original_view()
    finally:
        DEPS = current
    save("canonical239-historical232-validation-scope.json",{
        "status":"EXACT_HISTORICAL232_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":232,"current_originals":239,
        "current_mandatory_binding":"canonical239-original-restoration-binding.json",
        "historical_READY":CANONICAL239_HISTORICAL232_PIN,
        "nested_historical230_scope":"remaining6-historical230-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

def canonical239_report_legacy_view(deps, legacy, reports, manifest):
    assert deps["reports"][:1] == CANONICAL239_HISTORICAL232_READY["reports"]
    assert len(deps["reports"]) == len(reports) == 2
    assert set(reports) == {"original-full","incoming-original-full"}
    historical_reports = {"original-full":reports["original-full"]}
    legacy_reports = canonical_report_legacy_view(CANONICAL239_HISTORICAL232_READY, legacy, historical_reports, manifest)
    assert legacy_reports == {} and set(reports) == {"original-full","incoming-original-full"}
    return legacy_reports


# Mandatory current241 validation; historical239 remains an authenticated past view.
CANONICAL241_HISTORICAL239_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c249-canonical-current239-terminal66-R1-READY-PREPARATION_ONLY.json","blob":"aa4412f68199f004e8fd0b470938d325071670db","bytes":7887561,"sha256":"ba70e315be92b6ef1df01c41540cfbb65378b9a8e5cbb290fb273c34427d2e1e"}
CANONICAL241_HISTORICAL239_READY = canonical239_exact_json(CANONICAL241_HISTORICAL239_PIN, "whole authenticated historical239 READY")

def canonical241_original_binding():
    expected = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c253-remaining42-current241-original-success-overlay.json","blob":"a19c69fa60ddda9498625c420c2c3f47c8f9be3b","bytes":659443,"sha256":"1cec054e77c20df2e83cbe8a6dc75e52a14007f9e7bb042ae82293f118b11bcd"}
    overlay = canonical239_exact_json(expected, "mandatory current241 original-success and remaining42 overlay")
    assert overlay["schema"] == "P196_REMAINING42_CURRENT241_ORIGINAL_SUCCESS_V1"
    assert DEPS["current241_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current241_original_restoration"] == DEPS["current241_original_restoration"]
    pins = overlay["input_pins"]
    basis = CANONICAL241_HISTORICAL239_READY
    assert pins["READY"] == CANONICAL241_HISTORICAL239_PIN
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed44 manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed44 runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed44 source inventory")
    old_controls = canonical239_exact_json(pins["controls"], "whole executed44 controls")
    canonical239_exact_json(basis["current239_original_restoration"]["overlay"], "whole historical239 restoration overlay")
    assert old_controls["complete_sources"]["runner"].encode("utf-8") == old_runner
    assert old_inventory["targets"] == old_manifest["targets"] == overlay["complete_historical_targets"]
    assert old_inventory["complete_public_interfaces"] == overlay["complete_historical_interfaces"]
    assert len(basis["modules"]) == basis["selected_module_count"] == 239
    assert len(basis["archives"]) == 35 and len(basis["raw_intakes"]) == 24 and len(basis["reports"]) == 2
    assert basis["original_current_accepted_total"] == 331
    assert len(old_manifest["targets"]) == 44 and old_manifest["execution"]["full_explicit_audit_arguments"] == 695
    assert old_manifest["runtime"] == MANIFEST["runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"] and old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["pending_later_targets"] == MANIFEST["pending_later_targets"]
    old_files = {p["path"]:p for p in old_manifest["files"]}
    for label, filename in [("READY","dependency-carriers.json"),("runner","run_gate.py"),("registry","target-registry.json")]:
        assert all(old_files[overlay["gate_directory"]+filename][k] == pins[label][k] for k in ["blob","bytes","sha256"])
    prior_binding = canonical239_exact_json(pins["current239_binding"], "saved original current239 validation")
    prior_scope = canonical239_exact_json(pins["historical232_scope"], "saved original historical232 routing")
    preflight_receipt = canonical239_exact_json(pins["preflight"], "saved original44 preflight")
    assert prior_binding["status"] == "CURRENT239_EXACT_ORIGINAL_RESTORATION_AND_SOURCE_COHORT_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 239
    assert prior_binding["endpoints"] == 66 and prior_binding["full_explicit_inputs"] == 695
    assert prior_binding["targets"] == basis["selected_target_order"] == [t["module"] for t in old_manifest["targets"]]
    assert prior_binding["current_overlay"] == basis["current239_original_restoration"]["overlay"]
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_scope["status"] == "EXACT_HISTORICAL232_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 239
    assert prior_scope["historical_READY"] == basis["historical232_validation_interface"]["historical_READY"]
    assert preflight_receipt["status"] == "passed" and preflight_receipt["endpoint_count"] == 66
    assert preflight_receipt["targets"] == basis["selected_target_order"]
    assert preflight_receipt["source_commit"] == overlay["executed_candidate"]
    publication = canonical239_exact_json(pins["publication"], "whole failed original44 publication")
    sums = canonical239_exact_json(pins["SHA256SUMS"], "whole original archive member metadata")
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original13-part archive metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original44 custody")
    intake_authority = canonical239_exact_json(pins["intake_authority"], "exact two-original restoration descriptor provider")
    intake_peer = canonical239_exact_json(pins["intake_peer"], "genuine independent77 original-success review")
    assert intake_authority == overlay["complete_intake_authority"]
    assert intake_authority["independent_intake"] == pins["intake_peer"] == DEPS["current241_original_restoration"]["independent_review"]
    assert intake_peer["genuine_independent_review"] is True and intake_peer["reviewer"] == "proof_inventory"
    assert intake_peer["check_count"] == 77 and intake_peer["all_checks_pass"] is True
    assert intake_peer["blocking_findings"] == [] and intake_peer["subject_corrections"] == []
    assert intake_peer["executed_result"]["check_count"] == intake_peer["executed_result"]["passed"] == 77
    assert intake_peer["executed_result"]["all_checks_pass"] is True
    assert intake_peer["original_candidate"] == overlay["executed_candidate"] and intake_peer["evidence_commit"] == overlay["evidence_commit"] and intake_peer["evidence_tree"] == overlay["evidence_tree"]
    assert intake_peer["run_id"] == 52270066389 and intake_peer["job_id"] == 161644559493 and intake_peer["attempt"] == 1
    assert intake_peer["accepted_module_count"] == 2 and intake_peer["accepted_endpoint_count"] == 3 and intake_peer["accepted_explicit_input_count"] == 18
    assert intake_peer["global_acceptance"] is None and intake_peer["prior_FINAL"] == pins["previous_FINAL"]
    assert intake_authority["original_custody"] == intake_peer["original_custody"]
    assert intake_authority["accepted_details"] == intake_peer["accepted_details"]
    assert intake_authority["measured_partial_result"] == intake_peer["scope"]
    assert closure == overlay["complete_original_closure"]
    assert closure["state"] == "CLOSED1_PERMANENTLY" and closure["original_endpoint_invocations"] == closure["original_successful_acquisitions"] == 1
    assert closure["run_id"] == 52270066389 and closure["job_id"] == 161644559493 and closure["attempt"] == 1 and closure["candidate"] == overlay["executed_candidate"]
    assert publication == overlay["complete_original_publication"]
    assert publication["status"] == "EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert publication["mathematical_status"] == "incomplete_or_failed" and publication["mathematical_acceptance"] is None
    assert publication["source_commit"] == overlay["executed_candidate"]
    for name, member in [("READY","controls/dependency-carriers.json"),("manifest","controls/gate_manifest.json"),("runner","controls/run_gate.py")]:
        assert publication["readable_files"][member]["blob_sha"] == pins[name]["blob"]
        assert all(publication["readable_files"][member][k] == pins[name][k] for k in ["bytes","sha256"])
    assert int(publication["run_id"]) == 52270066389 and int(publication["attempt"]) == 1
    assert overlay["original_custody"]["original_acquisitions"] == 1
    assert overlay["original_custody"]["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert overlay["original_custody"]["opaque_acquisitions"] == 0
    assert overlay["evidence_commit"] == "04e3ced84b50f5f7dbc8671099292a9923472027"
    assert overlay["evidence_tree"] == "f06e31a1089a6599910b560d956d95f231c14d4d"
    assert overlay["executed_candidate"] == "39095ab6780d31e38e1361de5af20fa5b8f9846e"
    postcheck = canonical239_exact_json(pins["postcheck"], "original imports unchanged after partial failure")
    outcomes = canonical239_exact_json(pins["outcomes"], "whole original44 terminal outcomes")
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    assert outcomes["source_commit"] == overlay["executed_candidate"] and outcomes["mathematical_acceptance_present"] is False
    assert outcomes == overlay["complete_original_outcomes"]
    assert outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert all(outcomes["outcomes"][name] == "success" for name in ["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"])
    accepted_targets = old_manifest["targets"][:2]
    assert sorted(outcomes["module_acceptances"]) == sorted("acceptance-"+t["name"]+".json" for t in accepted_targets)
    checker = canonical239_exact_json(pins["checker"], "original pinned official checker")
    compiler = canonical239_exact_json(pins["compiler"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 2 and [r["module"] for r in rows] == [t["module"] for t in accepted_targets]
    assert rows == intake_authority["restoration_descriptors"]
    assert overlay["new_archive"] == intake_authority["archive"] and overlay["new_raw_intake"] == intake_authority["raw_intake"]
    assert intake_authority["raw_intake"]["raw"] == publication
    assert intake_authority["complete_current239_binding"] == prior_binding and intake_authority["complete_preflight"] == preflight_receipt and intake_authority["complete_historical232_scope"] == prior_scope
    for index, target in enumerate(accepted_targets):
        row = rows[index]
        assert row["restoration_authority"] == pins["intake_peer"]
        assert {k:v for k,v in row.items() if k != "restoration_authority"} == intake_peer["restoration_descriptor_templates"][index]
        short = target["name"]
        accepted = canonical239_exact_json(pins["acceptance:"+short], "whole original individual target acceptance")
        assert accepted == overlay["complete_original_acceptances"][index]
        assert accepted["status"] == "passed" and accepted["verification_scope"] == "TARGET_ONLY"
        assert accepted["source_commit"] == overlay["executed_candidate"] and int(accepted["run_id"]) == 52270066389 and int(accepted["attempt"]) == 1
        assert accepted["module"] == target["module"] and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and accepted["official_checker"] == checker
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        canonical239_exact_bytes(target["source"], "accepted source now restoration-only")
        canonical239_exact_bytes(target["audit"], "unchanged original full-input audit")
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["raw_provenance"]["kind"] == "partial94"
        assert row["source"]["bytes"] == target["source"]["bytes"] and row["source"]["sha256"] == target["source"]["sha256"]
        assert accepted["object"] == {k:row["object"][k] for k in ["bytes","sha256"]}
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == target["endpoints"]
        assert row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        assert row["raw_provenance"]["source_commit"] == overlay["executed_candidate"]
        assert int(row["raw_provenance"]["run_id"]) == 52270066389 and int(row["raw_provenance"]["attempt"]) == 1
        assert row["raw_provenance"]["intake_id"] == overlay["new_raw_intake"]["id"]
        for label in ["source","object"]:
            member = row[label]
            assert member["archive_id"] == overlay["new_archive"]["id"]
            assert sums[member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
        for stage_name, prefix in [("compile","compile-"),("replay","official-replay-"),("audit","imported-type-audit-")]:
            name = prefix+short
            stage = canonical239_exact_json(pins[name+".json"], "original strict stage")
            log = canonical239_exact_bytes(pins[name+".log"], "original complete stage log")
            assert stage["status"] == "passed" and stage["returncode"] == 0
            assert stage["wall_seconds_limit"] == 1200 and stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
            assert len(stage["cpu_affinity"]) == 1
            if stage_name == "replay":
                assert stage["command"][0].endswith("/lean4checker") and stage["command"][-1] == target["module"]
            else:
                assert all(arg in stage["command"] for arg in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            assert len(log) == stage["log_bytes"] and sha(log) == stage["log_sha256"]
            for suffix in [".json",".log"]:
                key = name+suffix
                assert accepted["actual_stage_receipts"][key] == sums[key]
                assert all(publication["readable_files"][key][k] == sums[key][k] == pins[key][k] for k in ["bytes","sha256"])
                assert row["raw_provenance"]["stages"][stage_name]["receipt" if suffix == ".json" else "log"] == {"archive_id":overlay["new_archive"]["id"],"member":key,**sums[key]}
        assert row["raw_provenance"]["summary"] == {"archive_id":overlay["new_archive"]["id"],"member":"acceptance-"+short+".json",**sums["acceptance-"+short+".json"]}
        for key, filename in [("runtime","official-checker-identity.json"),("compiler_runtime","runtime-identity.json"),("postcheck","import-postcheck.json")]:
            assert row["raw_provenance"][key] == {"archive_id":overlay["new_archive"]["id"],"member":filename,**sums[filename]}
        audit_member = row["raw_provenance"]["audit_source"]
        assert audit_member["archive_id"] == overlay["new_archive"]["id"]
        assert sums[audit_member["member"]] == {k:audit_member[k] for k in ["bytes","sha256"]}
        assert all(audit_member[k] == target["audit"][k] for k in ["bytes","sha256"])
        assert row["raw_provenance"]["audit_kind"] == "IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original full-input axiom output").decode("utf-8")
        assert audit_axioms(audit_log, target["endpoints"]) == accepted["observed_axioms"]
        assert target["module"] not in TARGETS
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert intake["path"] == pins["publication"]["path"] and all(intake[k] == pins["publication"][k] for k in ["blob","bytes","sha256"])
    assert archive["bytes"] == publication["archive"]["bytes"] == parts["bytes"] == 51689183
    assert archive["sha256"] == publication["archive"]["sha256"] == parts["sha256"] == "da47f22b141f6411abefccffbdb0fb6eaa642b67c86c6cf2d03dfc2bb6563393"
    assert len(archive["parts"]) == 13 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert all(all(a[k] == p[k] for k in ["path","bytes","sha256","index","offset"]) and a["blob"] == p["blob_sha"] for a,p in zip(archive["parts"],publication["archive"]["parts"]))
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"]
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 241
    assert len(DEPS["archives"]) == 36 and len(DEPS["raw_intakes"]) == 25 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree","current239_original_restoration","historical232_validation_interface","canonical239_report_routing","external_original_canonical_extension"]:
        assert DEPS[key] == basis[key], key
    assert DEPS["original_current_accepted_total"] == 331
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] += 2
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] += 2
    global_overlay["combined_whole_contexts"] += 1
    assert DEPS["global_native_success_overlay"] == global_overlay
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    historical_targets = json.loads(json.dumps(old_manifest["targets"][2:]))
    assert historical_targets[0]["source"] == overlay["measured_repair"]["before_source"]
    historical_targets[0]["source"] = overlay["measured_repair"]["after_source"]
    assert targets == historical_targets and len(targets) == 42
    assert interfaces == old_inventory["complete_public_interfaces"][3:] and len(interfaces) == 63
    assert sum(p["explicit_inputs"] for p in interfaces) == 677
    repair_record = canonical239_exact_json(overlay["measured_repair"]["contract"], "complete measured source repair")
    repair_peer = canonical239_exact_json(overlay["measured_repair"]["independent_review"], "genuine independent measured source repair review")
    assert repair_record["complete_old_source"] == old_inventory["complete_fresh_source_records"][2]["complete_source"]
    assert repair_record["complete_selected_source"].encode("utf-8") == canonical239_exact_bytes(targets[0]["source"], "exact selected measured repair")
    op = repair_record["operation"]
    assert op["count"] == 1 and repair_record["complete_old_source"].count(op["from"]) == 1
    assert repair_record["complete_old_source"].replace(op["from"], op["to"]) == repair_record["complete_selected_source"]
    assert repair_record["complete_selected_source"].replace(op["to"], op["from"]) == repair_record["complete_old_source"]
    assert repair_peer["execution"]["independent_checks"] == repair_peer["execution"]["passed"] == 45 and repair_peer["execution"]["failed"] == 0
    assert repair_peer["complete_selected_source"] == repair_record["complete_selected_source"] and repair_peer["subject_corrections"] == []
    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == 42
    assert sum(len(r["endpoints"]) for r in targets) == 63
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 677
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current42 source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == 42
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"]+" exact selected source")
        audit = canonical239_exact_bytes(target["audit"], target["module"]+" exact selected audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] and p["source_audit_type_equal_after_exact_owning_qualification"] for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":42,"endpoints":63,"explicit_inputs":677,"full_argument_counts":basis["fresh_scope"]["full_argument_counts"][2:],"imported_audit_processes":42,"visibility_only_helpers":0}
    limits = dict(basis["resource_limits"])
    limits.update(native_targets=42,official_target_replays=42,explicit_imported_type_examples=63,accepted_dependency_modules=241,selected_dependency_modules=241,full_explicit_audit_arguments=677,fresh_target_imported_audit_processes=42)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 241
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == 283 and set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 283 and graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == 285 and graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges)+1
    counts = dict(basis["actual_current_kind_counts"])
    counts["RAW_OFFICIAL_CHECKER_RECEIPTS"] += 2
    assert DEPS["actual_current_kind_counts"] == counts
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert available["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert available["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert available["active_R94_rows"] == 73
    assert available["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert available["available_row_count"] == 118 and available["available_whole_context_count"] == 45
    assert available["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert available["archival_only_R94_rows"] == 45
    historical = DEPS["historical239_validation_interface"]
    assert historical["current_global_state"] is False and historical["historical_READY"] == CANONICAL241_HISTORICAL239_PIN
    assert historical["historical_originals"] == 239 and historical["current_originals"] == 241
    save("canonical241-original-restoration-binding.json",{
        "status":"CURRENT241_EXACT_ORIGINAL_RESTORATION_AND_REMAINING42_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":241,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "targets":TARGETS,"endpoints":63,"full_explicit_inputs":677,
        "current_overlay":expected,"historical_validation":overlay["historical_validation"],
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical241_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:239] == CANONICAL241_HISTORICAL239_READY["modules"]
    assert len(current["modules"]) == 241
    try:
        DEPS = CANONICAL241_HISTORICAL239_READY
        legacy, historical = canonical239_historical_original_view()
    finally:
        DEPS = current
    save("canonical241-historical239-validation-scope.json",{
        "status":"EXACT_HISTORICAL239_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":239,"current_originals":241,
        "current_mandatory_binding":"canonical241-original-restoration-binding.json",
        "historical_READY":CANONICAL241_HISTORICAL239_PIN,
        "nested_historical232_scope":"canonical239-historical232-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

# Mandatory current242 validation; historical241 remains an authenticated past view.
CANONICAL242_HISTORICAL241_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c253-remaining42-current241-READY-PREPARATION_ONLY.json","blob":"9c60e19b7cb14174023344234879216603c9cea7","bytes":8220579,"sha256":"6f0ab58da6e73bb690af8f0b0d62077cf89d29c510486b42eb960442fa5810cf"}
CANONICAL242_HISTORICAL241_READY = canonical239_exact_json(CANONICAL242_HISTORICAL241_PIN, "whole authenticated historical241 READY")

def canonical242_original_binding():
    expected = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c257-remaining41-current242-original-success-overlay.json","blob":"b1ad086ad15c23fc02ab4d2125f0ff5531c5d8c1","bytes":611270,"sha256":"e6e5ceb5c6d845cd3100981c61481be62b14353acbe21edac9fad5fe27828011"}
    overlay = canonical239_exact_json(expected, "mandatory current242 original-success and remaining41 overlay")
    assert overlay["schema"] == "P196_REMAINING41_CURRENT242_ORIGINAL_SUCCESS_V1"
    assert DEPS["current242_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current242_original_restoration"] == DEPS["current242_original_restoration"]
    pins = overlay["input_pins"]
    basis = CANONICAL242_HISTORICAL241_READY
    assert pins["READY"] == CANONICAL242_HISTORICAL241_PIN
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed42 manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed42 runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed42 source inventory")
    old_controls = canonical239_exact_json(pins["controls"], "whole executed42 controls")
    canonical239_exact_json(basis["current241_original_restoration"]["overlay"], "whole historical241 restoration overlay")
    assert old_controls["complete_sources"]["runner"].encode("utf-8") == old_runner
    assert old_inventory["targets"] == old_manifest["targets"] == overlay["complete_historical_targets"]
    assert old_inventory["complete_public_interfaces"] == overlay["complete_historical_interfaces"]
    assert len(basis["modules"]) == basis["selected_module_count"] == 241
    assert len(basis["archives"]) == 36 and len(basis["raw_intakes"]) == 25 and len(basis["reports"]) == 2
    assert basis["original_current_accepted_total"] == 331
    assert len(old_manifest["targets"]) == 42 and old_manifest["execution"]["full_explicit_audit_arguments"] == 677
    assert old_manifest["runtime"] == MANIFEST["runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"] and old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["pending_later_targets"] == MANIFEST["pending_later_targets"]
    old_files = {p["path"]:p for p in old_manifest["files"]}
    for label, filename in [("READY","dependency-carriers.json"),("runner","run_gate.py"),("registry","target-registry.json")]:
        assert all(old_files[overlay["gate_directory"]+filename][k] == pins[label][k] for k in ["blob","bytes","sha256"])
    prior_binding = canonical239_exact_json(pins["current241_binding"], "saved original current241 validation")
    prior_scope = canonical239_exact_json(pins["historical239_scope"], "saved original historical239 routing")
    preflight_receipt = canonical239_exact_json(pins["preflight"], "saved original42 preflight")
    assert prior_binding["status"] == "CURRENT241_EXACT_ORIGINAL_RESTORATION_AND_REMAINING42_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 241
    assert prior_binding["endpoints"] == 63 and prior_binding["full_explicit_inputs"] == 677
    assert prior_binding["targets"] == basis["selected_target_order"] == [t["module"] for t in old_manifest["targets"]]
    assert prior_binding["current_overlay"] == basis["current241_original_restoration"]["overlay"]
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_scope["status"] == "EXACT_HISTORICAL239_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 241
    assert prior_scope["historical_READY"] == basis["historical239_validation_interface"]["historical_READY"]
    assert preflight_receipt["status"] == "passed" and preflight_receipt["endpoint_count"] == 63
    assert preflight_receipt["targets"] == basis["selected_target_order"]
    assert preflight_receipt["source_commit"] == overlay["executed_candidate"]
    publication = canonical239_exact_json(pins["publication"], "whole failed original42 publication")
    sums = canonical239_exact_json(pins["SHA256SUMS"], "whole original archive member metadata")
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original13-part archive metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original42 custody")
    intake_authority = canonical239_exact_json(pins["intake_authority"], "exact one-original restoration descriptor provider")
    intake_peer = canonical239_exact_json(pins["intake_peer"], "genuine independent original-success review")
    assert intake_authority == overlay["complete_intake_authority"]
    assert intake_authority["independent_intake"] == pins["intake_peer"] == DEPS["current242_original_restoration"]["independent_review"]
    assert intake_peer["genuine_independent_review"] is True and intake_peer["reviewer"] == "proof_inventory"
    assert intake_peer["genuine_independent_evidence_review"] is True
    assert intake_peer["check_count"] == 68 and intake_peer["all_checks_pass"] is True
    assert intake_peer["blocking_findings"] == [] and intake_peer["subject_corrections"] == []
    assert intake_peer["complete_execution"]["check_count"] == 68 and intake_peer["complete_execution"]["all_checks_pass"] is True
    assert len(intake_peer["complete_execution"]["checks"]) == 68 and all(row["pass"] is True for row in intake_peer["complete_execution"]["checks"])
    assert intake_peer["original_candidate"] == overlay["executed_candidate"] and intake_peer["evidence_commit"] == overlay["evidence_commit"] and intake_peer["evidence_tree"] == overlay["evidence_tree"]
    assert intake_peer["run_id"] == 52283785564 and intake_peer["job_id"] == 161690157897 and intake_peer["attempt"] == 1
    assert intake_peer["scope"]["successful_modules"] == 1 and intake_peer["scope"]["successful_endpoints"] == 2 and intake_peer["scope"]["successful_explicit_inputs"] == 30
    assert intake_peer["scope"]["remaining_modules"] == 41 and intake_peer["scope"]["remaining_endpoints"] == 61 and intake_peer["scope"]["remaining_explicit_inputs"] == 647
    assert intake_peer["scope"]["global_acceptance"] is None and intake_peer["prior_FINAL96"] == pins["previous_FINAL"]
    assert intake_authority["original_custody"] == intake_peer["original_custody"]
    assert len(intake_authority["accepted_details"]) == 1
    detail = intake_authority["accepted_details"][0]
    assert detail["original_acceptance"] == intake_peer["complete_original_acceptance"] == intake_peer["complete_execution"]["original_acceptance"]
    assert detail["original_acceptance_pin"] == intake_peer["original_acceptance_pin"]
    assert detail["source"] == intake_peer["accepted_source"] and detail["audit"] == intake_peer["accepted_audit"]
    assert detail["complete_public_interfaces"] == intake_peer["complete_public_interfaces"]
    assert detail["stage_pins"] == intake_peer["stage_pins"] and detail["source_authority"] == intake_peer["source_authorities"]
    assert intake_peer["complete_execution"]["scope"] == intake_peer["scope"]
    assert intake_authority["measured_partial_result"] == intake_peer["scope"]
    assert closure == overlay["complete_original_closure"]
    assert closure["state"] == "CLOSED1_PERMANENTLY" and closure["original_endpoint_invocations"] == closure["original_successful_acquisitions"] == 1
    assert closure["run_id"] == 52283785564 and closure["job_id"] == 161690157897 and closure["attempt"] == 1 and closure["candidate"] == overlay["executed_candidate"]
    assert publication == overlay["complete_original_publication"]
    assert publication["status"] == "EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert publication["mathematical_status"] == "incomplete_or_failed" and publication["mathematical_acceptance"] is None
    assert publication["source_commit"] == overlay["executed_candidate"]
    for name, member in [("READY","controls/dependency-carriers.json"),("manifest","controls/gate_manifest.json"),("runner","controls/run_gate.py")]:
        assert publication["readable_files"][member]["blob_sha"] == pins[name]["blob"]
        assert all(publication["readable_files"][member][k] == pins[name][k] for k in ["bytes","sha256"])
    assert int(publication["run_id"]) == 52283785564 and int(publication["attempt"]) == 1
    assert overlay["original_custody"]["original_acquisitions"] == 1
    assert overlay["original_custody"]["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert overlay["original_custody"]["opaque_acquisitions"] == 0
    assert overlay["evidence_commit"] == "88c9286eb98c63c4ab2d67f3adb4f35afca76fd1"
    assert overlay["evidence_tree"] == "1cf85d0fbd32916b7e9c1bc06701c017e6101755"
    assert overlay["executed_candidate"] == "c3af5f00349dc3daec78c029fb38289723de673d"
    postcheck = canonical239_exact_json(pins["postcheck"], "original imports unchanged after partial failure")
    outcomes = canonical239_exact_json(pins["outcomes"], "whole original42 terminal outcomes")
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    assert outcomes["source_commit"] == overlay["executed_candidate"] and outcomes["mathematical_acceptance_present"] is False
    assert outcomes == overlay["complete_original_outcomes"]
    assert outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert all(outcomes["outcomes"][name] == "success" for name in ["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"])
    accepted_targets = old_manifest["targets"][:1]
    assert sorted(outcomes["module_acceptances"]) == sorted("acceptance-"+t["name"]+".json" for t in accepted_targets)
    checker = canonical239_exact_json(pins["checker"], "original pinned official checker")
    compiler = canonical239_exact_json(pins["compiler"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 1 and [r["module"] for r in rows] == [t["module"] for t in accepted_targets]
    assert rows == intake_authority["restoration_descriptors"]
    assert overlay["new_archive"] == intake_authority["archive"] and overlay["new_raw_intake"] == intake_authority["raw_intake"]
    assert intake_authority["raw_intake"]["raw"] == publication
    assert intake_authority["complete_current241_binding"] == prior_binding and intake_authority["complete_preflight"] == preflight_receipt and intake_authority["complete_historical239_scope"] == prior_scope
    for index, target in enumerate(accepted_targets):
        row = rows[index]
        assert row["restoration_authority"] == pins["intake_peer"]
        assert {k:v for k,v in row.items() if k != "restoration_authority"} == intake_peer["descriptor_templates"][index]
        short = target["name"]
        accepted = canonical239_exact_json(pins["acceptance:"+short], "whole original individual target acceptance")
        assert accepted == overlay["complete_original_acceptances"][index]
        assert accepted["status"] == "passed" and accepted["verification_scope"] == "TARGET_ONLY"
        assert accepted["source_commit"] == overlay["executed_candidate"] and int(accepted["run_id"]) == 52283785564 and int(accepted["attempt"]) == 1
        assert accepted["module"] == target["module"] and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and accepted["official_checker"] == checker
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        canonical239_exact_bytes(target["source"], "accepted source now restoration-only")
        canonical239_exact_bytes(target["audit"], "unchanged original full-input audit")
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["raw_provenance"]["kind"] == "partial94"
        assert row["source"]["bytes"] == target["source"]["bytes"] and row["source"]["sha256"] == target["source"]["sha256"]
        assert accepted["object"] == {k:row["object"][k] for k in ["bytes","sha256"]}
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == target["endpoints"]
        assert row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        assert row["raw_provenance"]["source_commit"] == overlay["executed_candidate"]
        assert int(row["raw_provenance"]["run_id"]) == 52283785564 and int(row["raw_provenance"]["attempt"]) == 1
        assert row["raw_provenance"]["intake_id"] == overlay["new_raw_intake"]["id"]
        for label in ["source","object"]:
            member = row[label]
            assert member["archive_id"] == overlay["new_archive"]["id"]
            assert sums[member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
        for stage_name, prefix in [("compile","compile-"),("replay","official-replay-"),("audit","imported-type-audit-")]:
            name = prefix+short
            stage = canonical239_exact_json(pins[name+".json"], "original strict stage")
            log = canonical239_exact_bytes(pins[name+".log"], "original complete stage log")
            assert stage["status"] == "passed" and stage["returncode"] == 0
            assert stage["wall_seconds_limit"] == 1200 and stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
            assert len(stage["cpu_affinity"]) == 1
            if stage_name == "replay":
                assert stage["command"][0].endswith("/lean4checker") and stage["command"][-1] == target["module"]
            else:
                assert all(arg in stage["command"] for arg in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            assert len(log) == stage["log_bytes"] and sha(log) == stage["log_sha256"]
            for suffix in [".json",".log"]:
                key = name+suffix
                assert accepted["actual_stage_receipts"][key] == sums[key]
                assert all(publication["readable_files"][key][k] == sums[key][k] == pins[key][k] for k in ["bytes","sha256"])
                assert row["raw_provenance"]["stages"][stage_name]["receipt" if suffix == ".json" else "log"] == {"archive_id":overlay["new_archive"]["id"],"member":key,**sums[key]}
        assert row["raw_provenance"]["summary"] == {"archive_id":overlay["new_archive"]["id"],"member":"acceptance-"+short+".json",**sums["acceptance-"+short+".json"]}
        for key, filename in [("runtime","official-checker-identity.json"),("compiler_runtime","runtime-identity.json"),("postcheck","import-postcheck.json")]:
            assert row["raw_provenance"][key] == {"archive_id":overlay["new_archive"]["id"],"member":filename,**sums[filename]}
        audit_member = row["raw_provenance"]["audit_source"]
        assert audit_member["archive_id"] == overlay["new_archive"]["id"]
        assert sums[audit_member["member"]] == {k:audit_member[k] for k in ["bytes","sha256"]}
        assert all(audit_member[k] == target["audit"][k] for k in ["bytes","sha256"])
        assert row["raw_provenance"]["audit_kind"] == "IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original full-input axiom output").decode("utf-8")
        assert audit_axioms(audit_log, target["endpoints"]) == accepted["observed_axioms"]
        assert target["module"] not in TARGETS
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert intake["path"] == pins["publication"]["path"] and all(intake[k] == pins["publication"][k] for k in ["blob","bytes","sha256"])
    assert archive["bytes"] == publication["archive"]["bytes"] == parts["bytes"] == 52264897
    assert archive["sha256"] == publication["archive"]["sha256"] == parts["sha256"] == "067300704c59ac2e963b7b09f6f2cc63a4f7e76bedc94575b71d0e92d86ab735"
    assert len(archive["parts"]) == 13 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert all(all(a[k] == p[k] for k in ["path","bytes","sha256","index","offset"]) and a["blob"] == p["blob_sha"] for a,p in zip(archive["parts"],publication["archive"]["parts"]))
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"]
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 242
    assert len(DEPS["archives"]) == 37 and len(DEPS["raw_intakes"]) == 26 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree","current239_original_restoration","historical232_validation_interface","canonical239_report_routing","external_original_canonical_extension","current241_original_restoration","historical239_validation_interface"]:
        assert DEPS[key] == basis[key], key
    assert DEPS["original_current_accepted_total"] == 331
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] += 1
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] += 1
    global_overlay["combined_whole_contexts"] += 1
    assert DEPS["global_native_success_overlay"] == global_overlay
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    historical_targets = json.loads(json.dumps(old_manifest["targets"][1:]))
    assert historical_targets[0]["source"] == overlay["measured_repair"]["before_source"]
    historical_targets[0]["source"] = overlay["measured_repair"]["after_source"]
    assert targets == historical_targets and len(targets) == 41
    assert interfaces == old_inventory["complete_public_interfaces"][2:] and len(interfaces) == 61
    assert sum(p["explicit_inputs"] for p in interfaces) == 647
    repair_record = canonical239_exact_json(overlay["measured_repair"]["contract"], "complete measured source repair")
    repair_peer = canonical239_exact_json(overlay["measured_repair"]["independent_review"], "genuine independent measured source repair review")
    assert repair_record["complete_old_source"] == old_inventory["complete_fresh_source_records"][1]["complete_source"]
    assert repair_record["complete_new_source"].encode("utf-8") == canonical239_exact_bytes(targets[0]["source"], "exact selected measured repair")
    operations = repair_record["operations"]
    assert len(operations) == 2 and [op["private_theorem"] for op in operations] == ["third_low_zero","third_low_one"]
    assert all(op["old"] == "    (high : 1 = (X + H) / 10)" and op["new"] == "    (_high : 1 = (X + H) / 10)" for op in operations)
    assert repair_record["complete_old_source"].count(operations[0]["old"]) == 2 and repair_record["complete_old_source"].replace(operations[0]["old"],operations[0]["new"]) == repair_record["complete_new_source"] and repair_record["complete_new_source"].replace(operations[0]["new"],operations[0]["old"]) == repair_record["complete_old_source"]
    assert repair_peer["genuine_independent_review_of_root_selected_packet"] is True and repair_peer["reviewer"] == "/root/boundary_physical" and repair_peer["check_count"] == 31 and repair_peer["all_checks_pass"] is True and repair_peer["blocking_findings"] == []
    assert repair_peer["complete_reviewed_root_packet"] == repair_record and repair_peer["subject_corrections"] == [] and repair_record["complete_unchanged_audit"] == old_inventory["complete_fresh_source_records"][1]["complete_audit"] and repair_record["all_hypotheses_retained"] is True and repair_record["linter_disabled"] is False
    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == 41
    assert sum(len(r["endpoints"]) for r in targets) == 61
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 647
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current41 source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == 41
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"]+" exact selected source")
        audit = canonical239_exact_bytes(target["audit"], target["module"]+" exact selected audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] and p["source_audit_type_equal_after_exact_owning_qualification"] for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":41,"endpoints":61,"explicit_inputs":647,"full_argument_counts":basis["fresh_scope"]["full_argument_counts"][1:],"imported_audit_processes":41,"visibility_only_helpers":0}
    limits = dict(basis["resource_limits"])
    limits.update(native_targets=41,official_target_replays=41,explicit_imported_type_examples=61,accepted_dependency_modules=242,selected_dependency_modules=242,full_explicit_audit_arguments=647,fresh_target_imported_audit_processes=41)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 242
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == 283 and set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 283 and graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == 285 and graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges)+1
    counts = dict(basis["actual_current_kind_counts"])
    counts["RAW_OFFICIAL_CHECKER_RECEIPTS"] += 1
    assert DEPS["actual_current_kind_counts"] == counts
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert available["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert available["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert available["active_R94_rows"] == 74
    assert available["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert available["available_row_count"] == 119 and available["available_whole_context_count"] == 46
    assert available["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert available["archival_only_R94_rows"] == 45
    historical = DEPS["historical241_validation_interface"]
    assert historical["current_global_state"] is False and historical["historical_READY"] == CANONICAL242_HISTORICAL241_PIN
    assert historical["historical_originals"] == 241 and historical["current_originals"] == 242
    save("canonical242-original-restoration-binding.json",{
        "status":"CURRENT242_EXACT_ORIGINAL_RESTORATION_AND_REMAINING41_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":242,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "targets":TARGETS,"endpoints":61,"full_explicit_inputs":647,
        "current_overlay":expected,"historical_validation":overlay["historical_validation"],
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical242_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:241] == CANONICAL242_HISTORICAL241_READY["modules"]
    assert len(current["modules"]) == 242
    try:
        DEPS = CANONICAL242_HISTORICAL241_READY
        legacy, historical = canonical241_historical_original_view()
    finally:
        DEPS = current
    save("canonical242-historical241-validation-scope.json",{
        "status":"EXACT_HISTORICAL241_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":241,"current_originals":242,
        "current_mandatory_binding":"canonical242-original-restoration-binding.json",
        "historical_READY":CANONICAL242_HISTORICAL241_PIN,
        "nested_historical239_scope":"canonical241-historical239-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

# Mandatory current253 validation; historical242 remains an authenticated past view.
CANONICAL253_HISTORICAL242_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c257-remaining41-current242-READY-PREPARATION_ONLY.json","blob":"c6ae4688e9568f27f3ab10d7a96c2dbd17f59259","bytes":8523791,"sha256":"de365ed99d8f455b92f5e25a966df6379b111110f590ff4f489a3074b4ded8be"}
CANONICAL253_HISTORICAL242_READY = canonical239_exact_json(CANONICAL253_HISTORICAL242_PIN, "whole authenticated historical242 READY")

def canonical253_original_binding():
    expected = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c261-remaining30-current253-original-success-overlay.json","blob":"61902f0a6529d2ab53b66434bd2c7bae0322aa10","bytes":1227809,"sha256":"9afbb61385e57e4c359fe1a48f8ba405bf07fba5a85a0d1e82b1364719bb1858"}
    overlay = canonical239_exact_json(expected, "mandatory current253 original-success and remaining30 overlay")
    assert overlay["schema"] == "P196_REMAINING30_CURRENT253_ORIGINAL_SUCCESS_V1"
    assert DEPS["current253_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current253_original_restoration"] == DEPS["current253_original_restoration"]
    pins = overlay["input_pins"]
    basis = CANONICAL253_HISTORICAL242_READY
    assert pins["READY"] == CANONICAL253_HISTORICAL242_PIN
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed41 manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed41 runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed41 source inventory")
    old_controls = canonical239_exact_json(pins["controls"], "whole executed41 controls")
    canonical239_exact_json(basis["current242_original_restoration"]["overlay"], "whole historical242 restoration overlay")
    assert old_controls["complete_sources"]["runner"].encode("utf-8") == old_runner
    assert old_inventory["targets"] == old_manifest["targets"] == overlay["complete_historical_targets"]
    assert old_inventory["complete_public_interfaces"] == overlay["complete_historical_interfaces"]
    assert len(basis["modules"]) == basis["selected_module_count"] == 242
    assert len(basis["archives"]) == 37 and len(basis["raw_intakes"]) == 26 and len(basis["reports"]) == 2
    assert basis["original_current_accepted_total"] == 331
    assert len(old_manifest["targets"]) == 41 and old_manifest["execution"]["full_explicit_audit_arguments"] == 647
    assert old_manifest["runtime"] == MANIFEST["runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"] and old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["pending_later_targets"] == MANIFEST["pending_later_targets"]
    old_files = {p["path"]:p for p in old_manifest["files"]}
    for label, filename in [("READY","dependency-carriers.json"),("runner","run_gate.py"),("registry","target-registry.json")]:
        assert all(old_files[overlay["gate_directory"]+filename][k] == pins[label][k] for k in ["blob","bytes","sha256"])
    prior_binding = canonical239_exact_json(pins["current242_binding"], "saved original current242 validation")
    prior_scope = canonical239_exact_json(pins["historical241_scope"], "saved original historical241 routing")
    preflight_receipt = canonical239_exact_json(pins["preflight"], "saved original41 preflight")
    assert prior_binding["status"] == "CURRENT242_EXACT_ORIGINAL_RESTORATION_AND_REMAINING41_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 242
    assert prior_binding["endpoints"] == 61 and prior_binding["full_explicit_inputs"] == 647
    assert prior_binding["targets"] == basis["selected_target_order"] == [t["module"] for t in old_manifest["targets"]]
    assert prior_binding["current_overlay"] == basis["current242_original_restoration"]["overlay"]
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_scope["status"] == "EXACT_HISTORICAL241_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 242
    assert prior_scope["historical_READY"] == basis["historical241_validation_interface"]["historical_READY"]
    assert preflight_receipt["status"] == "passed" and preflight_receipt["endpoint_count"] == 61
    assert preflight_receipt["targets"] == basis["selected_target_order"]
    assert preflight_receipt["source_commit"] == overlay["executed_candidate"]
    publication = canonical239_exact_json(pins["publication"], "whole failed original41 publication")
    sums = canonical239_exact_json(pins["SHA256SUMS"], "whole original archive member metadata")
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original14-part archive metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original41 custody")
    intake_authority = canonical239_exact_json(pins["intake_authority"], "exact eleven-original restoration descriptor provider")
    intake_peer = canonical239_exact_json(pins["intake_peer"], "genuine independent original-success review")
    assert intake_authority == overlay["complete_intake_authority"]
    assert intake_authority["independent_intake"] == pins["intake_peer"] == DEPS["current253_original_restoration"]["independent_review"]
    assert intake_peer["genuine_independent_review"] is True and intake_peer["reviewer"] == "/root/proof_inventory"
    assert intake_peer["check_count"] == 158 and intake_peer["all_checks_pass"] is True
    assert intake_peer["blocking_findings"] == [] and intake_peer["subject_corrections"] == []
    result = intake_peer["complete_result"]
    assert result["check_count"] == 158 and result["all_checks_pass"] is True
    assert len(result["checks"]) == 158 and all(row["pass"] is True for row in result["checks"])
    assert result["scope"] == intake_peer["scope"] == intake_authority["measured_partial_result"]
    original = intake_peer["original"]
    assert result["original"] == original
    assert original["candidate"] == overlay["executed_candidate"] and original["evidence_commit"] == overlay["evidence_commit"] and original["evidence_tree"] == overlay["evidence_tree"]
    assert original["run_id"] == 52296778450 and original["job_id"] == 161733449572 and original["attempt"] == 1
    assert intake_peer["scope"]["successful_modules"] == 11 and intake_peer["scope"]["successful_endpoints"] == 20 and intake_peer["scope"]["successful_explicit_inputs"] == 165
    assert intake_peer["scope"]["remaining_modules"] == 30 and intake_peer["scope"]["remaining_endpoints"] == 41 and intake_peer["scope"]["remaining_explicit_inputs"] == 482
    assert intake_peer["scope"]["global_acceptance"] is None and intake_peer["prior_genuine_actual_FINAL103"] == pins["previous_FINAL"]
    custody = intake_authority["original_custody"]
    assert custody["state"] == "PERMANENTLY_CLOSED1" and custody["root_acquisitions"] == 1 and custody["peer_acquisitions"] == 0
    assert all(custody[k] == original[k] for k in ["original","closure","terminal"])
    assert len(intake_authority["accepted_details"]) == 11
    assert intake_authority["accepted_details"] == result["complete_successes"]
    assert intake_authority["complete_stage_receipts"] == result["complete_stage_receipts"]
    assert intake_authority["complete_audit_logs"] == result["complete_audit_logs"]
    assert intake_peer["accepted_modules"] == [d["module"] for d in intake_authority["accepted_details"]]
    assert intake_peer["accepted_endpoint_count"] == 20 and intake_peer["accepted_explicit_input_count"] == 165 and intake_peer["restoration_descriptor_count"] == 11
    assert closure == overlay["complete_original_closure"]
    assert closure["state"] == "PERMANENTLY_CLOSED1" and closure["invocations"] == 1 and closure["reacquisition_prohibited"] is True
    assert all(closure["original"][k] == original["original"][k] for k in ["blob","bytes","sha256"])
    assert all(closure["terminal"][k] == original["terminal"][k] for k in ["blob","bytes","sha256"])
    assert publication == overlay["complete_original_publication"]
    assert publication["status"] == "EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert publication["mathematical_status"] == "incomplete_or_failed" and publication["mathematical_acceptance"] is None
    assert publication["source_commit"] == overlay["executed_candidate"]
    for name, member in [("READY","controls/dependency-carriers.json"),("manifest","controls/gate_manifest.json"),("runner","controls/run_gate.py")]:
        meta = publication["readable_files"][member]
        complete = canonical239_exact_bytes(pins[name], "complete exact original "+name+" control")
        assert all(meta[k] == pins[name][k] for k in ["bytes","sha256"])
        if meta["storage"] == "single_blob":
            assert meta["blob_sha"] == pins[name]["blob"]
        else:
            assert name == "READY" and meta["storage"] == "concatenated_chunks" and meta["blob_sha"] is None
            assert meta == intake_authority["current242_execution_pins"]["READY_published_text_chunks"]
            assert intake_authority["current242_execution_pins"]["READY"] == pins["READY"]
            text_parts = meta["parts"]
            assert len(text_parts) == 3
            offset = 0
            joined = b""
            for index, part in enumerate(text_parts):
                assert part["index"] == index and part["offset"] == offset
                part_pin = {"path":part["path"],"blob":part["blob_sha"],"bytes":part["bytes"],"sha256":part["sha256"]}
                piece = canonical239_exact_bytes(part_pin, "ordinary published READY text piece")
                joined += piece
                offset += len(piece)
            assert offset == len(complete) == meta["bytes"] and joined == complete
    assert int(publication["run_id"]) == 52296778450 and int(publication["attempt"]) == 1
    assert overlay["original_custody"]["original_acquisitions"] == 1
    assert overlay["original_custody"]["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert overlay["original_custody"]["opaque_acquisitions"] == 0
    assert overlay["evidence_commit"] == "3dab44b9addb7a53eba6d0251f3024b1798b3663"
    assert overlay["evidence_tree"] == "94467dbb552c6ba2c50eb871a1e34c9c53a2af58"
    assert overlay["executed_candidate"] == "ac0377ccdc3857014e6ed60ccecfc59b56e0e679"
    postcheck = canonical239_exact_json(pins["postcheck"], "original imports unchanged after partial failure")
    outcomes = canonical239_exact_json(pins["outcomes"], "whole original41 terminal outcomes")
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    assert outcomes["source_commit"] == overlay["executed_candidate"] and outcomes["mathematical_acceptance_present"] is False
    assert outcomes == overlay["complete_original_outcomes"]
    assert outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert all(outcomes["outcomes"][name] == "success" for name in ["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"])
    accepted_targets = old_manifest["targets"][:11]
    assert sorted(outcomes["module_acceptances"]) == sorted("acceptance-"+t["name"]+".json" for t in accepted_targets)
    checker = canonical239_exact_json(pins["checker"], "original pinned official checker")
    compiler = canonical239_exact_json(pins["compiler"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 11 and [r["module"] for r in rows] == [t["module"] for t in accepted_targets]
    assert rows == intake_authority["restoration_descriptors"]
    unbound_rows = [{k:v for k,v in row.items() if k != "restoration_authority"} for row in rows]
    assert unbound_rows == result["restoration_descriptors_without_new_authority"]
    unbound_raw = (json.dumps(unbound_rows, ensure_ascii=False, indent=2)+"\n").encode("utf-8")
    assert sha(unbound_raw) == intake_peer["checked_unbound_descriptor_array_sha256"] == result["descriptor_array_sha256"]
    assert overlay["new_archive"] == intake_authority["archive"] and overlay["new_raw_intake"] == intake_authority["raw_intake"]
    assert intake_authority["raw_intake"]["raw"] == publication
    assert intake_authority["complete_current242_binding"] == prior_binding and intake_authority["complete_preflight"] == preflight_receipt and intake_authority["complete_historical241_scope"] == prior_scope
    for index, target in enumerate(accepted_targets):
        row = rows[index]
        assert row["restoration_authority"] == pins["intake_peer"]
        assert {k:v for k,v in row.items() if k != "restoration_authority"} == result["restoration_descriptors_without_new_authority"][index]
        detail = intake_authority["accepted_details"][index]
        assert detail["target"] == target and detail["acceptance_pin"] == pins["acceptance:"+target["name"]]
        short = target["name"]
        accepted = canonical239_exact_json(pins["acceptance:"+short], "whole original individual target acceptance")
        assert accepted == overlay["complete_original_acceptances"][index] == detail["complete_acceptance"]
        assert accepted["status"] == "passed" and accepted["verification_scope"] == "TARGET_ONLY"
        assert accepted["source_commit"] == overlay["executed_candidate"] and int(accepted["run_id"]) == 52296778450 and int(accepted["attempt"]) == 1
        assert accepted["module"] == target["module"] and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and accepted["official_checker"] == checker
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        canonical239_exact_bytes(target["source"], "accepted source now restoration-only")
        canonical239_exact_bytes(target["audit"], "unchanged original full-input audit")
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["raw_provenance"]["kind"] == "partial94"
        assert row["source"]["bytes"] == target["source"]["bytes"] and row["source"]["sha256"] == target["source"]["sha256"]
        assert accepted["object"] == {k:row["object"][k] for k in ["bytes","sha256"]}
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == target["endpoints"]
        assert row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        assert row["raw_provenance"]["source_commit"] == overlay["executed_candidate"]
        assert int(row["raw_provenance"]["run_id"]) == 52296778450 and int(row["raw_provenance"]["attempt"]) == 1
        assert row["raw_provenance"]["intake_id"] == overlay["new_raw_intake"]["id"]
        for label in ["source","object"]:
            member = row[label]
            assert member["archive_id"] == overlay["new_archive"]["id"]
            assert sums[member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
        for stage_name, prefix in [("compile","compile-"),("replay","official-replay-"),("audit","imported-type-audit-")]:
            name = prefix+short
            stage = canonical239_exact_json(pins[name+".json"], "original strict stage")
            log = canonical239_exact_bytes(pins[name+".log"], "original complete stage log")
            assert stage["status"] == "passed" and stage["returncode"] == 0
            assert stage["wall_seconds_limit"] == 1200 and stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
            assert len(stage["cpu_affinity"]) == 1
            if stage_name == "replay":
                assert stage["command"][0].endswith("/lean4checker") and stage["command"][-1] == target["module"]
            else:
                assert all(arg in stage["command"] for arg in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            assert len(log) == stage["log_bytes"] and sha(log) == stage["log_sha256"]
            for suffix in [".json",".log"]:
                key = name+suffix
                assert accepted["actual_stage_receipts"][key] == sums[key]
                assert all(publication["readable_files"][key][k] == sums[key][k] == pins[key][k] for k in ["bytes","sha256"])
                assert row["raw_provenance"]["stages"][stage_name]["receipt" if suffix == ".json" else "log"] == {"archive_id":overlay["new_archive"]["id"],"member":key,**sums[key]}
        assert row["raw_provenance"]["summary"] == {"archive_id":overlay["new_archive"]["id"],"member":"acceptance-"+short+".json",**sums["acceptance-"+short+".json"]}
        for key, filename in [("runtime","official-checker-identity.json"),("compiler_runtime","runtime-identity.json"),("postcheck","import-postcheck.json")]:
            assert row["raw_provenance"][key] == {"archive_id":overlay["new_archive"]["id"],"member":filename,**sums[filename]}
        audit_member = row["raw_provenance"]["audit_source"]
        assert audit_member["archive_id"] == overlay["new_archive"]["id"]
        assert sums[audit_member["member"]] == {k:audit_member[k] for k in ["bytes","sha256"]}
        assert all(audit_member[k] == target["audit"][k] for k in ["bytes","sha256"])
        assert row["raw_provenance"]["audit_kind"] == "IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original full-input axiom output").decode("utf-8")
        assert audit_axioms(audit_log, target["endpoints"]) == accepted["observed_axioms"]
        assert target["module"] not in TARGETS
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert intake["path"] == pins["publication"]["path"] and all(intake[k] == pins["publication"][k] for k in ["blob","bytes","sha256"])
    assert archive["bytes"] == publication["archive"]["bytes"] == parts["bytes"] == 55112255
    assert archive["sha256"] == publication["archive"]["sha256"] == parts["sha256"] == "433c17c5d86f8ddb09e488ea72a492cad8b000b5206a9a85198fcde2ea1c277b"
    assert len(archive["parts"]) == 14 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert all(all(a[k] == p[k] for k in ["path","bytes","sha256","index","offset"]) and a["blob"] == p["blob_sha"] for a,p in zip(archive["parts"],publication["archive"]["parts"]))
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"]
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 253
    assert len(DEPS["archives"]) == 38 and len(DEPS["raw_intakes"]) == 27 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree","current239_original_restoration","historical232_validation_interface","canonical239_report_routing","external_original_canonical_extension","current241_original_restoration","historical239_validation_interface","current242_original_restoration","historical241_validation_interface"]:
        assert DEPS[key] == basis[key], key
    assert DEPS["original_current_accepted_total"] == 331
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] += 11
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] += 11
    global_overlay["combined_whole_contexts"] += 1
    assert DEPS["global_native_success_overlay"] == global_overlay
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    historical_targets = json.loads(json.dumps(old_manifest["targets"][11:]))
    assert historical_targets[0]["source"] == overlay["measured_repair"]["before_source"]
    historical_targets[0]["source"] = overlay["measured_repair"]["after_source"]
    assert targets == historical_targets and len(targets) == 30
    assert interfaces == old_inventory["complete_public_interfaces"][20:] and len(interfaces) == 41
    assert sum(p["explicit_inputs"] for p in interfaces) == 482
    repair_record = canonical239_exact_json(overlay["measured_repair"]["contract"], "complete measured R2 scalar-mode repair")
    repair_peer = canonical239_exact_json(overlay["measured_repair"]["independent_review"], "genuine independent measured R2 source review")
    old_source = old_inventory["complete_fresh_source_records"][11]["complete_source"]
    new_source = canonical239_exact_bytes(targets[0]["source"], "exact selected measured repair").decode("utf-8")
    assert repair_record["complete_baseline_source"] == old_source and repair_record["complete_selected_source"] == new_source
    conservation = repair_record["source_context_conservation"]
    assert conservation["complete_baseline"] == old_source and conservation["complete_selected"] == new_source
    assert len(conservation["operations"]) == 2 and len(conservation["inverse"]) == 2
    assert all(ord(ch) <= 65535 for ch in old_source+new_source)
    forward = old_source
    for op in conservation["operations"]:
        assert op["index_unit"] == "UTF16_CODE_UNITS"
        index = op["index"]
        assert forward[index:index+len(op["before"])] == op["before"]
        forward = forward[:index]+op["after"]+forward[index+len(op["before"]):]
    assert forward == new_source
    inverse = new_source
    for op in conservation["inverse"]:
        assert op["index_unit"] == "UTF16_CODE_UNITS"
        index = op["index"]
        assert inverse[index:index+len(op["before"])] == op["before"]
        inverse = inverse[:index]+op["after"]+inverse[index+len(op["before"]):]
    assert inverse == old_source
    assert repair_record["unchanged_audit"] == targets[0]["audit"]
    assert repair_record["complete_audit"] == old_inventory["complete_fresh_source_records"][11]["complete_audit"]
    assert conservation["resource_options_changed"] is False
    assert repair_peer["genuine_independent_review"] is True and repair_peer["reviewer"] == "verification_route"
    assert repair_peer["check_count"] == 60 and repair_peer["all_checks_pass"] is True and repair_peer["findings"] == []
    assert repair_peer["subject_corrections"] == [] and repair_peer["subject"] == overlay["measured_repair"]["contract"]
    assert repair_peer["selected_source"] == targets[0]["source"] and repair_peer["unchanged_audit"] == targets[0]["audit"]
    assert repair_peer["complete_execution"]["check_count"] == 60 and repair_peer["complete_execution"]["all_checks_pass"] is True
    assert len(repair_peer["complete_execution"]["checks"]) == 60 and all(c["pass"] is True for c in repair_peer["complete_execution"]["checks"])
    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == 30
    assert sum(len(r["endpoints"]) for r in targets) == 41
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 482
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current30 source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == 30
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"]+" exact selected source")
        audit = canonical239_exact_bytes(target["audit"], target["module"]+" exact selected audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] and p["source_audit_type_equal_after_exact_owning_qualification"] for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":30,"endpoints":41,"explicit_inputs":482,"full_argument_counts":basis["fresh_scope"]["full_argument_counts"][11:],"imported_audit_processes":30,"visibility_only_helpers":0}
    limits = dict(basis["resource_limits"])
    limits.update(native_targets=30,official_target_replays=30,explicit_imported_type_examples=41,accepted_dependency_modules=253,selected_dependency_modules=253,full_explicit_audit_arguments=482,fresh_target_imported_audit_processes=30)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 253
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == 283 and set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 283 and graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == 285 and graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges)+1
    counts = dict(basis["actual_current_kind_counts"])
    counts["RAW_OFFICIAL_CHECKER_RECEIPTS"] += 11
    assert DEPS["actual_current_kind_counts"] == counts
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert available["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert available["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert available["active_R94_rows"] == 85
    assert available["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert available["available_row_count"] == 130 and available["available_whole_context_count"] == 47
    assert available["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert available["archival_only_R94_rows"] == 45
    historical = DEPS["historical242_validation_interface"]
    assert historical["current_global_state"] is False and historical["historical_READY"] == CANONICAL253_HISTORICAL242_PIN
    assert historical["historical_originals"] == 242 and historical["current_originals"] == 253
    save("canonical253-original-restoration-binding.json",{
        "status":"CURRENT253_EXACT_ORIGINAL_RESTORATION_AND_REMAINING30_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":253,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "targets":TARGETS,"endpoints":41,"full_explicit_inputs":482,
        "current_overlay":expected,"historical_validation":overlay["historical_validation"],
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical253_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:242] == CANONICAL253_HISTORICAL242_READY["modules"]
    assert len(current["modules"]) == 253
    try:
        DEPS = CANONICAL253_HISTORICAL242_READY
        legacy, historical = canonical242_historical_original_view()
    finally:
        DEPS = current
    save("canonical253-historical242-validation-scope.json",{
        "status":"EXACT_HISTORICAL242_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":242,"current_originals":253,
        "current_mandatory_binding":"canonical253-original-restoration-binding.json",
        "historical_READY":CANONICAL253_HISTORICAL242_PIN,
        "nested_historical241_scope":"canonical242-historical241-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

# Mandatory current274 validation; historical253 remains an authenticated past view.
CANONICAL274_HISTORICAL253_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c261-remaining30-current253-READY-PREPARATION_ONLY.json","blob":"0c29a51fad76edb8ec48676cb52830db1f73710e","bytes":9225087,"sha256":"e8b7cdf856317d80969acc12ba3c4e009f7a3bd814615b793bbcdacf36e2993b"}
CANONICAL274_HISTORICAL253_READY = canonical239_exact_json(CANONICAL274_HISTORICAL253_PIN, "whole authenticated historical253 READY")

def canonical274_original_binding():
    expected = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c267-remaining9-current274-original-success-overlay.json","blob":"ba48cedc32e66d12da9a08f8d9328f2b8bce185a","bytes":1851673,"sha256":"c5897933da4d94bc868f786659e406a9349450d16e947c156f8f1b20c27ef02d"}
    overlay = canonical239_exact_json(expected, "mandatory current274 original-success and remaining9 overlay")
    assert overlay["schema"] == "P196_REMAINING9_CURRENT274_ORIGINAL_SUCCESS_V1"
    assert DEPS["current274_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current274_original_restoration"] == DEPS["current274_original_restoration"]
    pins = overlay["input_pins"]
    basis = CANONICAL274_HISTORICAL253_READY
    assert pins["READY"] == CANONICAL274_HISTORICAL253_PIN
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed30 manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed30 runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed30 source inventory")
    old_controls = canonical239_exact_json(pins["controls"], "whole executed30 controls")
    canonical239_exact_json(basis["current253_original_restoration"]["overlay"], "whole historical253 restoration overlay")
    assert old_controls["complete_sources"]["runner"].encode("utf-8") == old_runner
    assert old_inventory["targets"] == old_manifest["targets"] == overlay["complete_historical_targets"]
    assert old_inventory["complete_public_interfaces"] == overlay["complete_historical_interfaces"]
    assert len(basis["modules"]) == basis["selected_module_count"] == 253
    assert len(basis["archives"]) == 38 and len(basis["raw_intakes"]) == 27 and len(basis["reports"]) == 2
    assert basis["original_current_accepted_total"] == 331
    assert len(old_manifest["targets"]) == 30 and old_manifest["execution"]["full_explicit_audit_arguments"] == 482
    assert old_manifest["runtime"] == MANIFEST["runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"] and old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["pending_later_targets"] == MANIFEST["pending_later_targets"]
    old_files = {p["path"]:p for p in old_manifest["files"]}
    for label, filename in [("READY","dependency-carriers.json"),("runner","run_gate.py"),("registry","target-registry.json")]:
        assert all(old_files[overlay["gate_directory"]+filename][k] == pins[label][k] for k in ["blob","bytes","sha256"])
    prior_binding = canonical239_exact_json(pins["current253_binding"], "saved original current253 validation")
    prior_scope = canonical239_exact_json(pins["historical242_scope"], "saved original historical242 routing")
    preflight_receipt = canonical239_exact_json(pins["preflight"], "saved original30 preflight")
    assert prior_binding["status"] == "CURRENT253_EXACT_ORIGINAL_RESTORATION_AND_REMAINING30_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 253
    assert prior_binding["endpoints"] == 41 and prior_binding["full_explicit_inputs"] == 482
    assert prior_binding["targets"] == basis["selected_target_order"] == [t["module"] for t in old_manifest["targets"]]
    assert prior_binding["current_overlay"] == basis["current253_original_restoration"]["overlay"]
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_scope["status"] == "EXACT_HISTORICAL242_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 253
    assert prior_scope["historical_READY"] == basis["historical242_validation_interface"]["historical_READY"]
    assert preflight_receipt["status"] == "passed" and preflight_receipt["endpoint_count"] == 41
    assert preflight_receipt["targets"] == basis["selected_target_order"]
    assert preflight_receipt["source_commit"] == overlay["executed_candidate"]
    publication = canonical239_exact_json(pins["publication"], "whole failed original30 publication")
    sums = canonical239_exact_json(pins["SHA256SUMS"], "whole original archive member metadata")
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original15-part archive metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original30 custody")
    intake_authority = canonical239_exact_json(pins["intake_authority"], "exact twenty-one-original restoration descriptor provider")
    intake_peer = canonical239_exact_json(pins["intake_peer"], "genuine independent original-success review")
    assert intake_authority == overlay["complete_intake_authority"]
    measured_remaining = canonical239_exact_json(pins["remaining_inventory"], "whole independently measured unaccepted nine-module suffix")
    assert intake_authority["remaining_inventory_pin"] == pins["remaining_inventory"]
    assert intake_authority["remaining_inventory"] == measured_remaining
    assert measured_remaining["source_inventory"] == pins["inventory"] and measured_remaining["independent_intake"] == pins["intake_peer"]
    assert measured_remaining["executed_candidate"] == overlay["executed_candidate"] and measured_remaining["evidence_commit"] == overlay["evidence_commit"]
    assert measured_remaining["scope"] == {"modules":9,"endpoints":12,"explicit_inputs":166}
    assert measured_remaining["targets"] == old_manifest["targets"][21:]
    assert measured_remaining["complete_fresh_source_records"] == old_inventory["complete_fresh_source_records"][21:]
    assert measured_remaining["complete_public_interfaces"] == old_inventory["complete_public_interfaces"][29:]
    assert measured_remaining["source_authorities"] == old_inventory["source_authorities"][21:]
    assert measured_remaining["source_body_changes"] == 0 and measured_remaining["repair_selected"] is False
    assert measured_remaining["new_native_acceptance"] is False and measured_remaining["registry_mutation"] is False
    assert intake_authority["independent_intake"] == pins["intake_peer"] == DEPS["current274_original_restoration"]["independent_review"]
    assert intake_peer["genuine_independent_review"] is True and intake_peer["reviewer"] == "/root/proof_inventory"
    assert intake_peer["check_count"] == 285 and intake_peer["all_checks_pass"] is True
    assert intake_peer["blocking_findings"] == [] and intake_peer["subject_corrections"] == []
    result = intake_peer["complete_result"]
    assert result["check_count"] == 285 and result["all_checks_pass"] is True
    assert len(result["checks"]) == 285 and all(row["pass"] is True for row in result["checks"])
    assert result["scope"] == intake_peer["scope"] == intake_authority["measured_partial_result"]
    original = intake_peer["original"]
    assert result["original"] == original
    assert original["candidate"] == overlay["executed_candidate"] and original["evidence_commit"] == overlay["evidence_commit"] and original["evidence_tree"] == overlay["evidence_tree"]
    assert original["run_id"] == 52317437806 and original["job_id"] == 161803246038 and original["attempt"] == 1
    assert intake_peer["scope"]["successful_modules"] == 21 and intake_peer["scope"]["successful_endpoints"] == 29 and intake_peer["scope"]["successful_explicit_inputs"] == 316
    assert intake_peer["scope"]["remaining_modules"] == 9 and intake_peer["scope"]["remaining_endpoints"] == 12 and intake_peer["scope"]["remaining_explicit_inputs"] == 166
    assert intake_peer["scope"]["global_acceptance"] is None and intake_peer["prior_genuine_actual_FINAL97"] == pins["previous_FINAL"]
    custody = intake_authority["original_custody"]
    assert custody["state"] == "PERMANENTLY_CLOSED1" and custody["root_acquisitions"] == 1 and custody["peer_acquisitions"] == 0
    assert all(custody[k] == original[k] for k in ["original","closure","terminal"])
    assert len(intake_authority["accepted_details"]) == 21
    assert intake_authority["accepted_details"] == result["complete_successes"]
    assert intake_authority["complete_stage_receipts"] == result["complete_stage_receipts"]
    assert intake_authority["complete_audit_logs"] == result["complete_audit_logs"]
    assert intake_peer["accepted_modules"] == [d["module"] for d in intake_authority["accepted_details"]]
    assert intake_peer["accepted_endpoint_count"] == 29 and intake_peer["accepted_explicit_input_count"] == 316 and intake_peer["restoration_descriptor_count"] == 21
    assert closure == overlay["complete_original_closure"]
    assert closure["schema"] == "P196_R94_NATIVE30_ORIGINAL_CLOSURE_V1"
    assert closure["state"] == "CLOSED1_FULL_ORIGINAL_SAVED" and closure["invocations"] == 1
    assert closure["reacquisition_permitted"] is False and closure["all_historical_originals"] == "PERMANENTLY_CLOSED1"
    assert closure["candidate"] == overlay["executed_candidate"] and closure["run_id"] == 52317437806
    assert closure["job_id"] == 161803246038 and closure["run_attempt"] == 1
    assert closure["original"] == original["original"] and pins["closure"] == original["closure"]
    assert pins["terminal"] == original["terminal"]
    terminal = canonical239_exact_json(pins["terminal"], "whole saved terminal identity before single original acquisition")
    assert terminal["candidate"] == overlay["executed_candidate"]
    assert terminal["run_id"] == 52317437806 and terminal["job_id"] == 161803246038 and terminal["run_attempt"] == 1
    assert terminal["run"]["status"] == "completed" and terminal["run"]["conclusion"] == "failure"
    assert publication == overlay["complete_original_publication"]
    assert publication["status"] == "EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert publication["mathematical_status"] == "incomplete_or_failed" and publication["mathematical_acceptance"] is None
    assert publication["source_commit"] == overlay["executed_candidate"]
    for name, member in [("READY","controls/dependency-carriers.json"),("manifest","controls/gate_manifest.json"),("runner","controls/run_gate.py")]:
        meta = publication["readable_files"][member]
        complete = canonical239_exact_bytes(pins[name], "complete exact original "+name+" control")
        assert all(meta[k] == pins[name][k] for k in ["bytes","sha256"])
        if meta["storage"] == "single_blob":
            assert meta["blob_sha"] == pins[name]["blob"]
        else:
            assert name == "READY" and meta["storage"] == "concatenated_chunks" and meta["blob_sha"] is None
            assert meta == intake_authority["current253_execution_pins"]["READY_published_text_chunks"]
            assert intake_authority["current253_execution_pins"]["READY"] == pins["READY"]
            text_parts = meta["parts"]
            assert len(text_parts) == 3
            offset = 0
            joined = b""
            for index, part in enumerate(text_parts):
                assert part["index"] == index and part["offset"] == offset
                part_pin = {"path":part["path"],"blob":part["blob_sha"],"bytes":part["bytes"],"sha256":part["sha256"]}
                piece = canonical239_exact_bytes(part_pin, "ordinary published READY text piece")
                joined += piece
                offset += len(piece)
            assert offset == len(complete) == meta["bytes"] and joined == complete
    assert int(publication["run_id"]) == 52317437806 and int(publication["attempt"]) == 1
    assert overlay["original_custody"]["original_acquisitions"] == 1
    assert overlay["original_custody"]["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert overlay["original_custody"]["opaque_acquisitions"] == 0
    assert overlay["evidence_commit"] == "f74ca8ef031a66b57ff13a288c4c9fc61d97099e"
    assert overlay["evidence_tree"] == "2cbc0650812cf86b7b79a4b999d7ea0c8b057b31"
    assert overlay["executed_candidate"] == "d807a2861af4211521131a6d9a4909805dd137e8"
    postcheck = canonical239_exact_json(pins["postcheck"], "original imports unchanged after partial failure")
    outcomes = canonical239_exact_json(pins["outcomes"], "whole original30 terminal outcomes")
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    assert outcomes["source_commit"] == overlay["executed_candidate"] and outcomes["mathematical_acceptance_present"] is False
    assert outcomes == overlay["complete_original_outcomes"]
    assert outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert all(outcomes["outcomes"][name] == "success" for name in ["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"])
    accepted_targets = old_manifest["targets"][:21]
    assert sorted(outcomes["module_acceptances"]) == sorted("acceptance-"+t["name"]+".json" for t in accepted_targets)
    checker = canonical239_exact_json(pins["checker"], "original pinned official checker")
    compiler = canonical239_exact_json(pins["compiler"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 21 and [r["module"] for r in rows] == [t["module"] for t in accepted_targets]
    assert rows == intake_authority["restoration_descriptors"]
    unbound_rows = [{k:v for k,v in row.items() if k != "restoration_authority"} for row in rows]
    assert unbound_rows == result["restoration_descriptors_without_new_authority"]
    unbound_raw = (json.dumps(unbound_rows, ensure_ascii=False, indent=2)+"\n").encode("utf-8")
    assert sha(unbound_raw) == intake_peer["checked_unbound_descriptor_array_sha256"] == result["descriptor_array_sha256"]
    assert overlay["new_archive"] == intake_authority["archive"] and overlay["new_raw_intake"] == intake_authority["raw_intake"]
    assert intake_authority["raw_intake"]["raw"] == publication
    assert intake_authority["complete_current253_binding"] == prior_binding and intake_authority["complete_preflight"] == preflight_receipt and intake_authority["complete_historical242_scope"] == prior_scope
    for index, target in enumerate(accepted_targets):
        row = rows[index]
        assert row["restoration_authority"] == pins["intake_peer"]
        assert {k:v for k,v in row.items() if k != "restoration_authority"} == result["restoration_descriptors_without_new_authority"][index]
        detail = intake_authority["accepted_details"][index]
        assert detail["target"] == target and detail["acceptance_pin"] == pins["acceptance:"+target["name"]]
        short = target["name"]
        accepted = canonical239_exact_json(pins["acceptance:"+short], "whole original individual target acceptance")
        assert accepted == overlay["complete_original_acceptances"][index] == detail["complete_acceptance"]
        assert accepted["status"] == "passed" and accepted["verification_scope"] == "TARGET_ONLY"
        assert accepted["source_commit"] == overlay["executed_candidate"] and int(accepted["run_id"]) == 52317437806 and int(accepted["attempt"]) == 1
        assert accepted["module"] == target["module"] and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and accepted["official_checker"] == checker
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        canonical239_exact_bytes(target["source"], "accepted source now restoration-only")
        canonical239_exact_bytes(target["audit"], "unchanged original full-input audit")
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["raw_provenance"]["kind"] == "partial94"
        assert row["source"]["bytes"] == target["source"]["bytes"] and row["source"]["sha256"] == target["source"]["sha256"]
        assert accepted["object"] == {k:row["object"][k] for k in ["bytes","sha256"]}
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == target["endpoints"]
        assert row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        assert row["raw_provenance"]["source_commit"] == overlay["executed_candidate"]
        assert int(row["raw_provenance"]["run_id"]) == 52317437806 and int(row["raw_provenance"]["attempt"]) == 1
        assert row["raw_provenance"]["intake_id"] == overlay["new_raw_intake"]["id"]
        for label in ["source","object"]:
            member = row[label]
            assert member["archive_id"] == overlay["new_archive"]["id"]
            assert sums[member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
        for stage_name, prefix in [("compile","compile-"),("replay","official-replay-"),("audit","imported-type-audit-")]:
            name = prefix+short
            stage = canonical239_exact_json(pins[name+".json"], "original strict stage")
            log = canonical239_exact_bytes(pins[name+".log"], "original complete stage log")
            assert stage["status"] == "passed" and stage["returncode"] == 0
            assert stage["wall_seconds_limit"] == 1200 and stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
            assert len(stage["cpu_affinity"]) == 1
            if stage_name == "replay":
                assert stage["command"][0].endswith("/lean4checker") and stage["command"][-1] == target["module"]
            else:
                assert all(arg in stage["command"] for arg in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            assert len(log) == stage["log_bytes"] and sha(log) == stage["log_sha256"]
            for suffix in [".json",".log"]:
                key = name+suffix
                assert accepted["actual_stage_receipts"][key] == sums[key]
                assert all(publication["readable_files"][key][k] == sums[key][k] == pins[key][k] for k in ["bytes","sha256"])
                assert row["raw_provenance"]["stages"][stage_name]["receipt" if suffix == ".json" else "log"] == {"archive_id":overlay["new_archive"]["id"],"member":key,**sums[key]}
        assert row["raw_provenance"]["summary"] == {"archive_id":overlay["new_archive"]["id"],"member":"acceptance-"+short+".json",**sums["acceptance-"+short+".json"]}
        for key, filename in [("runtime","official-checker-identity.json"),("compiler_runtime","runtime-identity.json"),("postcheck","import-postcheck.json")]:
            assert row["raw_provenance"][key] == {"archive_id":overlay["new_archive"]["id"],"member":filename,**sums[filename]}
        audit_member = row["raw_provenance"]["audit_source"]
        assert audit_member["archive_id"] == overlay["new_archive"]["id"]
        assert sums[audit_member["member"]] == {k:audit_member[k] for k in ["bytes","sha256"]}
        assert all(audit_member[k] == target["audit"][k] for k in ["bytes","sha256"])
        assert row["raw_provenance"]["audit_kind"] == "IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original full-input axiom output").decode("utf-8")
        assert audit_axioms(audit_log, target["endpoints"]) == accepted["observed_axioms"]
        assert target["module"] not in TARGETS
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert intake["path"] == pins["publication"]["path"] and all(intake[k] == pins["publication"][k] for k in ["blob","bytes","sha256"])
    assert archive["bytes"] == publication["archive"]["bytes"] == parts["bytes"] == 60507877
    assert archive["sha256"] == publication["archive"]["sha256"] == parts["sha256"] == "e4cbc020a42305b572594615eb95834bb2629a4c1730906e4847af922a714cb1"
    assert len(archive["parts"]) == 15 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert all(all(a[k] == p[k] for k in ["path","bytes","sha256","index","offset"]) and a["blob"] == p["blob_sha"] for a,p in zip(archive["parts"],publication["archive"]["parts"]))
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"]
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 274
    assert len(DEPS["archives"]) == 39 and len(DEPS["raw_intakes"]) == 28 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree","current239_original_restoration","historical232_validation_interface","canonical239_report_routing","external_original_canonical_extension","current241_original_restoration","historical239_validation_interface","current242_original_restoration","historical241_validation_interface","current253_original_restoration","historical242_validation_interface"]:
        assert DEPS[key] == basis[key], key
    assert DEPS["original_current_accepted_total"] == 331
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] += 21
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] += 21
    global_overlay["combined_whole_contexts"] += 1
    assert DEPS["global_native_success_overlay"] == global_overlay
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    historical_targets = json.loads(json.dumps(old_manifest["targets"][21:]))
    assert historical_targets[0]["source"] == overlay["measured_repair"]["before_source"]
    historical_targets[0]["source"] = overlay["measured_repair"]["after_source"]
    assert targets == historical_targets and len(targets) == 9
    assert interfaces == old_inventory["complete_public_interfaces"][29:] and len(interfaces) == 12
    assert sum(p["explicit_inputs"] for p in interfaces) == 166
    repair_record = canonical239_exact_json(overlay["measured_repair"]["contract"], "complete measured two-private-binder repair")
    repair_peer = canonical239_exact_json(overlay["measured_repair"]["independent_review"], "genuine root measured source review")
    old_source = old_inventory["complete_fresh_source_records"][21]["complete_source"]
    new_source = canonical239_exact_bytes(targets[0]["source"], "exact selected measured repair").decode("utf-8")
    conservation = repair_record["complete_conservation"]
    assert repair_record["complete_source"] == new_source
    assert conservation["complete_historical_source"] == old_source and conservation["complete_selected_source"] == new_source
    assert len(conservation["measured_operations"]) == len(conservation["complete_inverse"]) == 2
    assert [(op["before"],op["after"]) for op in conservation["measured_operations"]] == [("bound","_bound"),("high","_high")]
    assert conservation["source_byte_delta"] == 2 and len(new_source.encode("utf-8")) == len(old_source.encode("utf-8"))+2
    assert all(ord(ch) <= 65535 for ch in old_source+new_source)
    forward = old_source
    for op in conservation["measured_operations"]:
        index = op["new_offset_utf16"]
        assert forward[index:index+len(op["before"])] == op["before"]
        forward = forward[:index]+op["after"]+forward[index+len(op["before"]):]
    assert forward == new_source
    inverse = new_source
    for op in conservation["complete_inverse"]:
        index = op["old_offset_utf16"]
        assert inverse[index:index+len(op["before"])] == op["before"]
        inverse = inverse[:index]+op["after"]+inverse[index+len(op["before"]):]
    assert inverse == old_source
    assert repair_record["source"] == targets[0]["source"]
    assert repair_record["audit"] == conservation["audit"] == targets[0]["audit"]
    assert repair_record["complete_audit"] == old_inventory["complete_fresh_source_records"][21]["complete_audit"]
    assert conservation["preserved_options"] == ["set_option autoImplicit false","set_option Elab.async false"]
    assert repair_peer["genuine_independent_review"] is True and repair_peer["reviewer"] == "/root"
    assert repair_peer["check_count"] == 42 and repair_peer["all_checks_pass"] is True
    assert repair_peer["blocking_findings"] == [] and repair_peer["subject_corrections"] == []
    assert repair_peer["subject"] == overlay["measured_repair"]["contract"]
    assert repair_peer["source"] == targets[0]["source"] and repair_peer["audit"] == targets[0]["audit"]
    assert repair_peer["complete_source"] == new_source and repair_peer["complete_audit"] == repair_record["complete_audit"]
    assert repair_peer["complete_execution"]["check_count"] == 42 and repair_peer["complete_execution"]["all_checks_pass"] is True
    assert len(repair_peer["complete_execution"]["checks"]) == 42 and all(c["pass"] is True for c in repair_peer["complete_execution"]["checks"])
    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == 9
    assert sum(len(r["endpoints"]) for r in targets) == 12
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 166
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current9 source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == 9
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"]+" exact selected source")
        audit = canonical239_exact_bytes(target["audit"], target["module"]+" exact selected audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] and p["source_audit_type_equal_after_exact_owning_qualification"] for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":9,"endpoints":12,"explicit_inputs":166,"full_argument_counts":basis["fresh_scope"]["full_argument_counts"][21:],"imported_audit_processes":9,"visibility_only_helpers":0}
    limits = dict(basis["resource_limits"])
    limits.update(native_targets=9,official_target_replays=9,explicit_imported_type_examples=12,accepted_dependency_modules=274,selected_dependency_modules=274,full_explicit_audit_arguments=166,fresh_target_imported_audit_processes=9)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 274
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == 283 and set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 283 and graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == 285 and graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges)+1
    counts = dict(basis["actual_current_kind_counts"])
    counts["RAW_OFFICIAL_CHECKER_RECEIPTS"] += 21
    assert DEPS["actual_current_kind_counts"] == counts
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert available["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert available["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert available["active_R94_rows"] == 106
    assert available["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert available["available_row_count"] == 151 and available["available_whole_context_count"] == 48
    assert available["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert available["archival_only_R94_rows"] == 45
    historical = DEPS["historical253_validation_interface"]
    assert historical["current_global_state"] is False and historical["historical_READY"] == CANONICAL274_HISTORICAL253_PIN
    assert historical["historical_originals"] == 253 and historical["current_originals"] == 274
    save("canonical274-original-restoration-binding.json",{
        "status":"CURRENT274_EXACT_ORIGINAL_RESTORATION_AND_REMAINING9_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":274,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "targets":TARGETS,"endpoints":12,"full_explicit_inputs":166,
        "current_overlay":expected,"historical_validation":overlay["historical_validation"],
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical274_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:253] == CANONICAL274_HISTORICAL253_READY["modules"]
    assert len(current["modules"]) == 274
    try:
        DEPS = CANONICAL274_HISTORICAL253_READY
        legacy, historical = canonical253_historical_original_view()
    finally:
        DEPS = current
    save("canonical274-historical253-validation-scope.json",{
        "status":"EXACT_HISTORICAL253_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":253,"current_originals":274,
        "current_mandatory_binding":"canonical274-original-restoration-binding.json",
        "historical_READY":CANONICAL274_HISTORICAL253_PIN,
        "nested_historical242_scope":"canonical253-historical242-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

# Mandatory current277 validation; historical274 remains an authenticated past view.
CANONICAL277_HISTORICAL274_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c267-remaining9-current274-READY-PREPARATION_ONLY.json","blob":"214bcfceb9a2ed429f07694b3f0e19391838c9cf","bytes":10164280,"sha256":"3001c7f3dfd9eb455349e29423502acfb68b17c795798a4d0dc3e965d426e924"}
CANONICAL277_HISTORICAL274_READY = canonical239_exact_json(CANONICAL277_HISTORICAL274_PIN, "whole authenticated historical274 READY")

def canonical277_original_binding():
    expected = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c273-remaining6-current277-original-success-overlay.json","blob":"ccfc87844dbea1e5fa446546b577d5ee13ea0146","bytes":603756,"sha256":"ec27d3c4c6737602546919f9db4e039c9401dc5bd031db3c0679a849a82c2a1b"}
    overlay = canonical239_exact_json(expected, "mandatory current277 original-success and remaining6 overlay")
    assert overlay["schema"] == "P196_REMAINING6_CURRENT277_ORIGINAL_SUCCESS_V1"
    assert DEPS["current277_original_restoration"]["overlay"] == expected
    assert MANIFEST["provenance"]["current277_original_restoration"] == DEPS["current277_original_restoration"]
    pins = overlay["input_pins"]
    basis = CANONICAL277_HISTORICAL274_READY
    assert pins["READY"] == CANONICAL277_HISTORICAL274_PIN
    old_manifest = canonical239_exact_json(pins["manifest"], "whole executed9 R1 manifest")
    old_runner = canonical239_exact_bytes(pins["runner"], "whole executed9 R1 runner")
    old_inventory = canonical239_exact_json(pins["inventory"], "whole executed9 source inventory")
    old_controls = canonical239_exact_json(pins["controls"], "whole executed9 R1 controls")
    canonical239_exact_json(basis["current274_original_restoration"]["overlay"], "whole historical274 restoration overlay")
    assert old_controls["complete_sources"]["runner"].encode("utf-8") == old_runner
    assert basis["current_source_control_fragments"] == pins["historical_controls"]
    assert old_controls["transport_basis"]["previous_controls"] == pins["historical_controls"]
    transport = overlay["transport_preservation"]
    assert transport["complete_overlay"] == old_controls["transport_overlay"]
    assert transport["helper"] == pins["transport_helper"] == old_controls["selected"]["legacy_r1_transport"]
    assert transport["fixture"] == pins["transport_fixture"] and transport["adapter"] == pins["legacy_adapter"]
    for name in ["transport_helper","transport_fixture","legacy_adapter"]:
        canonical239_exact_bytes(pins[name], "literal successful R1 "+name)
    assert transport["historical_READY_control_pointer_literal"] == basis["current_source_control_fragments"]
    assert MANIFEST["provenance"]["previous_executed_provenance"] == old_manifest["provenance"]
    for key in ["legacy_r1_git_blob_transport","legacy_r1_transport_preparation","independent_transport","immediate_previous_attempt","offline_transport_fixture","transport_retry_assembly"]:
        assert MANIFEST["provenance"][key] == old_manifest["provenance"][key]
    assert MANIFEST["provenance"]["legacy_r1_git_blob_transport"] == transport["complete_overlay"]
    assert MANIFEST["provenance"]["offline_transport_fixture"]["source"] == pins["transport_fixture"]
    assert MANIFEST["provenance"]["offline_transport_fixture"]["helper"] == pins["transport_helper"]





    assert old_inventory["targets"] == old_manifest["targets"] == overlay["complete_historical_targets"]
    assert old_inventory["complete_public_interfaces"] == overlay["complete_historical_interfaces"]
    assert len(basis["modules"]) == basis["selected_module_count"] == 274
    assert len(basis["archives"]) == 39 and len(basis["raw_intakes"]) == 28 and len(basis["reports"]) == 2
    assert basis["original_current_accepted_total"] == 331
    assert len(old_manifest["targets"]) == 9 and old_manifest["execution"]["full_explicit_audit_arguments"] == 166
    assert old_manifest["runtime"] == MANIFEST["runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"] and old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["pending_later_targets"] == MANIFEST["pending_later_targets"]
    old_files = {p["path"]:p for p in old_manifest["files"]}
    for label, filename in [("READY","dependency-carriers.json"),("runner","run_gate.py"),("registry","target-registry.json")]:
        assert all(old_files[overlay["gate_directory"]+filename][k] == pins[label][k] for k in ["blob","bytes","sha256"])
    prior_binding = canonical239_exact_json(pins["current274_binding"], "saved original current274 validation")
    prior_scope = canonical239_exact_json(pins["historical253_scope"], "saved original historical253 routing")
    preflight_receipt = canonical239_exact_json(pins["preflight"], "saved original9 preflight")
    assert prior_binding["status"] == "CURRENT274_EXACT_ORIGINAL_RESTORATION_AND_REMAINING9_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 274
    assert prior_binding["endpoints"] == 12 and prior_binding["full_explicit_inputs"] == 166
    assert prior_binding["targets"] == basis["selected_target_order"] == [t["module"] for t in old_manifest["targets"]]
    assert prior_binding["current_overlay"] == basis["current274_original_restoration"]["overlay"]
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_scope["status"] == "EXACT_HISTORICAL253_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 274
    assert prior_scope["historical_READY"] == basis["historical253_validation_interface"]["historical_READY"]
    assert preflight_receipt["status"] == "passed" and preflight_receipt["endpoint_count"] == 12
    assert preflight_receipt["targets"] == basis["selected_target_order"]
    assert preflight_receipt["source_commit"] == overlay["executed_candidate"]
    publication = canonical239_exact_json(pins["publication"], "whole failed original9 publication")
    sums = canonical239_exact_json(pins["SHA256SUMS"], "whole original archive member metadata")
    parts = canonical239_exact_json(pins["parts_manifest"], "whole original16-part archive metadata")
    closure = canonical239_exact_json(pins["closure"], "permanently closed original9 custody")
    intake_authority = canonical239_exact_json(pins["intake_authority"], "exact three-original restoration descriptor provider")
    intake_peer = canonical239_exact_json(pins["intake_peer"], "genuine independent original-success review")
    assert intake_authority == overlay["complete_intake_authority"]
    measured_remaining = canonical239_exact_json(pins["remaining_inventory"], "whole measured six-module unaccepted suffix")
    assert intake_authority["remaining_inventory_pin"] == pins["remaining_inventory"]
    assert intake_authority["remaining_inventory"] == measured_remaining
    assert measured_remaining["source_candidate"] == overlay["executed_candidate"] and measured_remaining["evidence_commit"] == overlay["evidence_commit"]
    assert measured_remaining["scope"] == {"modules":6,"endpoints":9,"explicit_inputs":113,"restored_originals_after_review":277,"registered_pool":331}
    assert measured_remaining["whole9_acceptance"] is False and len(measured_remaining["rows"]) == 6
    for index, row in enumerate(measured_remaining["rows"]):
        target = old_manifest["targets"][index+3]
        selected_interfaces = [p for p in old_inventory["complete_public_interfaces"] if p["module"] == target["module"]]
        assert row["module"] == target["module"] and row["name"] == target["name"]
        assert row["source"] == target["source"] and row["audit"] == target["audit"]
        assert row["direct_imports"] == target["imports"] and row["endpoints"] == target["endpoints"]
        assert row["full_explicit_inputs"] == [p["explicit_inputs"] for p in selected_interfaces]
        assert row["total_explicit_inputs"] == sum(p["explicit_inputs"] for p in selected_interfaces)
        assert row["current_run_acceptance"] == ("COMPILE_FAILED_NO_OBJECT" if index == 0 else "UNSTARTED_NO_OBJECT")
    assert intake_authority["independent_intake"] == pins["intake_peer"] == DEPS["current277_original_restoration"]["independent_review"]
    assert intake_peer["genuine_independent_review"] is True and intake_peer["reviewer"] == "proof_inventory"
    assert intake_peer["check_count"] == 352 and intake_peer["all_checks_pass"] is True
    assert intake_peer["blocking_findings"] == [] and intake_peer["subject_corrections"] == []
    result = intake_peer["complete_execution"]
    assert result["check_count"] == 352 and result["all_checks_pass"] is True
    assert len(result["checks"]) == 352 and all(row["pass"] is True for row in result["checks"])
    assert result["measured_partial_result"] == intake_authority["measured_partial_result"]
    original = intake_peer["subject"]
    assert all(result[k] == original[k] for k in ["candidate","run_id","job_id","attempt","evidence_commit","evidence_tree"])
    assert original["candidate"] == overlay["executed_candidate"] and original["evidence_commit"] == overlay["evidence_commit"] and original["evidence_tree"] == overlay["evidence_tree"]
    assert original["run_id"] == 52349143778 and original["job_id"] == 161911944279 and original["attempt"] == 1
    assert intake_peer["scope"] == {"requested_modules":9,"requested_endpoints":12,"requested_explicit_inputs":166,"accepted_modules":3,"accepted_endpoints":3,"accepted_explicit_inputs":53,"failed_modules":1,"unstarted_modules":5,"remaining_modules":6,"remaining_endpoints":9,"remaining_explicit_inputs":113,"originals_before":274,"available_restore_only_originals":277,"registered_pool":331,"whole_scope_accepted":False,"canonical_registry_admission":False}
    assert result["measured_partial_result"]["global_acceptance"] is None and intake_peer["prior_genuine_actual_FINAL"] == pins["previous_FINAL"]
    custody = intake_authority["original_custody"]
    assert custody["state"] == "PERMANENTLY_CLOSED1" and custody["root_invocations"] == 1 and custody["reviewer_invocations"] == 0
    assert custody["original"] == original["original"] and custody["closed1"] == original["original_closure"] == pins["closure"]
    assert len(intake_authority["accepted_details"]) == 3
    assert intake_authority["accepted_details"] == result["accepted_details"]
    assert intake_authority["complete_stage_receipts"] == result["complete_stage_receipts"]
    assert intake_authority["complete_audit_logs"] == result["complete_audit_logs"]
    assert [d["module"] for d in intake_peer["accepted_modules"]] == [d["module"] for d in intake_authority["accepted_details"]]
    assert sum(len(d["endpoints"]) for d in intake_authority["accepted_details"]) == 3
    assert sum(sum(d["full_explicit_inputs"]) for d in intake_authority["accepted_details"]) == 53
    assert closure == overlay["complete_original_closure"]
    assert closure["state"] == "CLOSED1_FULL_ORIGINAL_SAVED" and closure["invocations"] == 1
    assert closure["reacquisition_permitted"] is False
    assert closure["candidate"] == overlay["executed_candidate"] and closure["run_id"] == 52349143778
    assert closure["job_id"] == 161911944279
    saved_original = dict(closure["original"])
    assert saved_original["path"].startswith("six/")
    saved_original["path"] = "research/checkpoints/serotine94-ten-seventeen-six-20261224/" + saved_original["path"][4:]
    assert saved_original == original["original"]
    terminal_pin = dict(pins["terminal"])
    assert terminal_pin["path"].startswith("six/")
    terminal_pin["path"] = "research/checkpoints/serotine94-ten-seventeen-six-20261224/" + terminal_pin["path"][4:]
    terminal = canonical239_exact_json(terminal_pin, "saved terminal identity and root single-acquisition reservation")
    assert terminal["candidate"] == overlay["executed_candidate"]
    assert terminal["run_id"] == 52349143778 and terminal["job_id"] == 161911944279















































    assert publication == overlay["complete_original_publication"]
    assert publication["status"] == "EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert publication["mathematical_status"] == "incomplete_or_failed" and publication["mathematical_acceptance"] is None
    assert publication["source_commit"] == overlay["executed_candidate"]
    for name, member in [("READY","controls/dependency-carriers.json"),("manifest","controls/gate_manifest.json"),("runner","controls/run_gate.py")]:
        meta = publication["readable_files"][member]
        complete = canonical239_exact_bytes(pins[name], "complete exact original "+name+" control")
        assert all(meta[k] == pins[name][k] for k in ["bytes","sha256"])
        if meta["storage"] == "single_blob":
            assert meta["blob_sha"] == pins[name]["blob"]
        else:
            assert name == "READY" and meta["storage"] == "concatenated_chunks" and meta["blob_sha"] is None
            parts_index = canonical239_exact_json(pins["READY_parts_metadata"], "whole ordinary READY text partition metadata")
            assert parts_index["parts"] == meta["parts"]
            text_parts = meta["parts"]
            assert len(text_parts) == 3
            offset = 0
            for index, part in enumerate(text_parts):
                assert part["index"] == index and part["offset"] == offset
                piece = complete[offset:offset+part["bytes"]]
                assert len(piece) == part["bytes"] and sha(piece) == part["sha256"]
                assert hashlib.sha1(b"blob "+str(len(piece)).encode("ascii")+b"\0"+piece).hexdigest() == part["blob_sha"]
                offset += len(piece)
            assert offset == len(complete) == meta["bytes"]













    assert int(publication["run_id"]) == 52349143778 and int(publication["attempt"]) == 1
    assert overlay["original_custody"]["original_acquisitions"] == 1
    assert overlay["original_custody"]["reacquisition"] == "PERMANENTLY_PROHIBITED"
    assert overlay["original_custody"]["opaque_acquisitions"] == 0
    assert overlay["evidence_commit"] == "a5cf7aa27f9447796ddb6ae9861cc430dc9bf139"
    assert overlay["evidence_tree"] == "7bdf18137b8ee56a25a0e84a9f774bbad612e8b7"
    assert overlay["executed_candidate"] == "b97a6cd9a878115b7635ffd30abbd089bc885c25"


    postcheck = canonical239_exact_json(pins["postcheck"], "original imports unchanged after partial failure")
    outcomes = canonical239_exact_json(pins["outcomes"], "whole original9 terminal outcomes")
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    assert outcomes["source_commit"] == overlay["executed_candidate"] and outcomes["mathematical_acceptance_present"] is False
    assert outcomes == overlay["complete_original_outcomes"]
    assert outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert all(outcomes["outcomes"][name] == "success" for name in ["BINDING_OUTCOME","PREFLIGHT_OUTCOME","INTAKE_OUTCOME","TOOLCHAIN_OUTCOME","CHECKER_OUTCOME","COLLECT_OUTCOME"])
    accepted_targets = old_manifest["targets"][:3]
    assert sorted(outcomes["module_acceptances"]) == sorted("acceptance-"+t["name"]+".json" for t in accepted_targets)
    checker = canonical239_exact_json(pins["checker"], "original pinned official checker")
    compiler = canonical239_exact_json(pins["compiler"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 3 and [r["module"] for r in rows] == [t["module"] for t in accepted_targets]
    assert rows == intake_authority["restoration_descriptors"]
    unbound_rows = [{k:v for k,v in row.items() if k != "restoration_authority"} for row in rows]
    assert unbound_rows == result["restoration_descriptors_unbound"]
    unbound_raw = (json.dumps(unbound_rows, ensure_ascii=False, indent=2)+"\n").encode("utf-8")
    assert sha(unbound_raw) == intake_authority["inverse"]["expected_unbound_array_sha256"]


    assert overlay["new_archive"] == intake_authority["archive"] and overlay["new_raw_intake"] == intake_authority["raw_intake"]
    assert intake_authority["raw_intake"]["raw"] == publication
    assert intake_authority["complete_current274_binding"] == prior_binding and intake_authority["complete_preflight"] == preflight_receipt and intake_authority["complete_historical253_scope"] == prior_scope
    for index, target in enumerate(accepted_targets):
        row = rows[index]
        assert row["restoration_authority"] == pins["intake_peer"]
        assert {k:v for k,v in row.items() if k != "restoration_authority"} == result["restoration_descriptors_unbound"][index]
        detail = intake_authority["accepted_details"][index]
        assert detail["module"] == target["module"] and detail["name"] == target["name"]
        assert detail["source"] == target["source"] and detail["audit"] == target["audit"] and detail["endpoints"] == target["endpoints"]
        assert detail["acceptance_pin"] == pins["acceptance:"+target["name"]]


        short = target["name"]
        accepted = canonical239_exact_json(pins["acceptance:"+short], "whole original individual target acceptance")
        assert accepted == overlay["complete_original_acceptances"][index] == detail["original_acceptance"]
        assert accepted["status"] == "passed" and accepted["verification_scope"] == "TARGET_ONLY"
        assert accepted["source_commit"] == overlay["executed_candidate"] and int(accepted["run_id"]) == 52349143778 and int(accepted["attempt"]) == 1
        assert accepted["module"] == target["module"] and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and accepted["official_checker"] == checker
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        canonical239_exact_bytes(target["source"], "accepted source now restoration-only")
        canonical239_exact_bytes(target["audit"], "unchanged original full-input audit")
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["raw_provenance"]["kind"] == "partial94"
        assert row["source"]["bytes"] == target["source"]["bytes"] and row["source"]["sha256"] == target["source"]["sha256"]
        assert accepted["object"] == {k:row["object"][k] for k in ["bytes","sha256"]}
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == target["endpoints"]
        assert row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        assert row["raw_provenance"]["source_commit"] == overlay["executed_candidate"]
        assert int(row["raw_provenance"]["run_id"]) == 52349143778 and int(row["raw_provenance"]["attempt"]) == 1
        assert row["raw_provenance"]["intake_id"] == overlay["new_raw_intake"]["id"]
        for label in ["source","object"]:
            member = row[label]
            assert member["archive_id"] == overlay["new_archive"]["id"]
            assert sums[member["member"]] == {k:member[k] for k in ["bytes","sha256"]}
        for stage_name, prefix in [("compile","compile-"),("replay","official-replay-"),("audit","imported-type-audit-")]:
            name = prefix+short
            stage = canonical239_exact_json(pins[name+".json"], "original strict stage")
            log = canonical239_exact_bytes(pins[name+".log"], "original complete stage log")
            assert stage["status"] == "passed" and stage["returncode"] == 0
            assert stage["wall_seconds_limit"] == 1200 and stage["address_space_bytes"] == 8589934592 and stage["stack_bytes"] == 67108864
            assert len(stage["cpu_affinity"]) == 1
            if stage_name == "replay":
                assert stage["command"][0].endswith("/lean4checker") and stage["command"][-1] == target["module"]
            else:
                assert all(arg in stage["command"] for arg in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            assert len(log) == stage["log_bytes"] and sha(log) == stage["log_sha256"]
            for suffix in [".json",".log"]:
                key = name+suffix
                assert accepted["actual_stage_receipts"][key] == sums[key]
                assert all(publication["readable_files"][key][k] == sums[key][k] == pins[key][k] for k in ["bytes","sha256"])
                assert row["raw_provenance"]["stages"][stage_name]["receipt" if suffix == ".json" else "log"] == {"archive_id":overlay["new_archive"]["id"],"member":key,**sums[key]}
        assert row["raw_provenance"]["summary"] == {"archive_id":overlay["new_archive"]["id"],"member":"acceptance-"+short+".json",**sums["acceptance-"+short+".json"]}
        for key, filename in [("runtime","official-checker-identity.json"),("compiler_runtime","runtime-identity.json"),("postcheck","import-postcheck.json")]:
            assert row["raw_provenance"][key] == {"archive_id":overlay["new_archive"]["id"],"member":filename,**sums[filename]}
        audit_member = row["raw_provenance"]["audit_source"]
        assert audit_member["archive_id"] == overlay["new_archive"]["id"]
        assert sums[audit_member["member"]] == {k:audit_member[k] for k in ["bytes","sha256"]}
        assert all(audit_member[k] == target["audit"][k] for k in ["bytes","sha256"])
        assert row["raw_provenance"]["audit_kind"] == "IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
        audit_log = canonical239_exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original full-input axiom output").decode("utf-8")
        assert audit_axioms(audit_log, target["endpoints"]) == accepted["observed_axioms"]
        assert target["module"] not in TARGETS
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert intake["path"] == pins["publication"]["path"] and all(intake[k] == pins["publication"][k] for k in ["blob","bytes","sha256"])
    assert archive["bytes"] == publication["archive"]["bytes"] == parts["bytes"] == 62930957
    assert archive["sha256"] == publication["archive"]["sha256"] == parts["sha256"] == "c39042433e12b56ec2f3dfccd2963cde55d2891cfee2aa6715485ea0d3bddb97"
    assert len(archive["parts"]) == 16 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]


    assert all(all(a[k] == p[k] for k in ["path","bytes","sha256","index","offset"]) and a["blob"] == p["blob_sha"] for a,p in zip(archive["parts"],publication["archive"]["parts"]))
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert DEPS["reports"] == basis["reports"]
    assert DEPS["selected_module_count"] == len(DEPS["modules"]) == 277
    assert len(DEPS["archives"]) == 40 and len(DEPS["raw_intakes"]) == 29 and len(DEPS["reports"]) == 2
    for key in ["original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree","current239_original_restoration","historical232_validation_interface","canonical239_report_routing","external_original_canonical_extension","current241_original_restoration","historical239_validation_interface","current242_original_restoration","historical241_validation_interface","current253_original_restoration","historical242_validation_interface","current274_original_restoration","historical253_validation_interface","remaining9_measured_source_repair"]:
        assert DEPS[key] == basis[key], key

    assert DEPS["original_current_accepted_total"] == 331
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] += 3
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] += 3
    global_overlay["combined_whole_contexts"] += 1
    assert DEPS["global_native_success_overlay"] == global_overlay
    targets = overlay["complete_current_targets"]
    interfaces = overlay["complete_current_interfaces"]
    historical_targets = json.loads(json.dumps(old_manifest["targets"][3:]))
    assert historical_targets[0]["source"] == overlay["measured_repair"]["before_source"]
    historical_targets[0]["source"] = overlay["measured_repair"]["after_source"]
    assert targets == historical_targets and len(targets) == 6
    assert interfaces == old_inventory["complete_public_interfaces"][3:] and len(interfaces) == 9
    assert sum(p["explicit_inputs"] for p in interfaces) == 113
    repair_record = canonical239_exact_json(overlay["measured_repair"]["contract"], "complete measured Prefix-decider repair")
    repair_peer = canonical239_exact_json(overlay["measured_repair"]["independent_review"], "genuine BP54 source review")
    old_source = old_inventory["complete_fresh_source_records"][3]["complete_source"]
    new_source = canonical239_exact_bytes(targets[0]["source"], "exact selected Prefix-decider repair").decode("utf-8")
    assert repair_record["complete_old_source"] == old_source and repair_record["complete_new_source"] == new_source
    patch = repair_record["patch"]
    assert patch["kind"] == "single_literal_replacement" and patch["offset"] == 12107
    assert patch["before"] == "  exact ⟨admissible, edge, targetAdmissible, by decide, by decide,\n"
    assert patch["after"] == "  exact ⟨admissible, edge, targetAdmissible, (by unfold Prefix; decide), by decide,\n"
    assert old_source.count(patch["before"]) == new_source.count(patch["after"]) == 1
    assert old_source.index(patch["before"]) == patch["offset"]
    assert old_source.replace(patch["before"],patch["after"],1) == new_source
    assert new_source.replace(patch["after"],patch["before"],1) == old_source
    assert len(new_source.encode("utf-8")) == len(old_source.encode("utf-8"))+17
    assert all(repair_record["new_source"][k] == targets[0]["source"][k] for k in ["blob","bytes","sha256"])
    assert repair_record["old_source"] == old_manifest["targets"][3]["source"]
    assert repair_record["audit"] == targets[0]["audit"]
    assert repair_record["complete_audit"] == old_inventory["complete_fresh_source_records"][3]["complete_audit"]
    assert repair_record["whole_public_headers_unchanged"] is True and repair_record["all_other_bytes_literal"] is True
    assert repair_record["statement_weakened"] is False and repair_record["new_axioms"] is False
    assert [p["explicit_inputs"] for p in repair_record["public_endpoints"]] == [7,10,0]
    assert repair_peer["genuine_independent_review"] is True and repair_peer["reviewer"] == "/root/boundary_physical"
    assert repair_peer["result"]["independent_checks"] == 54 and repair_peer["result"]["all_pass"] is True
    assert repair_peer["result"]["blocking_findings"] == [] and repair_peer["result"]["subject_corrections"] == []
    assert repair_peer["subject"] == overlay["measured_repair"]["contract"]
    assert repair_peer["source"] == targets[0]["source"] and repair_peer["audit"] == targets[0]["audit"]
    repair_execution = repair_peer["complete_independent_execution"]
    assert repair_execution["check_count"] == 54 and repair_execution["all_checks_pass"] is True
    assert len(repair_execution["checks"]) == 54 and all(c["pass"] is True for c in repair_execution["checks"])
    transport_execution = {name:canonical239_exact_json(pins["transport_"+name+"_execution"],"original successful R1 "+name) for name in ["fixture","selection","diagnostic"]}
    assert transport_execution == intake_authority["complete_transport_execution"] == result["complete_transport"] == transport["complete_transport_execution"]
    assert transport_execution["fixture"]["count"] == 28 and transport_execution["fixture"]["all_pass"] is True
    assert all(c["pass"] is True for c in transport_execution["fixture"]["checks"])
    assert transport_execution["fixture"]["network_calls"] == transport_execution["fixture"]["native_actions"] == 0
    assert transport_execution["fixture"]["source"] == pins["transport_helper"]
    assert transport_execution["selection"]["selection"] == transport["complete_overlay"]
    assert transport_execution["diagnostic"]["status"] == "EXACT_ORIGINAL_ARCHIVE_BYTES_READY"
    assert transport_execution["diagnostic"]["decoded_git_blob"] == transport["complete_overlay"]["immutable_git_blob"]
    assert transport_execution["diagnostic"]["decoded_bytes"] == transport["complete_overlay"]["provider"]["bytes"]
    assert transport_execution["diagnostic"]["decoded_sha256"] == transport["complete_overlay"]["provider"]["sha256"]


































    assert MANIFEST["targets"] == targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in targets]
    assert len(TARGETS) == len(set(TARGETS)) == 6
    assert sum(len(r["endpoints"]) for r in targets) == 9
    assert not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 113
    current_inventory = canonical239_exact_json(DEPS["source_inventory"], "complete current6 source inventory")
    assert current_inventory["targets"] == targets and current_inventory["complete_public_interfaces"] == interfaces
    assert current_inventory["source_authorities"] == overlay["complete_source_authorities"]
    assert len(current_inventory["complete_fresh_source_records"]) == 6
    for index, target in enumerate(targets):
        source = canonical239_exact_bytes(target["source"], target["module"]+" exact selected source")
        audit = canonical239_exact_bytes(target["audit"], target["module"]+" exact selected audit")
        record = current_inventory["complete_fresh_source_records"][index]
        assert record["module"] == target["module"] and record["source"] == target["source"] and record["audit"] == target["audit"]
        assert record["complete_source"].encode("utf-8") == source and record["complete_audit"].encode("utf-8") == audit
        assert record["direct_imports"] == target["imports"]
        selected_interfaces = [p for p in interfaces if p["module"] == target["module"]]
        assert [p["name"] for p in selected_interfaces] == target["endpoints"]
        assert record["public_interfaces"] == [{k:v for k,v in p.items() if k != "module"} for p in selected_interfaces]
        assert all(p["ordered_application_verified"] and p["source_audit_type_equal_after_exact_owning_qualification"] for p in selected_interfaces)
    assert DEPS["fresh_scope"] == {"modules":6,"endpoints":9,"explicit_inputs":113,"full_argument_counts":basis["fresh_scope"]["full_argument_counts"][3:],"imported_audit_processes":6,"visibility_only_helpers":0}
    limits = dict(basis["resource_limits"])
    limits.update(native_targets=6,official_target_replays=6,explicit_imported_type_examples=9,accepted_dependency_modules=277,selected_dependency_modules=277,full_explicit_audit_arguments=113,fresh_target_imported_audit_processes=6)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == overlay["conserved_original_restore_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    roots = sorted({m for t in targets for m in t["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == overlay["fresh_import_roots"] == roots
    assert DEPS["requested_roots"] == overlay["requested_roots"] == sorted(set(roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 277
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    edges = [(r["module"],m) for r in DEPS["modules"] for m in r["direct_imports"]]
    edges += [(r["module"],m) for r in targets for m in r["imports"]]
    graph = DEPS["dependency_graph"]
    assert sorted(edges) == sorted(tuple(e) for e in graph["edges"])
    order = graph["topological_order"]
    assert len(order) == len(set(order)) == 283 and set(order) == names | set(TARGETS)
    positions = {n:i for i,n in enumerate(order)}
    assert all(positions[d] < positions[n] for n,d in edges if d.startswith("P196."))
    assert graph["project_node_count"] == 283 and graph["project_edge_count"] == sum(d.startswith("P196.") for n,d in edges)
    assert graph["explicit_graph_node_count"] == 285 and graph["explicit_graph_edge_count"] == len(edges)
    assert graph["runtime_only_edge"] == basis["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert graph["runtime_augmented_edge_count"] == len(edges)+1
    counts = dict(basis["actual_current_kind_counts"])
    counts["RAW_OFFICIAL_CHECKER_RECEIPTS"] += 3
    assert DEPS["actual_current_kind_counts"] == counts
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert available["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert available["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert available["active_R94_rows"] == 109
    assert available["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert available["available_row_count"] == 154 and available["available_whole_context_count"] == 49
    assert available["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert available["archival_only_R94_rows"] == 45
    historical = DEPS["historical274_validation_interface"]
    assert historical["current_global_state"] is False and historical["historical_READY"] == CANONICAL277_HISTORICAL274_PIN
    assert historical["historical_originals"] == 274 and historical["current_originals"] == 277
    save("canonical277-original-restoration-binding.json",{
        "status":"CURRENT277_EXACT_ORIGINAL_RESTORATION_AND_REMAINING6_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":277,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "complete_report_ids":[r["id"] for r in DEPS["reports"]],
        "targets":TARGETS,"endpoints":9,"full_explicit_inputs":113,
        "current_overlay":expected,"historical_validation":overlay["historical_validation"],
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def canonical277_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:274] == CANONICAL277_HISTORICAL274_READY["modules"]
    assert len(current["modules"]) == 277
    try:
        DEPS = CANONICAL277_HISTORICAL274_READY
        legacy, historical = canonical274_historical_original_view()
    finally:
        DEPS = current
    save("canonical277-historical274-validation-scope.json",{
        "status":"EXACT_HISTORICAL274_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":274,"current_originals":277,
        "current_mandatory_binding":"canonical277-original-restoration-binding.json",
        "historical_READY":CANONICAL277_HISTORICAL274_PIN,
        "nested_historical253_scope":"canonical274-historical253-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical

# Direct retained-forward13 selection. Original restoration stays current277.
DIRECT13_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c281-direct-retained-forward13-current277-selection-overlay.json","blob":"2985ec67022dc7173959c2551e4f5d40c67f7575","bytes":122015,"sha256":"0ca918f377887b45399753acce6528d70cd9a2fd50aafdbdfc2ebf4cb2ff2847"}

def canonical277_direct_retained_forward13_binding():
    global MANIFEST, DEPS, TARGETS
    overlay = canonical239_exact_json(DIRECT13_SELECTION_PIN, "mandatory direct retained-forward13 selection")
    assert overlay["schema"] == "P196_DIRECT_RETAINED_FORWARD13_CURRENT277_SELECTION_V1"
    assert overlay["scope"] == {"fresh_modules":13,"endpoints":22,"explicit_inputs":313,"original_modules":277,"archives":40,"raw_intakes":29,"reports":2,"registered_pool":331,"minimal_nodes":20,"minimal_edges":31,"minimal_originals":7,"current6_dependencies":0}
    pins = overlay["input_pins"]
    historical = canonical239_exact_json(pins["historical_READY"], "whole historical current277 remaining6 READY")
    historical_manifest = canonical239_exact_json(pins["historical_manifest"], "whole historical R2 remaining6 manifest")
    historical_controls = canonical239_exact_json(pins["historical_controls"], "whole historical R2 current277 controls")
    historical_runner = canonical239_exact_bytes(pins["historical_runner"], "literal R2 runner")
    historical_validator = canonical239_exact_bytes(pins["historical_validator"], "literal R2 current277 validator")
    canonical239_exact_bytes(pins["historical_template"], "literal R2 current277 validator template")
    canonical239_exact_json(pins["historical_FINAL"], "genuine historical R2 actual rebind review")
    canonical239_exact_json(pins["R2_source_peer"], "genuine R2 source review")
    assert historical_controls["complete_sources"]["runner"].encode("utf-8") == historical_runner
    assert historical_controls["complete_sources"]["validator"].encode("utf-8") == historical_validator
    assert historical_controls["selected"]["runner"] == pins["historical_runner"]
    assert historical_controls["selected"]["validator"] == pins["historical_validator"]
    assert historical_manifest["targets"] == overlay["historical_targets"]
    assert [row["module"] for row in historical_manifest["targets"]] == historical["selected_target_order"]
    assert len(historical_manifest["targets"]) == 6
    assert sum(len(row["endpoints"]) for row in historical_manifest["targets"]) == 9
    assert historical_manifest["execution"]["full_explicit_audit_arguments"] == 113
    assert historical_manifest["provenance"]["current_controls"] == pins["historical_controls"]
    assert MANIFEST["runtime"] == historical_manifest["runtime"]
    assert MANIFEST["policy"] == historical_manifest["policy"]
    assert MANIFEST["source_parser"] == historical_manifest["source_parser"]
    assert MANIFEST["pending_later_targets"] == historical_manifest["pending_later_targets"]
    assert overlay["literal_transport_provenance_keys"] == ["legacy_r1_git_blob_transport","legacy_r1_transport_preparation","independent_transport","immediate_previous_attempt","offline_transport_fixture","transport_retry_assembly"]
    for key in overlay["literal_transport_provenance_keys"]:
        assert MANIFEST["provenance"][key] == historical_manifest["provenance"][key], key
    layer = MANIFEST["provenance"]["direct_retained_forward13"]
    assert layer["previous_provenance_manifest"] == pins["historical_manifest"]
    assert layer["selection_overlay"] == DIRECT13_SELECTION_PIN and layer["scope"] == overlay["scope"]
    restored_provenance = dict(MANIFEST["provenance"])
    del restored_provenance["direct_retained_forward13"]
    for key in overlay["current_provenance_keys"]:
        if key in historical_manifest["provenance"]:
            restored_provenance[key] = historical_manifest["provenance"][key]
        else:
            del restored_provenance[key]
    assert restored_provenance == historical_manifest["provenance"]
    inventory = canonical239_exact_json(pins["inventory"], "complete independently assembled minimal13 inventory")
    handoff = canonical239_exact_json(pins["inventory_handoff"], "complete minimal13 inventory handoff")
    assert handoff["selected_inventory"] == pins["inventory"]
    assert inventory["fresh_modules"] == handoff["ordered_fresh_targets"]
    assert inventory["accepted_original_dependencies"] == handoff["complete_accepted_original_dependencies"]
    assert inventory["genuine_source_authorities"] == handoff["genuine_source_authorities"]
    assert inventory["missing_obligations"] == handoff["missing_obligations"]
    assert all(value == [] for value in inventory["missing_obligations"].values())
    assert handoff["current6_dependency_modules"] == []
    assert inventory["scope"] == handoff["scope"] == overlay["minimal_inventory_scope"]
    assert inventory["scope"]["fresh_compile_modules"] == 13
    assert inventory["scope"]["fresh_audit_endpoints"] == 22 and inventory["scope"]["fresh_explicit_inputs"] == 313
    assert inventory["scope"]["conditional_current6_dependencies"] == 0
    assert len(inventory["complete_source_context"]) == 20
    context = {row["module"]:row for row in inventory["complete_source_context"]}
    assert len(context) == 20
    audits = inventory["complete_fresh_imported_audits"]
    assert len(audits) == len(inventory["fresh_modules"]) == 13
    original_map = {row["module"]:row for row in historical["modules"]}
    assert len(original_map) == len(historical["modules"]) == 277
    assert DEPS["modules"] == historical["modules"]
    assert DEPS["archives"] == historical["archives"] and len(DEPS["archives"]) == 40
    assert DEPS["raw_intakes"] == historical["raw_intakes"] and len(DEPS["raw_intakes"]) == 29
    assert DEPS["reports"] == historical["reports"] and len(DEPS["reports"]) == 2
    assert DEPS["selected_module_count"] == 277 and DEPS["original_current_accepted_total"] == 331
    original_rows = inventory["accepted_original_dependencies"]
    assert len(original_rows) == 7 and len({row["module"] for row in original_rows}) == 7
    for row in original_rows:
        assert row == original_map[row["module"]]
    targets = []
    all_interfaces = []
    source_peers = inventory["genuine_source_authorities"]
    assert len(source_peers) == 13
    peer_map = {item["module"]:item for item in source_peers}
    assert len(peer_map) == 13
    for index, row in enumerate(inventory["fresh_modules"]):
        module = row["module"]
        packet = audits[index]
        assert packet["module"] == module and module not in original_map
        assert row["compile"] == row["official_replay"] == row["imported_full_audit"] == "NOT_RUN"
        source = dict(row["selected_source"])
        audit = dict(row["exact_imported_audit"])
        for pin, field in [(source,"ordinary_source_path"),(audit,"ordinary_audit_path")]:
            ordinary = row[field]
            assert ordinary.startswith(overlay["checkpoint_directory"])
            assert pin["path"] == ordinary or (pin["path"].startswith("six/") and ordinary == overlay["checkpoint_directory"] + pin["path"][4:])
            pin["path"] = ordinary
        assert packet["source"] == row["selected_source"] and packet["audit"] == row["exact_imported_audit"]
        source_bytes = canonical239_exact_bytes(source, module+" selected source")
        audit_bytes = canonical239_exact_bytes(audit, module+" complete imported audit")
        assert context[module]["complete_text"].encode("utf-8") == source_bytes
        assert packet["complete_audit"].encode("utf-8") == audit_bytes
        assert context[module]["direct_imports"] == row["direct_imports"]
        interfaces = packet["endpoints"]
        assert packet["endpoint_count"] == row["full_endpoint_count"] == len(interfaces)
        assert [item["explicit_inputs"] for item in interfaces] == row["full_explicit_inputs"]
        assert sum(item["explicit_inputs"] for item in interfaces) == row["total_explicit_inputs"]
        for item in interfaces:
            assert item.get("module", module) == module
            assert item["explicit_inputs"] == len(item["ordered_inputs"])
            assert item["complete_source_header"] and item["complete_audit_header"]
            assert " ".join(item["complete_source_header"].split()) in " ".join(context[module]["complete_text"].split())
            assert " ".join(item["complete_audit_header"].split()) in " ".join(packet["complete_audit"].split())
            application = item.get("complete_audit_application", item["name"]+" "+" ".join(item["ordered_inputs"]))
            assert " ".join(application.split()) in " ".join(packet["complete_audit"].split())
            assert item["qualified_axiom_query"] == "#print axioms "+item["name"]
            assert item["qualified_axiom_query"] in packet["complete_audit"]
        authority = peer_map[module]
        assert authority["module"] == module and authority["source"] == row["selected_source"]
        assert authority["audit"] == row["exact_imported_audit"] and authority["receipt"] == row["source_peer"]
        assert authority["native_acceptance_claim"] is False
        canonical239_exact_json(authority["receipt"], module+" existing source authority")
        targets.append({"module":module,"name":module.rsplit(".",1)[1],"source":source,"audit":audit,"imports":row["direct_imports"],"endpoints":[item["name"] for item in interfaces],"verification_scope":"TARGET_ONLY"})
        all_interfaces.extend(interfaces)
    assert targets == MANIFEST["targets"] == overlay["targets"]
    assert [row["module"] for row in targets] == TARGETS == DEPS["selected_target_order"] == inventory["fresh_topological_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 13
    assert len(all_interfaces) == 22 and sum(item["explicit_inputs"] for item in all_interfaces) == 313
    assert not set(TARGETS) & set(original_map)
    assert not set(TARGETS) & set(historical["selected_target_order"])
    assert not set(context) & set(historical["selected_target_order"])
    graph = inventory["literal_import_graph"]
    expected_context_edges = [{"from":row["module"],"to":dep} for row in inventory["complete_source_context"] for dep in row["direct_imports"] if dep.startswith("P196.")]
    assert graph["nodes"] == [row["module"] for row in inventory["complete_source_context"]]
    assert graph["project_edges"] == expected_context_edges and graph["node_count"] == 20 and graph["edge_count"] == len(expected_context_edges) == 31
    assert set(context) == set(TARGETS) | {row["module"] for row in original_rows}
    assert graph["external_imports"] == ["Std"]
    fresh_roots = sorted({dep for row in targets for dep in row["imports"] if dep not in TARGETS and dep.startswith("P196.")})
    assert fresh_roots == DEPS["fresh_import_roots"] == overlay["fresh_import_roots"]
    assert DEPS["conserved_original_restore_roots"] == historical["conserved_original_restore_roots"]
    assert DEPS["retained_original_restore_roots"] == historical["retained_original_restore_roots"]
    assert DEPS["requested_roots"] == historical["requested_roots"] == sorted(set(fresh_roots) | set(DEPS["conserved_original_restore_roots"]) | set(DEPS["retained_original_restore_roots"]))
    whole_graph = DEPS["dependency_graph"]
    assert whole_graph == overlay["dependency_graph"]
    whole_edges = [[row["module"],dep] for row in DEPS["modules"] for dep in row["direct_imports"]]
    whole_edges += [[row["module"],dep] for row in targets for dep in row["imports"]]
    assert whole_graph["edges"] == whole_edges and len(whole_edges) == 508
    assert whole_graph["project_edge_count"] == sum(dep.startswith("P196.") for _,dep in whole_edges) == 501
    order = whole_graph["topological_order"]
    positions = {module:index for index,module in enumerate(order)}
    assert len(positions) == len(order) == whole_graph["project_node_count"] == 290
    assert set(order) == set(original_map) | set(TARGETS)
    assert all(not dep.startswith("P196.") or positions[dep] < positions[module] for module,dep in whole_edges)
    assert whole_graph["explicit_graph_node_count"] == whole_graph["runtime_augmented_node_count"] == 292
    assert whole_graph["explicit_graph_edge_count"] == 508 and whole_graph["runtime_augmented_edge_count"] == 509
    assert whole_graph["runtime_only_edge"] == historical["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert whole_graph["original_provider_count"] == 277 and whole_graph["fresh_modules"] == 13
    assert whole_graph["original_project_edges"] == 478 and whole_graph["original_explicit_edges"] == 485
    assert whole_graph["fresh_project_edges"] == 23
    seen = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        assert module in original_map
        seen.add(module)
        pending.extend(dep for dep in original_map[module]["direct_imports"] if dep.startswith("P196."))
    assert seen == set(original_map)
    assert DEPS["fresh_scope"] == overlay["fresh_scope"]
    assert DEPS["resource_limits"] == overlay["resource_limits"]
    for key, value in overlay["execution_overrides"].items():
        assert MANIFEST["execution"][key] == value, key
    current_execution = dict(MANIFEST["execution"])
    for key in overlay["execution_overrides"]:
        if key in historical_manifest["execution"]:
            current_execution[key] = historical_manifest["execution"][key]
        else:
            del current_execution[key]
    assert current_execution == historical_manifest["execution"]
    controls_pin = MANIFEST["provenance"]["current_controls"]
    assert DEPS["current_source_control_fragments"] == controls_pin
    controls = canonical239_exact_json(controls_pin, "exact selected direct13 controls")
    assert controls["selection_overlay"] == DIRECT13_SELECTION_PIN
    assert controls["basis"]["R2_controls"] == pins["historical_controls"]
    assert controls["scope"] == overlay["scope"]
    assert controls["selected_targets"] == targets
    assert controls["selected_source_authorities"] == source_peers
    assert controls["transport_overlay"] == historical_controls["transport_overlay"]
    assert controls["transport_preservation"] == historical_controls["transport_preservation"]
    for key in ["legacy_r1_transport","transport_fixture"]:
        assert controls["selected"][key] == historical_controls["selected"][key]
        canonical239_exact_bytes(controls["selected"][key], "unchanged "+key)
    for key in ["runner","validator","registry","workflow_template"]:
        value = canonical239_exact_bytes(controls["selected"][key], "selected "+key)
        assert value == controls["complete_sources"][key].encode("utf-8")
        assert DEPS["selected_current_control_pins"][key] == controls["selected"][key]
    files = {pin["path"]:pin for pin in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    for key, filename in [("runner","run_gate.py"),("registry","target-registry.json")]:
        live = files[overlay["gate_directory"]+filename]
        assert all(live[field] == controls["selected"][key][field] for field in ["blob","bytes","sha256"])
    ready_pin = MANIFEST["provenance"]["READY"]
    live_ready = files[overlay["gate_directory"]+"dependency-carriers.json"]
    assert ready_pin["path"] == overlay["selected_READY_path"]
    assert all(live_ready[field] == ready_pin[field] for field in ["blob","bytes","sha256"])
    assert canonical239_exact_json(ready_pin, "whole current direct13 READY") == DEPS
    assert MANIFEST["provenance"]["current277_original_restoration"] == DEPS["current277_original_restoration"] == historical["current277_original_restoration"]
    assert MANIFEST["provenance"]["source_inventory"] == DEPS["source_inventory"] == pins["inventory"]
    assert MANIFEST["provenance"]["scope"] == overlay["scope"]
    assert MANIFEST["provenance"]["selected_source_reviews"] == source_peers
    assert DEPS["current277_direct_retained_forward13"]["selection_overlay"] == DIRECT13_SELECTION_PIN
    assert DEPS["current277_direct_retained_forward13"]["scope"] == overlay["scope"]
    assert DEPS["selection_review"]["current_controls"] == controls_pin
    assert DEPS["selection_review"]["source_inventory"] == pins["inventory"]
    assert DEPS["selection_review"]["selected_source_reviews"] == source_peers
    assert DEPS["selection_review"]["previous_executed_READY"] == pins["historical_READY"]
    assert DEPS["previous_active_dependency_descriptor"] == pins["historical_READY"]
    assert DEPS["path"] == overlay["selected_READY_path"]
    restored_descriptor = dict(DEPS)
    for key in overlay["changed_READY_keys"]:
        assert key in historical and key in DEPS
        restored_descriptor[key] = historical[key]
    for key in overlay["added_READY_keys"]:
        assert key not in historical and key in DEPS
        del restored_descriptor[key]
    assert restored_descriptor == historical
    assert DEPS["status"] == "READY_EXACT_ORIGINAL_INPUTS"
    assert DEPS["final_controls_prepared"] is False and DEPS["native_launch_ready"] is False
    assert DEPS["required_pending_modules"] == []
    assert DEPS["target_source_toolchain_imports"] == []
    current_manifest, current_deps, current_targets = MANIFEST, DEPS, TARGETS
    try:
        MANIFEST, DEPS, TARGETS = historical_manifest, historical, list(historical["selected_target_order"])
        canonical277_original_binding()
    finally:
        MANIFEST, DEPS, TARGETS = current_manifest, current_deps, current_targets
    save("direct13-historical-current277-validation-scope.json",{
        "status":"EXACT_HISTORICAL6_BINDING_EXECUTED_ON_ITS_AUTHENTICATED_R2_VIEW",
        "historical_READY":pins["historical_READY"],"historical_manifest":pins["historical_manifest"],
        "historical_controls":pins["historical_controls"],"historical_targets":historical["selected_target_order"],
        "historical_endpoints":9,"current_targets":TARGETS,"current_endpoints":22,
        "historical_execution_claimed_current":False,"originals":277})
    save("direct13-current277-selection-binding.json",{
        "status":"CURRENT277_EXACT_RESTORATION_AND_DIRECT13_SELECTION_BOUND",
        "selection_overlay":DIRECT13_SELECTION_PIN,"inventory":pins["inventory"],
        "originals":277,"registered_pool":331,"targets":TARGETS,"endpoints":22,"full_explicit_inputs":313,
        "minimal_context_nodes":20,"minimal_context_edges":31,"current6_dependencies":0,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "historical_execution_claimed_current":False,"source_proof_acceptance_inferred":False})

# Mandatory remaining11/current279 selection; old direct13/current277 is a pinned historical view.
REMAINING11_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c285-remaining11-current279-authority-order-R1-selection-overlay.json","blob":"6d523ab3bc2a575f0f29397ad2415ab32b21e5aa","bytes":199333,"sha256":"bad9b4c0b1231c5e56ff7d6af5eae6a1c52d7ff7d416b3065e836378bbc09862"}
CANONICAL279_HISTORICAL277_READY = None

def canonical279_remaining11_binding():
    global MANIFEST, DEPS, TARGETS, CANONICAL279_HISTORICAL277_READY
    overlay = canonical239_exact_json(REMAINING11_SELECTION_PIN, "mandatory remaining11/current279 selection")
    assert overlay["schema"] == "P196_REMAINING11_CURRENT279_SELECTION_V1"
    assert overlay["scope"] == {"fresh_modules":11,"endpoints":20,"explicit_inputs":289,"original_modules":279,"archives":41,"raw_intakes":30,"reports":2,"registered_pool":331,"minimal_nodes":20,"minimal_edges":31,"minimal_originals":9,"current6_dependencies":0}
    pins = overlay["input_pins"]
    def ordinary_pin(pin):
        copied = dict(pin)
        if copied["path"].startswith("six/"):
            copied["path"] = overlay["checkpoint_directory"] + copied["path"][4:]
        assert copied["path"].startswith("research/checkpoints/")
        return copied
    def same_content(left, right):
        return all(left[key] == right[key] for key in ["blob","bytes","sha256"])
    historical = canonical239_exact_json(pins["historical_READY"], "whole historical direct13/current277 READY")
    historical_manifest = canonical239_exact_json(pins["historical_manifest"], "whole historical executed direct13 manifest")
    historical_controls = canonical239_exact_json(pins["historical_controls"], "whole historical direct13 controls")
    historical_runner = canonical239_exact_bytes(pins["historical_runner"], "literal executed direct13 runner")
    historical_validator = canonical239_exact_bytes(pins["historical_validator"], "literal executed direct13 validator")
    canonical239_exact_bytes(pins["historical_template"], "literal direct13 validator template")
    historical_final = canonical239_exact_json(pins["historical_FINAL"], "genuine historical direct13 actual FINAL")
    old_projection = canonical239_exact_json(pins["historical_target_projection"], "literal old13 target and interface projection")
    inventory = canonical239_exact_json(pins["historical_inventory"], "literal old20-node source inventory")
    current_projection = canonical239_exact_json(MANIFEST["provenance"]["source_inventory"], "remaining11 source projection")
    assert historical_controls["complete_sources"]["runner"].encode("utf-8") == historical_runner
    assert historical_controls["complete_sources"]["validator"].encode("utf-8") == historical_validator
    assert historical_controls["selected"]["runner"] == pins["historical_runner"]
    assert historical_controls["selected"]["validator"] == pins["historical_validator"]
    assert historical_final["all_checks_pass"] is True and historical_final["check_count"] == 149
    assert historical_final["subject"]["candidate"] == overlay["partial_native_identity"]["candidate"]
    assert historical_manifest["targets"] == old_projection["targets"] == overlay["historical_targets"]
    assert [row["module"] for row in historical_manifest["targets"]] == historical["selected_target_order"]
    assert len(historical_manifest["targets"]) == 13
    assert sum(len(row["endpoints"]) for row in historical_manifest["targets"]) == 22
    assert historical_manifest["execution"]["full_explicit_audit_arguments"] == 313
    assert historical_manifest["provenance"]["current_controls"] == pins["historical_controls"]
    assert MANIFEST["runtime"] == historical_manifest["runtime"]
    assert MANIFEST["policy"] == historical_manifest["policy"]
    assert MANIFEST["source_parser"] == historical_manifest["source_parser"]
    assert MANIFEST["pending_later_targets"] == historical_manifest["pending_later_targets"]
    assert overlay["literal_transport_provenance_keys"] == ["legacy_r1_git_blob_transport","legacy_r1_transport_preparation","independent_transport","immediate_previous_attempt","offline_transport_fixture","transport_retry_assembly"]
    for key in overlay["literal_transport_provenance_keys"]:
        assert MANIFEST["provenance"][key] == historical_manifest["provenance"][key], key
    for key in ["current277_module_record_projection_R1","current277_terminal_local_path_R2","current277_original_restoration","direct_retained_forward13"]:
        assert MANIFEST["provenance"][key] == historical_manifest["provenance"][key], key
    layer = MANIFEST["provenance"]["remaining11_current279"]
    assert layer["previous_provenance_manifest"] == pins["historical_manifest"]
    assert layer["selection_overlay"] == REMAINING11_SELECTION_PIN and layer["scope"] == overlay["scope"]
    restored_provenance = dict(MANIFEST["provenance"])
    for key in overlay["added_provenance_keys"]:
        assert key not in historical_manifest["provenance"] and key in restored_provenance
        del restored_provenance[key]
    for key in overlay["current_provenance_keys"]:
        if key in historical_manifest["provenance"]:
            restored_provenance[key] = historical_manifest["provenance"][key]
        else:
            del restored_provenance[key]
    assert restored_provenance == historical_manifest["provenance"]
    provider = canonical239_exact_json(pins["partial_provider"], "exact original partial2 provider")
    intake = canonical239_exact_json(pins["partial_intake"], "root179 strict partial2 intake")
    adapter = canonical239_exact_json(pins["RAW_adapter"], "exact partial94 restoration adapter")
    assert provider["schema"] == "P196-R94-direct13-original-partial2-success-provider-v1"
    assert provider["status"] == "ORIGINAL_NATIVE_PARTIAL2_PASS_RESTORE_ONLY"
    assert provider["counts"] == {"selected_restored_originals":277,"selected_restored_plus_new_successes":279,"prior_accepted":283,"new_successes":2,"current_known_accepted":285,"registry_pool":331,"endpoints":2,"full_explicit_inputs":24,"unaccepted_direct13_targets":11}
    assert intake["all_checks_pass"] is True and intake["check_count"] == 179 and intake["findings"] == []
    assert intake["status"] == "TWO_NATIVE_SUCCESSES_ACCEPTED_TARGET_ONLY_THIRD_COMPILE_FAILED"
    assert intake["restored_originals"] == 277 and intake["selected_original_union"] == 279
    assert intake["prior_known_accepted"] == 283 and intake["new_successes"] == 2 and intake["current_known_accepted"] == 285
    assert intake["remaining_unaccepted"] == 11 and intake["registered_pool"] == 331
    assert intake["original_endpoint_invocations"] == 1 and intake["original_endpoint_closed"] is True
    assert intake["old_dependency_rebuilds"] == intake["old_dependency_replays"] == 0
    assert intake["opaque_archive_read_by_reviewer"] is False
    assert ordinary_pin(provider["intake"]) == pins["partial_intake"]
    assert adapter["all_checks_pass"] is True and adapter["check_count"] == 69
    assert adapter["selected_originals"] == 279 and adapter["known_originals"] == 285 and adapter["registered_pool"] == 331
    assert adapter["accepted_proof_processes"] == adapter["original_endpoint_calls"] == adapter["opaque_archive_reads"] == 0
    assert ordinary_pin(adapter["provider"]) == pins["partial_provider"]
    assert ordinary_pin(adapter["intake"]) == pins["partial_intake"]
    identity = overlay["partial_native_identity"]
    for key in ["candidate","evidence_commit","run_id","job_id","attempt"]:
        assert provider[key] == intake[key] == identity[key], key
    assert provider["evidence_tree"] == identity["evidence_tree"]
    closure = canonical239_exact_json(ordinary_pin(provider["closure"]), "saved permanent original closure")
    assert closure == overlay["complete_original_closure"]
    assert provider["original"] == overlay["original_pin"]
    assert provider["closure"] == overlay["closure_pin"]
    assert provider["counts"]["unaccepted_direct13_targets"] == len(overlay["targets"])
    accepted = provider["modules"]
    accepted_names = [row["module"] for row in accepted]
    assert len(accepted) == len(set(accepted_names)) == 2
    assert accepted_names == [row["module"] for row in historical_manifest["targets"][:2]]
    assert [row["module"] for row in intake["accepted_modules"]] == accepted_names
    fields = ["module","source","imported_audit_source","object","audit_object","endpoints","observed_axioms","acceptance"]
    assert intake["accepted_modules"] == [{key:row[key] for key in fields} for row in accepted]
    descriptors = adapter["restoration_descriptors"]
    assert len(descriptors) == 2 and [row["module"] for row in descriptors] == accepted_names
    assert adapter["archive_id"] == adapter["archive"]["id"] == adapter["raw_intake"]["id"] == "direct13-current277-original-partial-two"
    assert adapter["archive"] == overlay["new_archive"]
    assert adapter["raw_intake"] == overlay["new_raw_intake"]
    assert descriptors == overlay["new_restoration_descriptors"]
    assert canonical239_exact_json(adapter["raw_intake"], "exact original partial2 PUBLICATION") == adapter["raw_intake"]["raw"]
    for index, (row, descriptor) in enumerate(zip(accepted, descriptors)):
        old_target = historical_manifest["targets"][index]
        assert row["source"] == descriptor["selected_source"] == old_target["source"]
        assert row["imported_audit_source"] == descriptor["selected_audit"] == old_target["audit"]
        assert row["endpoints"] == descriptor["raw_provenance"]["endpoints"] == old_target["endpoints"]
        assert row["direct_imports"] == descriptor["direct_imports"] == old_target["imports"]
        assert row["same_object_preserved"] is True
        assert row["official_replay"] == row["imported_full_type_audit"] == "passed"
        assert row["accepted_dependency_rebuilds"] == row["accepted_dependency_replays"] == 0
        assert row["acceptance"] == descriptor["original_individual_acceptance"]
        assert descriptor["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"
        assert descriptor["raw_provenance"]["kind"] == "partial94"
        assert descriptor["source"]["archive_id"] == descriptor["object"]["archive_id"] == adapter["archive_id"]
        assert descriptor["source"]["member"] == row["original_source_member"]
        assert descriptor["object"]["member"] == row["original_object_member"]
        for key in ["bytes","sha256"]:
            assert descriptor["source"][key] == row["source"][key]
            assert descriptor["object"][key] == row["object"][key]
        assert ordinary_pin(descriptor["restoration_authority"]) == pins["partial_intake"]
        canonical239_exact_bytes(row["source"], row["module"]+" accepted source metadata")
        canonical239_exact_bytes(row["imported_audit_source"], row["module"]+" accepted audit metadata")
        acceptance = canonical239_exact_json(row["acceptance"], row["module"]+" saved target acceptance")
        assert acceptance["module"] == row["module"] and acceptance["status"] == "passed"
        assert acceptance["source_commit"] == identity["candidate"] and acceptance["same_object_preserved"] is True
        assert acceptance["source"]["bytes"] == row["source"]["bytes"] and acceptance["source"]["sha256"] == row["source"]["sha256"]
        assert acceptance["object"] == row["object"]
    assert len(historical["modules"]) == historical["selected_module_count"] == 277
    assert DEPS["modules"] == historical["modules"] + descriptors
    assert DEPS["archives"] == historical["archives"] + [adapter["archive"]] and len(DEPS["archives"]) == 41
    assert DEPS["raw_intakes"] == historical["raw_intakes"] + [adapter["raw_intake"]] and len(DEPS["raw_intakes"]) == 30
    assert DEPS["reports"] == historical["reports"] and len(DEPS["reports"]) == 2
    assert DEPS["selected_module_count"] == 279 and DEPS["original_current_accepted_total"] == 331
    original_map = {row["module"]:row for row in DEPS["modules"]}
    assert len(original_map) == 279
    assert DEPS["actual_current_kind_counts"] == dict(historical["actual_current_kind_counts"], RAW_OFFICIAL_CHECKER_RECEIPTS=111)
    assert DEPS["current277_original_restoration"] == historical["current277_original_restoration"]
    assert DEPS["current277_direct_retained_forward13"] == historical["current277_direct_retained_forward13"]
    repair = canonical239_exact_json(pins["repair_conservation"], "exact failed-source two-span conservation")
    repair_peer = canonical239_exact_json(pins["repair_review"], "root genuine failed-source repair35")
    assert repair_peer["status"] == "SOURCE_REPAIR_PASS_NATIVE_RETRY_REQUIRED"
    assert repair_peer["result"]["passed"] == 35 and repair_peer["result"]["failed"] == 0
    assert repair_peer["native_actions"] == repair_peer["original_acquisitions"] == repair_peer["opaque_acquisitions"] == repair_peer["ref_actions"] == 0
    assert repair_peer["input"]["conservation"] == repair
    assert ordinary_pin(repair["selected_source"]["pin"]) == pins["repair_source"]
    assert ordinary_pin(repair["original_source"]["pin"]) == historical_manifest["targets"][2]["source"]
    assert ordinary_pin(repair["unchanged_audit"]["pin"]) == historical_manifest["targets"][2]["audit"]
    assert repair["complete_old_public_interfaces"] == repair["complete_selected_public_interfaces"]
    assert [row["explicit_inputs"] for row in repair["complete_selected_public_interfaces"]] == [15,15,0]
    assert len(repair["operations"]) == 2 and repair["forward_exact"] is True and repair["inverse_exact"] is True
    before = canonical239_exact_bytes(ordinary_pin(repair["original_source"]["pin"]), "old failed source").decode("utf-8")
    selected = canonical239_exact_bytes(pins["repair_source"], "selected local heartbeat and Prefix repair").decode("utf-8")
    assert before == repair["original_source"]["complete_text"] and selected == repair["selected_source"]["complete_text"]
    forward = before
    for operation in sorted(repair["operations"], key=lambda item:item["at"], reverse=True):
        at, deleted, inserted = operation["at"], operation["delete"], operation["insert"]
        assert forward[at:at+len(deleted)] == deleted
        forward = forward[:at] + inserted + forward[at+len(deleted):]
    assert forward == selected
    back = selected
    for operation in sorted(repair["inverse_operations"], key=lambda item:item["at"], reverse=True):
        at, deleted, inserted = operation["at"], operation["delete"], operation["insert"]
        assert back[at:at+len(deleted)] == deleted
        back = back[:at] + inserted + back[at+len(deleted):]
    assert back == before
    assert len(selected.encode("utf-8")) - len(before.encode("utf-8")) == 51
    assert repair["unchanged_hard_runtime"] == {"address_space_bytes":8589934592,"wall_seconds":1200,"stack_bytes":67108864,"workers":1}
    targets = [dict(row) for row in historical_manifest["targets"][2:]]
    targets[0]["source"] = pins["repair_source"]
    assert targets == MANIFEST["targets"] == overlay["targets"] == current_projection["targets"]
    assert all(row["audit"] == old["audit"] for row,old in zip(targets,historical_manifest["targets"][2:]))
    assert targets[1:] == historical_manifest["targets"][3:]
    assert [row["module"] for row in targets] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 11 and not set(TARGETS) & set(original_map)
    assert not set(accepted_names) & set(TARGETS)
    assert current_projection["historical_target_projection"] == pins["historical_target_projection"]
    assert current_projection["partial_provider"] == pins["partial_provider"]
    assert current_projection["RAW_adapter"] == pins["RAW_adapter"]
    assert current_projection["repair_conservation"] == pins["repair_conservation"]
    assert current_projection["repair_review"] == pins["repair_review"]
    interfaces = old_projection["complete_interfaces"][2:]
    assert current_projection["complete_interfaces"] == interfaces
    assert len(interfaces) == 20 and sum(row["explicit_inputs"] for row in interfaces) == 289
    assert current_projection["complete_original_dependencies"] == inventory["accepted_original_dependencies"] + descriptors
    assert len(current_projection["complete_original_dependencies"]) == 9
    for row in current_projection["complete_original_dependencies"]:
        assert original_map[row["module"]] == row
    context = {row["module"]:row for row in inventory["complete_source_context"]}
    assert len(context) == 20
    assert set(context) == set(TARGETS) | {row["module"] for row in current_projection["complete_original_dependencies"]}
    old_audits = inventory["complete_fresh_imported_audits"][2:]
    assert len(old_audits) == 11
    assert current_projection["historical_complete_audit_packets"] == old_audits
    historical_peer_map = {row["module"]:row for row in old_projection["source_authorities"]}
    assert len(historical_peer_map) == len(old_projection["source_authorities"]) == 13
    assert sorted(historical_peer_map) == sorted(row["module"] for row in historical_manifest["targets"])
    old_peers = [historical_peer_map[row["module"]] for row in targets]
    peers = current_projection["source_authorities"]
    assert len(peers) == 11 and peers[1:] == old_peers[1:]
    assert peers[0]["module"] == TARGETS[0] and peers[0]["source"] == pins["repair_source"]
    assert peers[0]["audit"] == targets[0]["audit"] and peers[0]["receipt"] == pins["repair_review"]
    assert peers[0]["previous_source_authority"] == old_peers[0] and peers[0]["native_acceptance_claim"] is False
    for index,(row,packet,authority) in enumerate(zip(targets,old_audits,peers)):
        source_text = canonical239_exact_bytes(row["source"], row["module"]+" selected source").decode("utf-8")
        audit_text = canonical239_exact_bytes(row["audit"], row["module"]+" unchanged complete audit").decode("utf-8")
        assert audit_text == packet["complete_audit"]
        assert source_text == (selected if index == 0 else context[row["module"]]["complete_text"])
        assert row["imports"] == context[row["module"]]["direct_imports"]
        assert row["endpoints"] == [item["name"] for item in packet["endpoints"]]
        for item in packet["endpoints"]:
            assert item["explicit_inputs"] == len(item["ordered_inputs"])
            assert " ".join(item["complete_source_header"].split()) in " ".join(source_text.split())
            assert " ".join(item["complete_audit_header"].split()) in " ".join(audit_text.split())
            application = item.get("complete_audit_application", item["name"]+" "+" ".join(item["ordered_inputs"]))
            assert " ".join(application.split()) in " ".join(audit_text.split())
            assert item["qualified_axiom_query"] == "#print axioms "+item["name"]
            assert item["qualified_axiom_query"] in audit_text
        assert authority["module"] == row["module"] and same_content(authority["source"],row["source"]) and same_content(authority["audit"],row["audit"])
        assert authority["native_acceptance_claim"] is False
        canonical239_exact_json(ordinary_pin(authority["receipt"]), row["module"]+" existing source authority")
    canonical239_exact_json(ordinary_pin(old_peers[0]["receipt"]), "unchanged original tail source/API authority")
    source_manifest = canonical239_exact_json(pins["source_checkpoint_manifest"], "fixed C285 complete source bindings")
    publication = canonical239_exact_json(pins["source_checkpoint_publication"], "actual C285 source publication")
    source_checkpoint = overlay["source_checkpoint"]
    assert publication["commit"] == source_checkpoint["commit"] == "d561b14e64372cb49f904d9e05d9ca9795493937"
    assert publication["tree"] == source_checkpoint["tree"] == "d57c9e3b618c1e8b16ebfe6959a661af64fb6d61"
    assert publication["parents"] == source_checkpoint["parents"] == ["40a1c7fccb39a7810d84854158366ede43663a81","efead735540308909ac5b044870217bd9ce1495e"]
    assert ordinary_pin(publication["manifest"]) == pins["source_checkpoint_manifest"]
    assert publication["counts"]["bindings"] == 13564 and publication["active_lean_unchanged"] is True
    assert publication["accepted_originals"] == 285 and publication["selected_retry_originals"] == 279
    source_files = {row["path"]:row for row in source_manifest["files"]}
    assert len(source_files) == len(source_manifest["files"]) == 13563
    for row in targets:
        for key in ["source","audit"]:
            assert source_files[row[key]["path"]] == row[key]
    for key in ["runner","registry"]:
        alias = overlay["gate_directory"] + ("run_gate.py" if key == "runner" else "target-registry.json")
        assert same_content(source_files[alias],historical_controls["selected"][key])
    assert same_content(source_files[overlay["gate_directory"]+"dependency-carriers.json"],pins["historical_READY"])
    assert same_content(source_files[overlay["gate_directory"]+"gate_manifest.json"],pins["historical_manifest"])
    assert same_content(source_files[".github/workflows/serotine94-ten-seventeen-one.yml"],overlay["historical_workflow"])
    roots = sorted({dep for row in targets for dep in row["imports"] if dep.startswith("P196.") and dep not in TARGETS})
    assert roots == overlay["fresh_import_roots"] == DEPS["fresh_import_roots"]
    assert DEPS["conserved_original_restore_roots"] == historical["conserved_original_restore_roots"]
    assert DEPS["retained_original_restore_roots"] == historical["retained_original_restore_roots"]
    requested = sorted(set(roots) | set(DEPS["conserved_original_restore_roots"]) | set(DEPS["retained_original_restore_roots"]))
    assert requested == DEPS["requested_roots"] == overlay["requested_roots"] and len(requested) == 85
    seen, pending = set(), list(requested)
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        assert module in original_map
        seen.add(module)
        pending.extend(dep for dep in original_map[module]["direct_imports"] if dep.startswith("P196."))
    assert seen == set(original_map)
    graph = DEPS["dependency_graph"]
    assert graph == overlay["dependency_graph"] == current_projection["dependency_graph"]
    edges = [[row["module"],dep] for row in DEPS["modules"] for dep in row["direct_imports"]]
    edges += [[row["module"],dep] for row in targets for dep in row["imports"]]
    assert edges == graph["edges"] and len(edges) == graph["explicit_graph_edge_count"] == 508
    assert graph["project_edge_count"] == sum(dep.startswith("P196.") for _,dep in edges) == 501
    order = graph["topological_order"]
    positions = {module:index for index,module in enumerate(order)}
    assert len(positions) == len(order) == graph["project_node_count"] == 290
    assert set(order) == set(original_map) | set(TARGETS)
    assert all(not dep.startswith("P196.") or positions[dep] < positions[module] for module,dep in edges)
    assert graph["original_provider_count"] == 279 and graph["fresh_modules"] == 11
    assert graph["original_project_edges"] == 481 and graph["original_explicit_edges"] == 488 and graph["fresh_project_edges"] == 20
    assert graph["explicit_graph_node_count"] == graph["runtime_augmented_node_count"] == 292
    assert graph["runtime_augmented_edge_count"] == 509
    assert graph["runtime_only_edge"] == historical["dependency_graph"]["runtime_only_edge"] == ["Std","Lean"]
    assert DEPS["fresh_scope"] == overlay["fresh_scope"]
    assert DEPS["resource_limits"] == overlay["resource_limits"]
    for key,value in overlay["execution_overrides"].items():
        assert MANIFEST["execution"][key] == value, key
    restored_execution = dict(MANIFEST["execution"])
    for key in overlay["execution_overrides"]:
        if key in historical_manifest["execution"]:
            restored_execution[key] = historical_manifest["execution"][key]
        else:
            del restored_execution[key]
    assert restored_execution == historical_manifest["execution"]
    controls_pin = MANIFEST["provenance"]["current_controls"]
    controls = canonical239_exact_json(controls_pin, "selected remaining11/current279 controls")
    assert controls["selection_overlay"] == REMAINING11_SELECTION_PIN and controls["scope"] == overlay["scope"]
    assert controls["basis"]["historical_controls"] == pins["historical_controls"]
    assert controls["selected_targets"] == targets and controls["selected_source_authorities"] == peers
    assert controls["original_restoration"]["selected"] == 279 and controls["original_restoration"]["known_available"] == 285
    assert controls["original_restoration"]["partial_provider"] == pins["partial_provider"]
    assert controls["original_restoration"]["RAW_adapter"] == pins["RAW_adapter"]
    for key in ["runtime_caps","policy","source_parser","transport_overlay","transport_basis","transport_preservation","current277_module_record_projection_R1","current277_terminal_local_path_R2"]:
        assert controls[key] == historical_controls[key], key
    for key in ["legacy_r1_transport","transport_fixture"]:
        assert controls["selected"][key] == historical_controls["selected"][key]
        canonical239_exact_bytes(controls["selected"][key], "unchanged "+key)
    for key in ["runner","validator","registry","workflow_template"]:
        value = canonical239_exact_bytes(controls["selected"][key], "selected "+key)
        assert value == controls["complete_sources"][key].encode("utf-8")
        assert DEPS["selected_current_control_pins"][key] == controls["selected"][key]
    assert DEPS["current_source_control_fragments"] == controls_pin
    assert DEPS["source_inventory"] == MANIFEST["provenance"]["source_inventory"]
    assert DEPS["selection_review"]["current_controls"] == controls_pin
    assert DEPS["selection_review"]["selected_source_reviews"] == peers
    assert DEPS["selection_review"]["source_inventory"] == MANIFEST["provenance"]["source_inventory"]
    assert MANIFEST["provenance"]["scope"] == overlay["scope"]
    assert MANIFEST["provenance"]["selected_source_reviews"] == peers
    assert MANIFEST["provenance"]["current279_original_restoration"] == DEPS["current279_original_restoration"]
    assert DEPS["current279_original_restoration"]["selection_overlay"] == REMAINING11_SELECTION_PIN
    assert DEPS["current279_original_restoration"]["partial_provider"] == pins["partial_provider"]
    assert DEPS["current279_original_restoration"]["RAW_adapter"] == pins["RAW_adapter"]
    assert DEPS["current279_original_restoration"]["selected_originals"] == 279
    assert DEPS["current279_original_restoration"]["known_originals"] == 285
    assert DEPS["current279_remaining11"]["selection_overlay"] == REMAINING11_SELECTION_PIN
    assert DEPS["current279_remaining11"]["scope"] == overlay["scope"]
    files = {pin["path"]:pin for pin in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    for key,filename in [("runner","run_gate.py"),("registry","target-registry.json")]:
        assert same_content(files[overlay["gate_directory"]+filename],controls["selected"][key])
    ready_pin = MANIFEST["provenance"]["READY"]
    assert ready_pin["path"] == overlay["selected_READY_path"] == DEPS["path"]
    assert same_content(files[overlay["gate_directory"]+"dependency-carriers.json"],ready_pin)
    assert canonical239_exact_json(ready_pin, "whole current279 remaining11 READY") == DEPS
    assert DEPS["previous_active_dependency_descriptor"] == pins["historical_READY"]
    restored_descriptor = dict(DEPS)
    for key in overlay["changed_READY_keys"]:
        assert key in historical and key in DEPS
        restored_descriptor[key] = historical[key]
    for key in overlay["added_READY_keys"]:
        assert key not in historical and key in DEPS
        del restored_descriptor[key]
    assert restored_descriptor == historical
    assert DEPS["status"] == "READY_EXACT_ORIGINAL_INPUTS"
    assert DEPS["final_controls_prepared"] is False and DEPS["native_launch_ready"] is False
    assert DEPS["required_pending_modules"] == [] and DEPS["target_source_toolchain_imports"] == []
    CANONICAL279_HISTORICAL277_READY = historical
    current_manifest, current_deps, current_targets = MANIFEST, DEPS, TARGETS
    try:
        MANIFEST, DEPS, TARGETS = historical_manifest, historical, list(historical["selected_target_order"])
        canonical277_direct_retained_forward13_binding()
    finally:
        MANIFEST, DEPS, TARGETS = current_manifest, current_deps, current_targets
    save("remaining11-historical-current277-direct13-validation-scope.json",{
        "status":"EXACT_HISTORICAL13_BINDING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_READY":pins["historical_READY"],"historical_manifest":pins["historical_manifest"],
        "historical_controls":pins["historical_controls"],"historical_targets":historical["selected_target_order"],
        "historical_endpoints":22,"historical_explicit_inputs":313,
        "current_targets":TARGETS,"current_endpoints":20,"current_explicit_inputs":289,
        "historical_execution_claimed_current":False,"historical_originals":277,"current_originals":279})
    save("remaining11-current279-selection-binding.json",{
        "status":"CURRENT279_ORIGINAL_RESTORATION_AND_REMAINING11_SELECTION_BOUND",
        "selection_overlay":REMAINING11_SELECTION_PIN,"partial_provider":pins["partial_provider"],
        "partial_intake":pins["partial_intake"],"RAW_adapter":pins["RAW_adapter"],
        "originals":279,"known_originals":285,"registered_pool":331,
        "targets":TARGETS,"endpoints":20,"full_explicit_inputs":289,
        "minimal_context_nodes":20,"minimal_context_edges":31,"minimal_originals":9,"current6_dependencies":0,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "partial2_not_recompiled_or_replayed":True,"historical_execution_claimed_current":False,
        "source_proof_acceptance_inferred":False})

def canonical279_historical_original_view():
    global DEPS
    current = DEPS
    historical = CANONICAL279_HISTORICAL277_READY
    assert isinstance(historical, dict) and len(historical["modules"]) == 277
    assert current["modules"][:277] == historical["modules"] and len(current["modules"]) == 279
    assert current["archives"][:40] == historical["archives"] and len(current["archives"]) == 41
    assert current["raw_intakes"][:29] == historical["raw_intakes"] and len(current["raw_intakes"]) == 30
    try:
        DEPS = historical
        legacy, prior = canonical277_historical_original_view()
    finally:
        DEPS = current
    save("canonical279-historical277-validation-scope.json",{
        "status":"EXACT_HISTORICAL277_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":277,"current_originals":279,
        "current_mandatory_binding":"remaining11-current279-selection-binding.json",
        "nested_historical274_scope":"canonical277-historical274-validation-scope.json",
        "original_schema_adapter_changed":False})
    return legacy, prior

# R2 source binding; the current279 original selection and all prior controls stay literal.
REMAINING11_TAIL_R2_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c294-remaining11-current279-tail-R2-selection-overlay.json","blob":"19efebe2d56604973653edad18a6c3f88b51520b","bytes":22416,"sha256":"91dd95ea77b8ed8aa5a90928b651aba0207e10f1d6adb4659bce82215e106c01"}

def canonical279_remaining11_tail_R2_binding():
    global MANIFEST, DEPS, TARGETS
    selection = canonical239_exact_json(REMAINING11_TAIL_R2_SELECTION_PIN, "mandatory tail width-four R2 selection")
    assert selection["schema"] == "P196_REMAINING11_CURRENT279_TAIL_WIDTH_FOUR_R2_SELECTION_V1"
    assert selection["scope"] == {"fresh_modules":11,"endpoints":20,"explicit_inputs":289,"original_modules":279,"archives":41,"raw_intakes":30,"reports":2,"registered_pool":331,"minimal_nodes":20,"minimal_edges":31,"minimal_originals":9,"current6_dependencies":0}
    assert selection["known_accepted_originals"] == 285 and selection["selected_restoration_originals"] == 279
    assert selection["registered_pool"] == 331
    pins = selection["pins"]
    historical_manifest = canonical239_exact_json(pins["historical_manifest"], "exact executed retry11 R1 manifest")
    projection = canonical239_exact_json(pins["executed_projection"], "complete executed R1 manifest except files")
    assert {key:value for key,value in historical_manifest.items() if key != "files"} == projection
    assert len(historical_manifest["files"]) == 13659
    assert pins["historical_manifest"]["blob"] == "0f786539c101d945afd374f1b219cb0e35875216"
    parent_files = canonical239_exact_json(pins["parent_files"], "complete fixed C294 parent file bindings")
    parent_delta = canonical239_exact_json(pins["parent_delta"], "complete C294 ancestry and file delta")
    assert isinstance(parent_files, list) and len(parent_files) == 13813
    parent = {row["path"]:row for row in parent_files}
    assert len(parent) == 13813
    assert parent_delta["parent"] == selection["current_candidate_parent"]["commit"] == "6946050cd06320222e3fa3e1a631cdedfdf0d834"
    assert parent_delta["tree"] == selection["current_candidate_parent"]["tree"] == "8fbfd4c65ec6f509880834ff1f33432643db94b9"
    assert parent_delta["ancestry"] == ["e3f2806699dbf68f275679a3ed66f3c8b33fe52e","1324d7a0e285a4860fdcceae8f481632b9d5a4b9"]
    assert parent_delta["complete_parent_count"] == 13813
    assert selection["current_candidate_parent"]["expected_finite_ref"] == parent_delta["ancestry"][0]
    historical_targets = historical_manifest["targets"]
    assert len(historical_targets) == 11
    assert historical_targets[0]["module"] == selection["failed_source_module"] == "P196.Direct196Nongrowth.FourteenCorrelatedTailIncoming"
    assert historical_targets[0]["source"] == pins["old_source"]
    targets = [dict(row) for row in historical_targets]
    targets[0]["source"] = pins["source"]
    assert targets == selection["targets"] == MANIFEST["targets"]
    assert targets[1:] == historical_targets[1:]
    assert [row["audit"] for row in targets] == [row["audit"] for row in historical_targets]
    assert targets[0]["audit"] == pins["audit"]
    assert [row["module"] for row in targets] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 11
    assert sum(len(row["endpoints"]) for row in targets) == 20
    assert MANIFEST["execution"] == projection["execution"]
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 289
    assert MANIFEST["execution"]["accepted_dependency_modules"] == 279
    assert MANIFEST["execution"]["accepted_dependency_source_rebuilds"] == 0
    assert MANIFEST["execution"]["accepted_dependency_kernel_replays"] == 0
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 279
    assert len(DEPS["archives"]) == 41 and len(DEPS["raw_intakes"]) == 30 and len(DEPS["reports"]) == 2
    assert not set(TARGETS) & {row["module"] for row in DEPS["modules"]}
    key = selection["provenance_layer_key"]
    assert key == "remaining11_tail_width_four_R2" and key not in projection["provenance"]
    layer = MANIFEST["provenance"][key]
    assert layer["schema"] == "P196_REMAINING11_CURRENT279_TAIL_R2_ACTUAL_LAYER_V1"
    assert layer["selection_overlay"] == REMAINING11_TAIL_R2_SELECTION_PIN
    assert layer["historical_manifest"] == pins["historical_manifest"]
    assert layer["actual_parent"] == selection["current_candidate_parent"]
    assert layer["source_peer"] == pins["source_peer"] and layer["source_conservation"] == pins["source_conservation"]
    assert layer["selected_source"] == pins["source"] and layer["unchanged_READY"] == pins["unchanged_READY"]
    recovered = dict(MANIFEST)
    del recovered["files"]
    recovered["targets"] = historical_targets
    recovered["provenance"] = dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    assert recovered == projection
    assert MANIFEST["provenance"]["READY"] == pins["unchanged_READY"]
    assert MANIFEST["provenance"]["current_controls"] == pins["historical_controls"]
    assert MANIFEST["provenance"]["source_inventory"] == pins["historical_target_projection"]
    assert canonical239_exact_json(pins["unchanged_READY"], "literal current279 READY") == DEPS
    repair = canonical239_exact_json(pins["source_conservation"], "root exact tail R2 source conservation")
    assert repair["schema"] == "R94_MEASURED_TAIL_INCOMING_R2_SOURCE_REPAIR_V1"
    assert repair["old_source"] == pins["old_source"] and repair["new_source"] == pins["source"]
    assert repair["audit_unchanged"] == pins["audit"]
    assert repair["whole_inverse_exact"] is True and repair["public_headers_literal"] is True
    old_source = canonical239_exact_bytes(pins["old_source"], "preserved R1 failed source").decode("utf-8")
    source = canonical239_exact_bytes(pins["source"], "selected R2 isolated width-four source").decode("utf-8")
    audit = canonical239_exact_bytes(pins["audit"], "unchanged full15 full15 full0 audit").decode("utf-8")
    assert old_source == repair["complete_old_source"] == repair["complete_inverse"]
    assert source == repair["complete_new_source"]
    assert len(source.encode("utf-8")) - len(old_source.encode("utf-8")) == 671
    helper = repair["added_private_helper"]
    assert isinstance(helper, str) and helper and source.count(helper) == 1
    inverse = source.replace(helper, "", 1)
    assert len(repair["replacements"]) == 3
    for operation in reversed(repair["replacements"]):
        assert inverse.count(operation["after"]) == 1
        inverse = inverse.replace(operation["after"], operation["before"], 1)
    assert inverse == old_source
    imports = lambda text: [line[7:].strip() for line in text.splitlines() if line.startswith("import ")]
    options = lambda text: [line for line in text.splitlines() if line.startswith("set_option ")]
    assert imports(source) == imports(old_source) == targets[0]["imports"]
    assert options(source) == options(old_source)
    assert "set_option maxHeartbeats 1000000 in" in options(source)
    peer = canonical239_exact_json(pins["source_peer"], "genuine independent PI68 source repair review")
    assert peer["schema"] == "PI_C294_TAIL_WIDTH_FOUR_R2_INDEPENDENT_REPAIR_REVIEW_V1"
    assert peer["reviewer"] == "proof_inventory" and peer["genuine_independent_review"] is True
    assert peer["check_count"] == 68 and peer["all_checks_pass"] is True
    assert peer["blocking_findings"] == peer["source_corrections"] == peer["audit_corrections"] == []
    assert peer["subject"]["source"] == pins["source"] and peer["subject"]["old_source"] == pins["old_source"]
    assert peer["subject"]["audit"] == pins["audit"]
    assert all(peer["subject"]["conservation"][item] == pins["source_conservation"][item] for item in ["blob","bytes","sha256"])
    assert peer["explicit_inputs"] == [15,15,0] and len(peer["complete_public_headers"]) == 3
    for row in peer["complete_public_headers"]:
        assert row["header"] in source and row["header"] in old_source
        assert "#print axioms Direct196Nongrowth.FourteenCorrelatedTailIncoming."+row["name"] in audit
    closure = canonical239_exact_json(pins["failure_closure"], "permanently closed retry11 original custody")
    assert closure["state"] == "PERMANENTLY_CLOSED_ONE_ORIGINAL"
    assert closure["candidate"] == selection["old_executed_candidate"]
    assert closure["run_id"] == 52419208800 and closure["job_id"] == 162150541040 and closure["attempt"] == 1
    assert closure["evidence_commit"] == "e3f2806699dbf68f275679a3ed66f3c8b33fe52e"
    assert closure["original_invocations"] == 1 and closure["no_reacquisition"] is True
    assert closure["original"] == repair["measured_original"] and pins["failure_closure"] == repair["permanent_closure"]
    assert repair["measured_failure"]["accepted_modules"] == 0 and repair["measured_failure"]["later_modules_not_run"] == 10
    controls_pin = layer["control_layer"]
    controls = canonical239_exact_json(controls_pin, "selected R2 source binding controls")
    assert controls["schema"] == "P196_REMAINING11_CURRENT279_TAIL_R2_CONTROLS_V1"
    assert controls["selection_overlay"] == REMAINING11_TAIL_R2_SELECTION_PIN
    assert controls["scope"] == selection["scope"] and controls["selected_targets"] == targets
    assert controls["historical_controls"] == pins["historical_controls"]
    assert controls["unchanged_READY"] == pins["unchanged_READY"] and controls["unchanged_registry"] == pins["unchanged_registry"]
    assert controls["source_peer"] == pins["source_peer"]
    old_controls = canonical239_exact_json(pins["historical_controls"], "literal old controls source conservation")
    old_runner = canonical239_exact_bytes(pins["historical_runner"], "literal prior runner").decode("utf-8")
    old_validator = canonical239_exact_bytes(pins["historical_validator"], "literal prior validator").decode("utf-8")
    old_workflow = canonical239_exact_bytes(pins["historical_workflow_template"], "literal prior workflow template").decode("utf-8")
    assert old_controls["complete_sources"]["runner"] == old_runner
    assert old_controls["complete_sources"]["validator"] == old_validator
    assert old_controls["complete_sources"]["workflow_template"] == old_workflow
    for name in ["addition_template","addition","validator","runner","workflow_template"]:
        assert canonical239_exact_bytes(controls["selected"][name], "R2 "+name).decode("utf-8") == controls["complete_sources"][name]
    addition = controls["complete_sources"]["addition"]
    addition_template = controls["complete_sources"]["addition_template"]
    marker = "__R2_" + "SELECTION_PIN_JSON__"
    assert addition_template.count(marker) == 1
    rendered = addition_template.replace(marker,json.dumps(REMAINING11_TAIL_R2_SELECTION_PIN,separators=(",",":")),1)
    assert rendered == addition
    validator = old_validator + addition
    assert validator == controls["complete_sources"]["validator"]
    before_entry = "\n    try:\n        canonical279_remaining11_binding()\n        globals()[args.stage]()"
    after_entry = "\n    try:\n        canonical279_remaining11_tail_R2_binding()\n        globals()[args.stage]()"
    assert old_runner.count(before_entry) == 1 and old_runner.count(old_validator) == 1
    expected_runner = old_runner.replace(before_entry,after_entry,1).replace(old_validator,validator,1)
    assert expected_runner == controls["complete_sources"]["runner"]
    assert old_workflow.count(pins["old_source"]["path"]) == 1
    assert old_workflow.replace(pins["old_source"]["path"],pins["source"]["path"],1) == controls["complete_sources"]["workflow_template"]
    for name in ["runtime_caps","policy","source_parser","transport_overlay","transport_basis","transport_preservation","current277_module_record_projection_R1","current277_terminal_local_path_R2","original_restoration"]:
        assert controls[name] == old_controls[name], name
    files = {row["path"]:row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    gate = selection["gate_directory"]
    runner_alias = gate+"run_gate.py"
    manifest_alias = gate+"gate_manifest.json"
    workflow_alias = ".github/workflows/serotine94-ten-seventeen-one.yml"
    same_content = lambda left,right: all(left[item] == right[item] for item in ["blob","bytes","sha256"])
    assert same_content(files[runner_alias],controls["selected"]["runner"])
    assert same_content(files[gate+"target-registry.json"],pins["unchanged_registry"])
    assert same_content(files[gate+"dependency-carriers.json"],pins["unchanged_READY"])
    for row in historical_manifest["files"]:
        if row["path"] == runner_alias:
            assert same_content(files[row["path"]],controls["selected"]["runner"])
        else:
            assert files[row["path"]] == row
    for row in parent_files:
        if row["path"] not in [runner_alias,manifest_alias,workflow_alias]:
            assert files[row["path"]] == row
    for row in targets:
        assert parent[row["source"]["path"]] == row["source"]
        assert parent[row["audit"]["path"]] == row["audit"]
    assert files[REMAINING11_TAIL_R2_SELECTION_PIN["path"]] == REMAINING11_TAIL_R2_SELECTION_PIN
    assert files[controls_pin["path"]] == controls_pin
    for pin in list(controls["selected"].values()) + list(pins.values()):
        assert files[pin["path"]] == pin
    assert layer["selected_workflow_template"] == controls["selected"]["workflow_template"]
    current_manifest, current_deps, current_targets = MANIFEST, DEPS, TARGETS
    try:
        MANIFEST = historical_manifest
        canonical279_remaining11_binding()
    finally:
        MANIFEST, DEPS, TARGETS = current_manifest, current_deps, current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    save("remaining11-tail-width-four-R2-selection-binding.json",{
        "status":"EXACT_R2_SOURCE_BOUND_AFTER_LITERAL_HISTORICAL_RETRY11_VALIDATION",
        "selection":REMAINING11_TAIL_R2_SELECTION_PIN,"controls":controls_pin,
        "historical_manifest":pins["historical_manifest"],"unchanged_READY":pins["unchanged_READY"],
        "old_source":pins["old_source"],"selected_source":pins["source"],"unchanged_audit":pins["audit"],
        "source_peer":pins["source_peer"],"prior_original_closed":pins["failure_closure"],
        "targets":TARGETS,"endpoints":20,"full_explicit_inputs":289,
        "selected_originals":279,"known_originals":285,"registry_pool":331,
        "new_originals":0,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "historical_source_selected_for_compile":False,"source_review_is_native_acceptance":False})


# Current283/remaining7: exact original four-prefix restoration, source-only private-binder repair.
REMAINING7_CURRENT283_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c300-remaining7-current283-selection-overlay.json","blob":"3423b09521cdad80a24a646ae2eaf9b7c83a8038","bytes":131118,"sha256":"bc56274e8563ff47c15eb437dc2a40cc1973df0b76df2cd935afe9ef6fc814ee"}
def canonical283_historical279_original_view():
    global DEPS
    current = DEPS
    selection = canonical239_exact_json(REMAINING7_CURRENT283_SELECTION_PIN, "current283 original selection")
    historical = canonical239_exact_json(selection["pins"]["old_READY"], "exact executed current279 READY")
    assert current["modules"][:279] == historical["modules"] and len(current["modules"]) == 283
    assert current["archives"][:41] == historical["archives"] and len(current["archives"]) == 42
    assert current["raw_intakes"][:30] == historical["raw_intakes"] and len(current["raw_intakes"]) == 31
    assert current["reports"] == historical["reports"] and len(current["reports"]) == 2
    try:
        DEPS = historical
        legacy, prior = canonical279_historical_original_view()
    finally:
        DEPS = current
    assert DEPS is current
    save("canonical283-historical279-validation-scope.json",{
        "status":"LITERAL_CURRENT279_VALIDATION_ON_ITS_AUTHENTICATED_HISTORICAL_VIEW",
        "historical_originals":279,"current_originals":283,
        "historical_current_state":False,"mandatory_current_binding":"remaining7-current283-selection-binding.json",
        "original_schema_adapter_changed":False,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    return legacy, prior

def canonical283_remaining7_binding():
    global MANIFEST, DEPS, TARGETS
    selection = canonical239_exact_json(REMAINING7_CURRENT283_SELECTION_PIN, "mandatory current283 remaining7 selection")
    assert selection["schema"] == "P196_REMAINING7_CURRENT283_ORIGINAL4_PRIVATE_BINDER_SELECTION_V1"
    scope = {"fresh_modules":7,"endpoints":9,"explicit_inputs":148,"original_modules":283,
             "archives":42,"raw_intakes":31,"reports":2,"registered_pool":331,
             "minimal_nodes":20,"minimal_edges":31,"minimal_originals":13,"current6_dependencies":0}
    assert selection["scope"] == scope
    assert selection["known_originals"] == 289 and selection["selected_originals"] == 283
    assert selection["registered_pool"] == 331 and selection["accepted_prefix_count"] == 4
    pins = selection["pins"]
    historical_manifest = canonical239_exact_json(pins["old_manifest"], "whole executed R2 manifest")
    historical_ready = canonical239_exact_json(pins["old_READY"], "whole executed current279 READY")
    assert pins["old_manifest"]["blob"] == "55d25ef7e2af602ac94f6907d6844da47ff1e7e2"
    assert pins["old_READY"]["blob"] == "dfbed508b088157d529eb40dcad0d9e105690f2b"
    assert len(historical_manifest["targets"]) == 11 and len(historical_ready["modules"]) == 279
    assert historical_manifest["execution"]["full_explicit_audit_arguments"] == 289
    old_targets = historical_manifest["targets"]
    targets = [dict(row) for row in old_targets[4:]]
    targets[0]["source"] = pins["source"]
    assert targets == selection["targets"] == MANIFEST["targets"]
    assert targets[1:] == old_targets[5:]
    assert [row["audit"] for row in targets] == [row["audit"] for row in old_targets[4:]]
    assert [row["module"] for row in targets] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 7
    assert sum(len(row["endpoints"]) for row in targets) == 9
    assert selection["full_argument_counts"] == [[15],[11,35],[19],[7,15],[18],[9],[19]]
    assert sum(sum(row) for row in selection["full_argument_counts"]) == 148
    assert targets[0]["module"] == "P196.Direct196Nongrowth.SixZeroEighteenThreeOlderIncoming"
    assert pins["source"]["blob"] == "b1c284ad7440dce413c175b0fbfb5ab4aa8891bc"
    assert targets[0]["audit"] == pins["audit"]

    provider = canonical239_exact_json(pins["partial_provider"], "four exact accepted originals")
    raw_adapter = canonical239_exact_json(pins["RAW_adapter"], "selected partial4 original RAW adapter")
    intake = canonical239_exact_json(pins["root_intake"], "root exact original intake158")
    peer = canonical239_exact_json(pins["independent_intake"], "genuine independent partial4 intake review")
    assert peer["schema"] == "R94_C299_R2_PARTIAL4_GENUINE_INDEPENDENT_INTAKE_V1"
    assert peer["reviewer"] == "proof_inventory" and peer["genuine_independent_intake"] is True
    assert peer["check_count"] == 430 and peer["all_checks_pass"] is True
    assert peer["blocking_findings"] == peer["source_corrections"] == peer["audit_corrections"] == []
    assert peer["provider"] == pins["partial_provider"] and peer["selected_RAW"] == pins["RAW_adapter"]
    assert peer["root_author_intake"] == pins["root_intake"]
    assert len(selection["independent_intake_assertions"]) >= 8
    for obligation in selection["independent_intake_assertions"]:
        value = peer
        for key in obligation["path"]:
            value = value[key]
        assert value == obligation["value"], obligation["label"]
    assert intake["all_checks_pass"] is True and intake["check_count"] == 158
    assert intake["candidate"] == provider["candidate"] == selection["executed_candidate"]
    assert intake["candidate"] == "64a9f790887d591f3e540e00d60fd030ba694a00"
    assert intake["run_id"] == provider["run_id"] == 52428343469
    assert intake["job_id"] == provider["job_id"] == 162181327526
    assert intake["attempt"] == provider["attempt"] == 1
    assert provider["counts"]["new_successes"] == 4
    assert provider["counts"]["selected_restored_originals"] == 279
    assert provider["counts"]["selected_restored_plus_new_successes"] == 283
    assert provider["counts"]["current_managed_accepted"] == 289
    assert provider["counts"]["endpoints"] == 11 and provider["counts"]["full_explicit_inputs"] == 141
    assert provider["counts"]["unaccepted_remaining11_targets"] == 7
    assert raw_adapter["provider"] == pins["partial_provider"]
    assert raw_adapter["intake"] == pins["root_intake"]
    assert raw_adapter["selected_originals"] == 283 and raw_adapter["known_managed_originals"] == 289
    assert raw_adapter["registered_pool_at_candidate"] == 331
    assert raw_adapter["accepted_proof_processes"] == 0 and raw_adapter["opaque_archive_reads"] == 0
    new_rows = raw_adapter["restoration_descriptors"]
    assert len(new_rows) == 4 and [row["module"] for row in new_rows] == [row["module"] for row in old_targets[:4]]
    assert peer["restoration_descriptors"] == new_rows
    assert peer["accepted_module_names"] == [row["module"] for row in new_rows]
    assert [row["module"] for row in new_rows] == selection["new_original_modules"]
    for row, old_target in zip(new_rows, old_targets[:4]):
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"
        assert row["selected_source"] == old_target["source"] and row["selected_audit"] == old_target["audit"]
        assert row["direct_imports"] == old_target["imports"]
        assert row["raw_provenance"]["endpoints"] == old_target["endpoints"]
        assert row["raw_provenance"]["kind"] == "partial94"
        assert row["raw_provenance"]["source_commit"] == selection["executed_candidate"]
        assert row["raw_provenance"]["run_id"] == 52428343469 and row["raw_provenance"]["attempt"] == 1
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["registry_admission_claim"] is False
        assert row["source"]["bytes"] == old_target["source"]["bytes"] and row["source"]["sha256"] == old_target["source"]["sha256"]
        assert row["object"]["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}",row["object"]["sha256"])
        assert row["restoration_authority"] == pins["root_intake"]
    assert DEPS["modules"] == historical_ready["modules"] + new_rows
    assert DEPS["archives"] == historical_ready["archives"] + [raw_adapter["archive"]]
    assert DEPS["raw_intakes"] == historical_ready["raw_intakes"] + [raw_adapter["raw_intake"]]
    assert DEPS["reports"] == historical_ready["reports"] and len(DEPS["reports"]) == 2
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 283
    assert len(DEPS["archives"]) == 42 and len(DEPS["raw_intakes"]) == 31
    assert DEPS["original_current_accepted_total"] == 331
    assert not DEPS["required_pending_modules"]
    bindings = {row["module"]:row for row in DEPS["modules"]}
    assert len(bindings) == 283 and not set(TARGETS) & set(bindings)
    assert DEPS["conserved_original_restore_roots"] == historical_ready["requested_roots"]
    assert len(DEPS["conserved_original_restore_roots"]) == 85
    fresh = sorted({dep for row in targets for dep in row["imports"] if dep not in TARGETS and dep not in {"Std","Lean"}})
    requested = sorted(set(historical_ready["requested_roots"]) | set(fresh) | set(selection["new_original_modules"]))
    assert requested == selection["requested_roots"] == DEPS["requested_roots"] and len(requested) == 89
    assert fresh == DEPS["fresh_import_roots"]
    reached = set()
    todo = list(requested)
    while todo:
        module = todo.pop()
        if module in reached:
            continue
        assert module in bindings
        reached.add(module)
        todo.extend(dep for dep in bindings[module]["direct_imports"] if dep.startswith("P196."))
    assert reached == set(bindings)
    kinds = {kind:sum(row["acceptance_kind"] == kind for row in bindings.values()) for kind in historical_ready["actual_current_kind_counts"]}
    assert kinds == DEPS["actual_current_kind_counts"]
    assert kinds["RAW_OFFICIAL_CHECKER_RECEIPTS"] == 115 and kinds["LEGACY_ORIGINAL_ACCEPTED"] == 166
    assert kinds["ORIGINAL_CANONICAL_REPORT"] == 2
    assert all(kinds[kind] == 0 for kind in ["ORIGINAL_COMPILED_IMPORT_CACHE","ISOLATED_ACCEPTANCE","original_history_native_ledger"])
    assert DEPS["accepted_dependency_rebuilds"] == DEPS["accepted_dependency_replays"] == 0

    repair = canonical239_exact_json(pins["repair_conservation"], "one-byte private-binder repair")
    repair_peer = canonical239_exact_json(pins["repair_peer"], "genuine VR66 repair review")
    assert repair["schema"] == "R94_C299_SIX_ZERO_EIGHTEEN_PRIVATE_BINDER_R1_V1"
    assert repair["original_source"] == old_targets[4]["source"]
    assert repair["repaired_source"] == pins["source"] and repair["unchanged_audit"] == pins["audit"]
    source = canonical239_exact_bytes(pins["source"], "selected SixZeroEighteen source").decode("utf-8")
    old_source = canonical239_exact_bytes(old_targets[4]["source"], "literal prior SixZeroEighteen source").decode("utf-8")
    audit = canonical239_exact_bytes(pins["audit"], "unchanged full15 audit").decode("utf-8")
    operation = repair["edit"]
    assert operation["inserted_bytes"] == 1 and operation["inverse_exact"] is True
    assert old_source.count(operation["before"]) == source.count(operation["after"]) == 1
    assert old_source.replace(operation["before"],operation["after"],1) == source
    assert source.replace(operation["after"],operation["before"],1) == old_source
    assert len(source.encode("utf-8")) == len(old_source.encode("utf-8")) + 1
    assert all(repair["preservation"].values())
    assert repair_peer["schema"] == "SIX_ZERO_EIGHTEEN_PRIVATE_BINDER_GENUINE_BOUNDED_REVIEW66_V1"
    assert repair_peer["reviewer"] == "/root/verification_route" and repair_peer["genuine_independent_review"] is True
    assert repair_peer["check_count"] == 66 and repair_peer["all_checks_pass"] is True
    assert repair_peer["blocking_findings"] == repair_peer["source_corrections"] == []
    assert repair_peer["selected_source"] == pins["source"] and repair_peer["unchanged_audit"]["blob"] == pins["audit"]["blob"]
    assert repair_peer["root_conservation"]["blob"] == pins["repair_conservation"]["blob"]
    assert repair_peer["controller_or_scope_changed"] is False
    closure = canonical239_exact_json(pins["failure_closure"], "permanently closed R2 original")
    assert closure["status"] == "PERMANENTLY_CLOSED_ONE_ORIGINAL"
    assert closure["candidate"] == selection["executed_candidate"]
    assert closure["run"] == 52428343469 and closure["job"] == 162181327526 and closure["attempt"] == 1
    assert closure["original_endpoint_calls"] == 1 and closure["no_reacquisition"] is True
    assert provider["closure"] == pins["failure_closure"] == repair["failed_native"]["closure"]

    key = "remaining7_current283"
    assert key not in historical_manifest["provenance"]
    layer = MANIFEST["provenance"][key]
    assert layer["schema"] == "P196_REMAINING7_CURRENT283_ACTUAL_LAYER_V1"
    assert layer["selection_overlay"] == REMAINING7_CURRENT283_SELECTION_PIN
    assert layer["historical_manifest"] == pins["old_manifest"]
    assert layer["actual_parent"] == selection["fixed_candidate_parent"]
    assert layer["partial_provider"] == pins["partial_provider"] and layer["independent_intake"] == pins["independent_intake"]
    assert layer["repair_peer"] == pins["repair_peer"] and layer["source"] == pins["source"]
    assert layer["scope"] == scope
    controls_pin = layer["controls"]
    controls = canonical239_exact_json(controls_pin, "current283 remaining7 source controls")
    assert controls["schema"] == "P196_REMAINING7_CURRENT283_CONTROLS_V1"
    assert controls["selection_overlay"] == REMAINING7_CURRENT283_SELECTION_PIN
    assert controls["scope"] == scope and controls["targets"] == targets
    assert controls["old_controls"] == pins["old_controls"]
    assert controls["originals_basis"] == pins["old_READY"]
    assert controls["repair_peer"] == pins["repair_peer"] and controls["independent_intake"] == pins["independent_intake"]
    expected_ready = dict(historical_ready)
    expected_ready["modules"] = historical_ready["modules"] + new_rows
    expected_ready["archives"] = historical_ready["archives"] + [raw_adapter["archive"]]
    expected_ready["raw_intakes"] = historical_ready["raw_intakes"] + [raw_adapter["raw_intake"]]
    assert sorted(controls["READY_replacements"]) == selection["READY_replace_keys"]
    assert not set(controls["READY_replacements"]) & {"modules","archives","raw_intakes","reports"}
    expected_ready.update(controls["READY_replacements"])
    expected_ready["current283_remaining7"] = dict(expected_ready["current283_remaining7"])
    assert "controls" not in expected_ready["current283_remaining7"]
    expected_ready["current283_remaining7"]["controls"] = controls_pin
    assert expected_ready == DEPS
    assert canonical239_exact_json(layer["READY"], "exact selected current283 READY") == DEPS
    assert MANIFEST["provenance"]["READY"] == layer["READY"]
    assert MANIFEST["provenance"]["current_controls"] == controls_pin
    assert MANIFEST["provenance"]["source_inventory"] == controls["selected"]["target_projection"]
    assert MANIFEST["execution"] == selection["execution"]
    assert MANIFEST["execution"]["native_targets"] == MANIFEST["execution"]["official_target_replays"] == 7
    assert MANIFEST["execution"]["accepted_dependency_modules"] == 283
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 148
    for name in ["maximum_address_space_bytes","stack_bytes","per_stage_wall_seconds","affinity_cpus","lean_threads",
                 "accepted_dependency_source_rebuilds","accepted_dependency_kernel_replays","project_lake_build_commands","canonical_verifier_commands"]:
        assert MANIFEST["execution"][name] == historical_manifest["execution"][name], name
    for name in ["runtime","policy","source_parser","verification_scope","canonical_active_integration","base_commit","finite_branch","pending_later_targets","evidence_publication"]:
        assert MANIFEST[name] == historical_manifest[name], name
    recovered = dict(MANIFEST)
    recovered["targets"] = historical_manifest["targets"]
    recovered["execution"] = historical_manifest["execution"]
    recovered["files"] = historical_manifest["files"]
    recovered["provenance"] = dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    assert set(layer["old_provenance_preimages"]) == set(selection["changed_provenance_fields"])
    for name,value in layer["old_provenance_preimages"].items():
        assert value == historical_manifest["provenance"][name]
        recovered["provenance"][name] = value
    assert recovered == historical_manifest
    old_controls = canonical239_exact_json(pins["old_controls"], "literal executed R2 source controls")
    for name in ["runtime_caps","policy","source_parser","transport_overlay","transport_basis","transport_preservation",
                 "current277_module_record_projection_R1","current277_terminal_local_path_R2"]:
        assert controls[name] == old_controls[name], name
    conservation = canonical239_exact_json(controls["code_conservation"], "complete runner and workflow inverse")
    assert conservation["old_runner"] == pins["old_runner"] and conservation["old_workflow"] == pins["old_workflow"]
    for name in ["addition_template","addition","validator","runner","workflow_template","registry"]:
        assert canonical239_exact_bytes(controls["selected"][name], "current283 "+name).decode("utf-8") == controls["complete_sources"][name]
    template = controls["complete_sources"]["addition_template"]
    marker = "__CURRENT283_" + "SELECTION_PIN_JSON__"
    assert template.count(marker) == 1
    assert template.replace(marker,json.dumps(REMAINING7_CURRENT283_SELECTION_PIN,separators=(",",":")),1) == controls["complete_sources"]["addition"]
    for label,before_pin,after_text in [
        ("runner",pins["old_runner"],controls["complete_sources"]["runner"]),
        ("workflow",pins["old_workflow"],controls["complete_sources"]["workflow_template"])]:
        before_text = canonical239_exact_bytes(before_pin,"literal "+label+" basis").decode("utf-8")
        text = before_text
        for edit in conservation[label+"_edits"]:
            assert text.count(edit["before"]) == 1
            text = text.replace(edit["before"],edit["after"],1)
        assert text == after_text
        for edit in reversed(conservation[label+"_edits"]):
            assert text.count(edit["after"]) == 1
            text = text.replace(edit["after"],edit["before"],1)
        assert text == before_text
    assert len(conservation["protected_function_bodies"]) == 58
    assert conservation["proof_loop"]["bytes"] == 3310
    assert conservation["proof_loop"]["sha256"] == "57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10"
    assert controls["complete_sources"]["runner"].count(conservation["proof_loop"]["source"]) == 1
    files = {row["path"]:row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    gate = selection["gate_directory"]
    same_pin = lambda a,b: all(a[name] == b[name] for name in ["blob","bytes","sha256"])
    for alias,name in [("run_gate.py","runner"),("target-registry.json","registry")]:
        assert same_pin(files[gate+alias],controls["selected"][name])
    assert same_pin(files[gate+"dependency-carriers.json"],layer["READY"])
    assert gate+"gate_manifest.json" not in files and selection["workflow_alias"] not in files
    changed_aliases = {gate+"run_gate.py",gate+"target-registry.json",gate+"dependency-carriers.json"}
    for row in historical_manifest["files"]:
        if row["path"] not in changed_aliases:
            assert files[row["path"]] == row
    for pin in [REMAINING7_CURRENT283_SELECTION_PIN,controls_pin,layer["READY"],controls["code_conservation"]]+list(controls["selected"].values())+list(pins.values()):
        assert files[pin["path"]] == pin
    for row in targets:
        assert files[row["source"]["path"]] == row["source"] and files[row["audit"]["path"]] == row["audit"]
    assert layer["selected_workflow_template"] == controls["selected"]["workflow_template"]
    current_manifest, current_deps, current_targets = MANIFEST, DEPS, TARGETS
    try:
        MANIFEST, DEPS, TARGETS = historical_manifest, historical_ready, [row["module"] for row in old_targets]
        canonical279_remaining11_tail_R2_binding()
    finally:
        MANIFEST, DEPS, TARGETS = current_manifest, current_deps, current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    save("remaining7-current283-selection-binding.json",{
        "status":"CURRENT283_REMAINING7_BOUND_AFTER_LITERAL_EXECUTED_R2_VALIDATION",
        "selection":REMAINING7_CURRENT283_SELECTION_PIN,"controls":controls_pin,"READY":layer["READY"],
        "historical_manifest":pins["old_manifest"],"historical_READY":pins["old_READY"],
        "partial_provider":pins["partial_provider"],"independent_intake":pins["independent_intake"],
        "source":pins["source"],"repair_peer":pins["repair_peer"],"closed_original":pins["failure_closure"],
        "targets":TARGETS,"endpoints":9,"full_explicit_inputs":148,"selected_originals":283,
        "known_originals":289,"registry_pool":331,"new_originals":4,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"historical_source_selected_for_compile":False})

# Current284/remaining6: retain the exact one accepted original and the complete prior current283 view.
REMAINING6_CURRENT284_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c305-remaining6-current284-selection-overlay.json","blob":"95d7b489f14e8e6ff5d96e295e5e7056a03203ae","bytes":145594,"sha256":"f771441293ad4aaf58be78d6e494ce303d1767802f1778e84ad48befafd57072"}
def canonical284_historical283_original_view():
    global DEPS
    current = DEPS
    selection = canonical239_exact_json(REMAINING6_CURRENT284_SELECTION_PIN, "current284 original selection")
    historical = canonical239_exact_json(selection["pins"]["old_READY"], "exact executed current283 READY")
    assert current["modules"][:283] == historical["modules"] and len(current["modules"]) == 284
    assert current["archives"][:42] == historical["archives"] and len(current["archives"]) == 43
    assert current["raw_intakes"][:31] == historical["raw_intakes"] and len(current["raw_intakes"]) == 32
    assert current["reports"] == historical["reports"] and len(current["reports"]) == 2
    try:
        DEPS = historical
        legacy, prior = canonical283_historical279_original_view()
    finally:
        DEPS = current
    assert DEPS is current
    save("canonical284-historical283-validation-scope.json",{
        "status":"LITERAL_CURRENT283_VALIDATION_ON_ITS_AUTHENTICATED_HISTORICAL_VIEW",
        "historical_originals":283,"current_originals":284,
        "historical_current_state":False,"mandatory_current_binding":"remaining6-current284-selection-binding.json",
        "original_schema_adapter_changed":False,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    return legacy, prior

def canonical284_remaining6_binding():
    global MANIFEST, DEPS, TARGETS
    selection = canonical239_exact_json(REMAINING6_CURRENT284_SELECTION_PIN, "mandatory current284 remaining6 selection")
    assert selection["schema"] == "P196_REMAINING6_CURRENT284_ORIGINAL1_MEASURED_REPAIR_SELECTION_V1"
    scope = {"fresh_modules":6,"endpoints":8,"explicit_inputs":133,"original_modules":284,
             "archives":43,"raw_intakes":32,"reports":2,"registered_pool":331,
             "minimal_nodes":20,"minimal_edges":31,"minimal_originals":14,"current6_dependencies":0}
    assert selection["scope"] == scope
    assert selection["known_originals"] == 290 and selection["selected_originals"] == 284
    assert selection["registered_pool"] == 331 and selection["accepted_prefix_count"] == 1
    pins = selection["pins"]
    historical_manifest = canonical239_exact_json(pins["old_manifest"], "whole executed current283 manifest")
    historical_ready = canonical239_exact_json(pins["old_READY"], "whole executed current283 READY")
    assert pins["old_manifest"]["blob"] == "c4c7ee7808ae4749d768709e40391e070859ed3b"
    assert pins["old_READY"]["blob"] == "352f3ca9f2be815528a02a96bc4eddd4241f2d42"
    assert len(historical_manifest["targets"]) == 7 and len(historical_ready["modules"]) == 283
    projection = canonical239_exact_json(pins["old_manifest_projection"], "exact compact executed-M projection")
    assert projection["whole_manifest"] == pins["old_manifest"] and projection["whole_input_read"] is True
    assert set(projection["top_level"]) == set(historical_manifest) - {"files","provenance"}
    for name,value in projection["top_level"].items():
        assert historical_manifest[name] == value, name
    assert set(projection["provenance_selected"]) | set(projection["provenance_other_exact_field_identities"]) == set(historical_manifest["provenance"])
    for name,value in projection["provenance_selected"].items():
        assert historical_manifest["provenance"][name] == value, name
    for name,identity in projection["provenance_other_exact_field_identities"].items():
        value=(json.dumps(historical_manifest["provenance"][name],ensure_ascii=False,indent=2)+"\n").encode("utf-8")
        assert len(value)==identity["canonical_bytes"] and sha(value)==identity["canonical_sha256"], name
    assert len(historical_manifest["files"]) == projection["file_count"]
    files_bytes=(json.dumps(historical_manifest["files"],ensure_ascii=False,indent=2)+"\n").encode("utf-8")
    assert sha(files_bytes)==projection["file_canonical_sha256"]
    assert historical_manifest["execution"]["full_explicit_audit_arguments"] == 148
    old_targets = historical_manifest["targets"]
    targets = [dict(row) for row in old_targets[1:]]
    targets[0]["source"] = pins["source"]
    assert targets == selection["targets"] == MANIFEST["targets"]
    assert targets[1:] == old_targets[2:]
    assert [row["audit"] for row in targets] == [row["audit"] for row in old_targets[1:]]
    assert [row["module"] for row in targets] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 6
    assert sum(len(row["endpoints"]) for row in targets) == 8
    assert selection["full_argument_counts"] == [[11,35],[19],[7,15],[18],[9],[19]]
    assert sum(sum(row) for row in selection["full_argument_counts"]) == 133
    assert targets[0]["module"] == "P196.Direct196Nongrowth.ThreeFourNineTwoOlderIncoming"
    assert pins["source"]["blob"] == "0f93aff4fe580e4f0fa7833a0a7c6aea9184bedf"
    assert targets[0]["audit"] == pins["audit"]

    provider = canonical239_exact_json(pins["partial_provider"], "one exact accepted original")
    raw_adapter = canonical239_exact_json(pins["RAW_adapter"], "selected partial1 original RAW adapter")
    intake = canonical239_exact_json(pins["root_intake"], "root exact original intake114")
    peer = canonical239_exact_json(pins["independent_intake"], "genuine independent partial1 intake review")
    assert peer["reviewer"] in ["proof_inventory","/root/proof_inventory"]
    assert peer["schema"] == "R94_C305_REMAINING7_PARTIAL1_INDEPENDENT_REVIEW_V1"
    assert peer["genuine_independent_review"] is True and peer["all_checks_pass"] is True
    assert peer["blocking_findings"] == peer["subject_corrections"] == []
    assert peer["subjects"]["provider"] == pins["partial_provider"]
    assert peer["subjects"]["raw_adapter"] == pins["RAW_adapter"]
    assert peer["subjects"]["root_intake"] == pins["root_intake"]
    assert peer["subjects"]["manifest"] == pins["old_manifest"]
    assert peer["counts"]["selected_after_addition"] == 284 and peer["counts"]["known_after_addition"] == 290
    assert [peer["counts"][key] for key in ["remaining_modules","remaining_endpoints","remaining_explicit_inputs"]] == [6,8,133]
    assert len(selection["independent_intake_assertions"]) >= 8
    assert {row["label"] for row in selection["independent_intake_assertions"]} >= {
        "schema","reviewer","genuine","pass","provider","RAW","root_intake","restoration_descriptors"}
    for obligation in selection["independent_intake_assertions"]:
        value = peer
        for key in obligation["path"]:
            value = value[key]
        assert value == obligation["value"], obligation["label"]
    assert intake["all_checks_pass"] is True and intake["check_count"] == 114
    assert intake["candidate"] == provider["candidate"] == selection["executed_candidate"]
    assert intake["candidate"] == "37856434bf95fb2c07cca49e16008528818f0bc8"
    assert intake["run_id"] == provider["run_id"] == 52439454991
    assert intake["job_id"] == provider["job_id"] == 162218605682
    assert intake["attempt"] == provider["attempt"] == 1
    assert provider["counts"]["new_successes"] == 1
    assert provider["counts"]["selected_restored_originals"] == 283
    assert provider["counts"]["selected_restored_plus_new_successes"] == 284
    assert provider["counts"]["current_managed_accepted"] == 290
    assert provider["counts"]["endpoints"] == 1 and provider["counts"]["full_explicit_inputs"] == 15
    assert provider["counts"]["unaccepted_remaining7_targets"] == 6
    assert provider["independent_intake"] is None and raw_adapter["independent_intake"] is None
    assert raw_adapter["provider"] == pins["partial_provider"] and raw_adapter["intake"] == pins["root_intake"]
    assert raw_adapter["selected_originals"] == 284 and raw_adapter["known_managed_originals"] == 290
    assert raw_adapter["registered_pool_at_candidate"] == 331
    assert raw_adapter["accepted_proof_processes"] == raw_adapter["original_endpoint_calls"] == raw_adapter["opaque_archive_reads"] == 0
    new_rows = raw_adapter["restoration_descriptors"]
    assert peer["restoration_descriptors"] == new_rows and peer["accepted_modules"] == provider["modules"]
    assert len(new_rows) == 1 and [row["module"] for row in new_rows] == [old_targets[0]["module"]]
    assert [row["module"] for row in new_rows] == selection["new_original_modules"]
    for row, old_target in zip(new_rows, old_targets[:1]):
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"
        assert row["selected_source"] == old_target["source"] and row["selected_audit"] == old_target["audit"]
        assert row["direct_imports"] == old_target["imports"]
        assert row["raw_provenance"]["endpoints"] == old_target["endpoints"]
        assert row["raw_provenance"]["kind"] == "partial94"
        assert row["raw_provenance"]["source_commit"] == selection["executed_candidate"]
        assert row["raw_provenance"]["run_id"] == 52439454991 and row["raw_provenance"]["attempt"] == 1
        assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
        assert row["registry_admission_claim"] is False
        assert row["source"]["bytes"] == old_target["source"]["bytes"] and row["source"]["sha256"] == old_target["source"]["sha256"]
        assert row["object"]["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}",row["object"]["sha256"])
        assert row["restoration_authority"] == pins["root_intake"]
    assert DEPS["modules"] == historical_ready["modules"] + new_rows
    assert DEPS["archives"] == historical_ready["archives"] + [raw_adapter["archive"]]
    assert DEPS["raw_intakes"] == historical_ready["raw_intakes"] + [raw_adapter["raw_intake"]]
    assert DEPS["reports"] == historical_ready["reports"] and len(DEPS["reports"]) == 2
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 284
    assert len(DEPS["archives"]) == 43 and len(DEPS["raw_intakes"]) == 32
    assert DEPS["original_current_accepted_total"] == 331 and not DEPS["required_pending_modules"]
    bindings = {row["module"]:row for row in DEPS["modules"]}
    assert len(bindings) == 284 and not set(TARGETS) & set(bindings)
    assert DEPS["conserved_original_restore_roots"] == historical_ready["requested_roots"]
    assert len(DEPS["conserved_original_restore_roots"]) == 89
    fresh = sorted({dep for row in targets for dep in row["imports"] if dep not in TARGETS and dep not in {"Std","Lean"}})
    requested = sorted(set(historical_ready["requested_roots"]) | set(fresh) | set(selection["new_original_modules"]))
    assert requested == selection["requested_roots"] == DEPS["requested_roots"] and len(requested) == 90
    assert fresh == DEPS["fresh_import_roots"]
    reached = set();todo = list(requested)
    while todo:
        module = todo.pop()
        if module in reached: continue
        assert module in bindings
        reached.add(module)
        todo.extend(dep for dep in bindings[module]["direct_imports"] if dep.startswith("P196."))
    assert reached == set(bindings)
    kinds = {kind:sum(row["acceptance_kind"] == kind for row in bindings.values()) for kind in historical_ready["actual_current_kind_counts"]}
    assert kinds == DEPS["actual_current_kind_counts"]
    assert kinds["RAW_OFFICIAL_CHECKER_RECEIPTS"] == 116 and kinds["LEGACY_ORIGINAL_ACCEPTED"] == 166 and kinds["ORIGINAL_CANONICAL_REPORT"] == 2
    assert all(kinds[kind] == 0 for kind in ["ORIGINAL_COMPILED_IMPORT_CACHE","ISOLATED_ACCEPTANCE","original_history_native_ledger"])
    assert DEPS["accepted_dependency_rebuilds"] == DEPS["accepted_dependency_replays"] == 0

    repair = canonical239_exact_json(pins["repair_conservation"], "exact measured local proof repair")
    repair_peer = canonical239_exact_json(pins["repair_peer"], "genuine root source repair review")
    assert repair["schema"] == "VR_C304_THREE_FOUR_NINE_INCOMING_MEASURED_REPAIR_CONSERVATION_V1"
    assert repair["old_source"] == old_targets[1]["source"]
    assert repair["selected_source"] == pins["source"] and repair["unchanged_full_audit"] == pins["audit"]
    source = canonical239_exact_bytes(pins["source"], "selected ThreeFourNine source").decode("utf-8")
    old_source = canonical239_exact_bytes(old_targets[1]["source"], "literal prior ThreeFourNine source").decode("utf-8")
    audit = canonical239_exact_bytes(pins["audit"], "unchanged full11/full35 audit").decode("utf-8")
    assert source == repair["complete_selected_source"] and old_source == repair["complete_old_source"]
    assert audit == repair["complete_unchanged_audit"]
    assert repair["whole_forward_exact"] is True and repair["whole_inverse_exact"] is True
    text = old_source
    for edit in repair["operations"]:
        assert text.count(edit["before"]) == 1
        text = text.replace(edit["before"],edit["after"],1)
    assert text == source
    for edit in reversed(repair["operations"]):
        assert text.count(edit["after"]) == 1
        text = text.replace(edit["after"],edit["before"],1)
    assert text == old_source
    for flag in ["exact_public_result_structures_unchanged","all_six_existing_private_helpers_unchanged",
                 "whole_full35_body_unchanged","full11_full35_audit_unchanged","all_four_imports_unchanged"]:
        assert repair[flag] is True
    assert repair["strict_options_unchanged"] == ["autoImplicit false","Elab.async false"]
    assert repair_peer["schema"] == "R94_C305_THREE_FOUR_NINE_R1_ROOT_INDEPENDENT_SOURCE_REVIEW_V1"
    assert repair_peer["reviewer"] == "root" and repair_peer["author"] == "verification_route"
    assert repair_peer["status"] == "SOURCE_DELTA_REVIEW_PASS_NATIVE_NOT_RUN"
    assert repair_peer["all_checks_pass"] is True and repair_peer["check_count"] == 25
    assert repair_peer["findings"] == repair_peer["required_corrections"] == []
    assert repair_peer["selected_source"] == pins["source"] and repair_peer["audit"] == pins["audit"]
    assert all(repair_peer["conservation"][key] == pins["repair_conservation"][key] for key in ["blob","bytes","sha256"])
    assert len(selection["repair_peer_assertions"]) >= 9
    assert {row["label"] for row in selection["repair_peer_assertions"]} >= {
        "schema","reviewer","author","status","pass","source","audit","conservation","no_findings"}
    for obligation in selection["repair_peer_assertions"]:
        value = repair_peer
        for key in obligation["path"]:
            value = value[key]
        assert value == obligation["value"], obligation["label"]
    closure = canonical239_exact_json(pins["failure_closure"], "permanently closed current7 original")
    assert closure["status"] == "PERMANENTLY_CLOSED_ONE_ORIGINAL" and closure["candidate"] == selection["executed_candidate"]
    assert closure["run_id"] == 52439454991 and closure["job_id"] == 162218605682 and closure["attempt"] == 1
    assert closure["original_endpoint_calls"] == 1 and closure["no_reacquisition"] is True
    assert provider["closure"] == pins["failure_closure"]
    key = "remaining6_current284"
    assert key not in historical_manifest["provenance"]
    layer = MANIFEST["provenance"][key]
    assert layer["schema"] == "P196_REMAINING6_CURRENT284_ACTUAL_LAYER_V1"
    assert layer["selection_overlay"] == REMAINING6_CURRENT284_SELECTION_PIN
    assert layer["historical_manifest"] == pins["old_manifest"]
    assert layer["actual_parent"] == selection["fixed_candidate_parent"]
    assert layer["partial_provider"] == pins["partial_provider"] and layer["independent_intake"] == pins["independent_intake"]
    assert layer["repair_peer"] == pins["repair_peer"] and layer["source"] == pins["source"]
    assert layer["scope"] == scope
    controls_pin = layer["controls"]
    controls = canonical239_exact_json(controls_pin, "current284 remaining6 source controls")
    assert controls["schema"] == "P196_REMAINING6_CURRENT284_CONTROLS_V1"
    assert controls["selection_overlay"] == REMAINING6_CURRENT284_SELECTION_PIN
    assert controls["scope"] == scope and controls["targets"] == targets
    assert controls["old_controls"] == pins["old_controls"]
    assert controls["originals_basis"] == pins["old_READY"]
    assert controls["repair_peer"] == pins["repair_peer"] and controls["independent_intake"] == pins["independent_intake"]
    expected_ready = dict(historical_ready)
    expected_ready["modules"] = historical_ready["modules"] + new_rows
    expected_ready["archives"] = historical_ready["archives"] + [raw_adapter["archive"]]
    expected_ready["raw_intakes"] = historical_ready["raw_intakes"] + [raw_adapter["raw_intake"]]
    assert sorted(controls["READY_replacements"]) == selection["READY_replace_keys"]
    assert not set(controls["READY_replacements"]) & {"modules","archives","raw_intakes","reports"}
    expected_ready.update(controls["READY_replacements"])
    expected_ready["current284_remaining6"] = dict(expected_ready["current284_remaining6"])
    assert "controls" not in expected_ready["current284_remaining6"]
    expected_ready["current284_remaining6"]["controls"] = controls_pin
    assert expected_ready == DEPS
    assert canonical239_exact_json(layer["READY"], "exact selected current284 READY") == DEPS
    assert MANIFEST["provenance"]["READY"] == layer["READY"]
    assert MANIFEST["provenance"]["current_controls"] == controls_pin
    assert MANIFEST["provenance"]["source_inventory"] == controls["selected"]["target_projection"]
    assert MANIFEST["execution"] == selection["execution"]
    assert MANIFEST["execution"]["native_targets"] == MANIFEST["execution"]["official_target_replays"] == 6
    assert MANIFEST["execution"]["accepted_dependency_modules"] == 284
    assert MANIFEST["execution"]["full_explicit_audit_arguments"] == 133
    for name in ["maximum_address_space_bytes","stack_bytes","per_stage_wall_seconds","affinity_cpus","lean_threads",
                 "accepted_dependency_source_rebuilds","accepted_dependency_kernel_replays","project_lake_build_commands","canonical_verifier_commands"]:
        assert MANIFEST["execution"][name] == historical_manifest["execution"][name], name
    for name in ["runtime","policy","source_parser","verification_scope","canonical_active_integration","base_commit","finite_branch","pending_later_targets","evidence_publication"]:
        assert MANIFEST[name] == historical_manifest[name], name
    recovered = dict(MANIFEST)
    recovered["targets"] = historical_manifest["targets"]
    recovered["execution"] = historical_manifest["execution"]
    recovered["files"] = historical_manifest["files"]
    recovered["provenance"] = dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    assert set(layer["old_provenance_preimages"]) == set(selection["changed_provenance_fields"])
    for name,value in layer["old_provenance_preimages"].items():
        assert value == historical_manifest["provenance"][name]
        recovered["provenance"][name] = value
    assert recovered == historical_manifest
    old_controls = canonical239_exact_json(pins["old_controls"], "literal executed current283 source controls")
    for name in ["runtime_caps","policy","source_parser","transport_overlay","transport_basis","transport_preservation",
                 "current277_module_record_projection_R1","current277_terminal_local_path_R2"]:
        assert controls[name] == old_controls[name], name
    conservation = canonical239_exact_json(controls["code_conservation"], "complete runner and workflow inverse")
    assert conservation["old_runner"] == pins["old_runner"] and conservation["old_workflow"] == pins["old_workflow"]
    for name in ["addition_template","addition","validator","runner","workflow_template","registry"]:
        assert canonical239_exact_bytes(controls["selected"][name], "current284 "+name).decode("utf-8") == controls["complete_sources"][name]
    template = controls["complete_sources"]["addition_template"]
    marker = "__CURRENT284_" + "SELECTION_PIN_JSON__"
    assert template.count(marker) == 1
    assert template.replace(marker,json.dumps(REMAINING6_CURRENT284_SELECTION_PIN,separators=(",",":")),1) == controls["complete_sources"]["addition"]
    for label,before_pin,after_text in [
        ("runner",pins["old_runner"],controls["complete_sources"]["runner"]),
        ("workflow",pins["old_workflow"],controls["complete_sources"]["workflow_template"])]:
        before_text = canonical239_exact_bytes(before_pin,"literal "+label+" basis").decode("utf-8")
        text = before_text
        for edit in conservation[label+"_edits"]:
            assert text.count(edit["before"]) == 1
            text = text.replace(edit["before"],edit["after"],1)
        assert text == after_text
        for edit in reversed(conservation[label+"_edits"]):
            assert text.count(edit["after"]) == 1
            text = text.replace(edit["after"],edit["before"],1)
        assert text == before_text
    assert len(conservation["protected_function_bodies"]) == 60
    assert conservation["proof_loop"]["bytes"] == 3310
    assert conservation["proof_loop"]["sha256"] == "57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10"
    assert controls["complete_sources"]["runner"].count(conservation["proof_loop"]["source"]) == 1
    files = {row["path"]:row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    gate = selection["gate_directory"]
    same_pin = lambda a,b: all(a[name] == b[name] for name in ["blob","bytes","sha256"])
    for alias,name in [("run_gate.py","runner"),("target-registry.json","registry")]:
        assert same_pin(files[gate+alias],controls["selected"][name])
    assert same_pin(files[gate+"dependency-carriers.json"],layer["READY"])
    assert gate+"gate_manifest.json" not in files and selection["workflow_alias"] not in files
    changed_aliases = {gate+"run_gate.py",gate+"target-registry.json",gate+"dependency-carriers.json"}
    for row in historical_manifest["files"]:
        if row["path"] not in changed_aliases:
            assert files[row["path"]] == row
    for pin in [REMAINING6_CURRENT284_SELECTION_PIN,controls_pin,layer["READY"],controls["code_conservation"]]+list(controls["selected"].values())+list(pins.values()):
        assert files[pin["path"]] == pin
    for row in targets:
        assert files[row["source"]["path"]] == row["source"] and files[row["audit"]["path"]] == row["audit"]
    assert layer["selected_workflow_template"] == controls["selected"]["workflow_template"]
    current_manifest, current_deps, current_targets = MANIFEST, DEPS, TARGETS
    try:
        MANIFEST, DEPS, TARGETS = historical_manifest, historical_ready, [row["module"] for row in old_targets]
        canonical283_remaining7_binding()
    finally:
        MANIFEST, DEPS, TARGETS = current_manifest, current_deps, current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    save("remaining6-current284-selection-binding.json",{
        "status":"CURRENT284_REMAINING6_BOUND_AFTER_LITERAL_EXECUTED_CURRENT283_VALIDATION",
        "selection":REMAINING6_CURRENT284_SELECTION_PIN,"controls":controls_pin,"READY":layer["READY"],
        "historical_manifest":pins["old_manifest"],"historical_READY":pins["old_READY"],
        "partial_provider":pins["partial_provider"],"independent_intake":pins["independent_intake"],
        "source":pins["source"],"repair_peer":pins["repair_peer"],"closed_original":pins["failure_closure"],
        "targets":TARGETS,"endpoints":8,"full_explicit_inputs":133,"selected_originals":284,
        "known_originals":290,"registry_pool":331,"new_originals":1,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"historical_source_selected_for_compile":False})

# Current remaining6 validation binds232 originals and the measured suffix.
# The literal remaining8 validator retains its saved historical230 execution scope.
def remaining6_load_historical_ready():
    pin = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c241-remaining8-original-success-READY-PREPARATION_ONLY.json","blob":"f28ec7d2af2fe9afc77464227553eedee88a97e9","bytes":7342950,"sha256":"e62ce282e4e26a8189db5a2bf6858e6a6794a078e68ebb2f753861424629e57d"}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"]) and pin["path"] in files
    assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"])
    path = ROOT / relative(pin["path"])
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    match(raw, pin, "exact historical230 READY")
    assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"]
    return json.loads(raw)

REMAINING6_HISTORICAL230_READY = remaining6_load_historical_ready()

def remaining6_original_success_binding():
    expected = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c243-remaining6-original-success-overlay.json","blob":"034cd02510017cada23fd1486cb3e336763fe308","bytes":256734,"sha256":"db240299af87301ed841f634b8035fcee4b0ee5448a8e222603d73c5c08d0cdc"}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_bytes(pin, label):
        assert pin["path"] in files, label
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"]), label
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), label
        raw = path.read_bytes()
        match(raw, pin, label)
        assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"], label
        return raw
    def exact_json(pin, label):
        return json.loads(exact_bytes(pin, label))
    overlay = exact_json(expected, "current232 two-success overlay")
    assert overlay["schema"] == "P196_REMAINING6_TWO_ORIGINAL_SUCCESS_RESTORATION_V1"
    assert DEPS["remaining6_original_success"]["overlay"] == expected
    assert MANIFEST["provenance"]["remaining6_original_success"]["overlay"] == expected
    pins = overlay["input_pins"]
    basis = exact_json(pins["READY"], "whole executed historical230 READY")
    old_manifest = exact_json(pins["manifest"], "whole executed8 manifest")
    old_runner = exact_bytes(pins["runner"], "whole executed8 runner")
    old_inventory = exact_json(pins["inventory"], "whole previous source inventory")
    assert basis == REMAINING6_HISTORICAL230_READY
    assert old_runner and old_manifest["targets"] == overlay["complete_historical_targets"]
    assert len(old_manifest["targets"]) == 8 and old_manifest["execution"]["full_explicit_audit_arguments"] == 172
    assert old_manifest["runtime"] == MANIFEST["runtime"] == DEPS["fixed_runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"]
    assert old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["base_commit"] == MANIFEST["base_commit"] == DEPS["comparison_base_commit"] == "65c04074009dfc15152cc169b9ed002d34653964"
    assert MANIFEST["pending_later_targets"] == old_manifest["pending_later_targets"]
    historical = overlay["historical_validation"]
    assert historical["READY"] == pins["READY"] and historical["manifest"] == pins["manifest"] and historical["runner"] == pins["runner"]
    prior_binding = exact_json(historical["current230_execution"], "saved original current230 validation")
    prior_scope = exact_json(historical["historical229_execution"], "saved original historical229 scope")
    prior_preflight = exact_json(pins["preflight.json"], "saved original eight-target preflight")
    assert prior_binding["status"] == "CURRENT230_EXACT_ORIGINAL_RESTORATION_AND_REMAINING8_BOUND"
    assert prior_binding["registry_pool"] == 331 and prior_binding["restored_originals"] == 230
    assert prior_binding["targets"] == [r["module"] for r in old_manifest["targets"]]
    assert prior_binding["endpoints"] == 10 and prior_binding["full_explicit_inputs"] == 172
    assert prior_binding["historical_execution_claimed_current"] is False
    assert prior_binding["current_overlay"] == basis["remaining8_original_success"]["overlay"]
    previous_overlay = exact_json(prior_binding["current_overlay"], "whole prior original-success overlay")
    assert previous_overlay["complete_current_targets"] == old_manifest["targets"]
    assert previous_overlay["historical_validation"] == prior_binding["historical_validation"]
    assert prior_scope["status"] == "EXACT_HISTORICAL229_HELPER_EXECUTED_ON_ITS_AUTHENTICATED_VIEW"
    assert prior_scope["historical_current_state"] is False and prior_scope["current_originals"] == 230
    assert prior_scope["historical_READY"] == basis["historical229_validation_interface"]["historical_READY"]
    assert prior_preflight["status"] == "passed" and prior_preflight["targets"] == prior_binding["targets"] and prior_preflight["endpoint_count"] == 10
    root = exact_json(pins["root_intake"], "root exact two-success intake")
    publication = exact_json(pins["publication"], "whole original failed publication")
    sums = exact_json(pins["SHA256SUMS.json"], "whole original member metadata")
    closure = exact_json(pins["closure"], "permanently closed original custody")
    postcheck = exact_json(pins["import-postcheck.json"], "original unchanged import postcheck")
    outcomes = exact_json(pins["job-outcomes.json"], "whole original job outcomes")
    assert root == overlay["complete_root_intake"] and root["all_checks_pass"] is True and root["check_count"] == 53
    assert root["failures"] == [] and all(x["pass"] is True for x in root["checks"])
    assert root["registry_pool"] == basis["original_current_accepted_total"] == DEPS["original_current_accepted_total"] == 331
    assert root["registry_mutations"] == 0 and root["new_originals"] == 2 and root["future_original_count"] == 232
    assert root["whole_gate_passed"] is False and root["remaining_scope"] == {"modules":6,"endpoints":6,"explicit_inputs":113}
    assert root["actual_evidence_commit"]["sha"] == "8112aa6e7b57b060c825117fed612dc88f262850"
    assert root["actual_evidence_commit"]["tree"]["sha"] == "82e50309c203bfefa03417b8dc4ffc710eecf082"
    assert closure["candidate"] == publication["source_commit"] == "633aaca7881cfed672860e16c7b05ebefa4eea14"
    assert closure["state"] == "PERMANENTLY_CLOSED_1_FULL_READBACK_EXACT" and closure["endpoint_acquisitions"] == 1
    assert closure["run"] == 52237686950 and closure["job"] == 161539707067 and closure["attempt"] == 1
    assert closure["original"] == root["original"]
    assert publication["run_id"] == 52237686950 and publication["attempt"] == 1 and publication["mathematical_acceptance"] is None
    assert outcomes["mathematical_acceptance_present"] is False
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    checker = exact_json(pins["official-checker-identity.json"], "original official checker")
    compiler = exact_json(pins["runtime-identity.json"], "original pinned compiler")
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    rows = overlay["new_original_descriptors"]
    assert len(rows) == 2 and [r["module"] for r in rows] == [t["module"] for t in old_manifest["targets"][:2]]
    assert [r["module"] for r in root["accepted"]] == [r["module"] for r in rows]
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    acceptance_names = []
    for index, row in enumerate(rows):
        module = row["module"]
        short = module.split(".")[-1]
        acceptance_name = "acceptance-" + short + ".json"
        acceptance_names.append(acceptance_name)
        accepted = exact_json(pins[acceptance_name], "whole original individual acceptance")
        assert accepted == overlay["complete_original_acceptances"][index]
        target = old_manifest["targets"][index]
        assert accepted["module"] == module and accepted["status"] == "passed"
        assert accepted["source_commit"] == closure["candidate"] and accepted["run_id"] == str(closure["run"]) and accepted["attempt"] == "1"
        assert accepted["verification_scope"] == "TARGET_ONLY" and accepted["same_object_preserved"] is True
        assert accepted["source"] == target["source"] and accepted["imported_audit_source"] == target["audit"]
        assert accepted["endpoints"] == target["endpoints"] and len(accepted["endpoints"]) == 2
        assert accepted["accepted_dependency_rebuilds"] == accepted["accepted_dependency_replays"] == 0
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        assert accepted["canonical_active_integration"] == "BLOCKED_SEPARATE_GATE_REQUIRED"
        assert accepted["official_checker"] == checker
        exact_bytes(accepted["source"], "accepted source restored only")
        exact_bytes(accepted["imported_audit_source"], "unchanged original full-input audit")
        assert root["accepted"][index]["source"] == accepted["source"] and root["accepted"][index]["audit"] == accepted["imported_audit_source"]
        assert root["accepted"][index]["acceptance"] == pins[acceptance_name]
        assert {k:root["accepted"][index]["object"][k] for k in ["bytes","sha256"]} == accepted["object"]
        for prefix in ["compile-","official-replay-","imported-type-audit-"]:
            stage = prefix + short
            record = exact_json(pins[stage+".json"], "original strict stage")
            assert record["status"] == "passed" and record["returncode"] == 0
            assert record["address_space_bytes"] == 8589934592 and record["stack_bytes"] == 67108864
            assert record["wall_seconds_limit"] == 1200 and len(record["cpu_affinity"]) == 1
            if prefix == "official-replay-":
                assert record["command"][0].endswith("/lean4checker") and record["command"][-1] == module
            else:
                assert all(v in record["command"] for v in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
            for suffix in [".json",".log"]:
                name = stage + suffix
                assert accepted["actual_stage_receipts"][name] == sums[name]
                assert all(publication["readable_files"][name][k] == sums[name][k] for k in ["bytes","sha256"])
            assert accepted["actual_stage_receipts"][stage+".json"] == {k:pins[stage+".json"][k] for k in ["bytes","sha256"]}
            assert accepted["actual_stage_receipts"][stage+".log"] == {"bytes":record["log_bytes"],"sha256":record["log_sha256"]}
        audit_log = exact_bytes(pins["imported-type-audit-"+short+".log"], "whole original imported audit output").decode("utf-8")
        assert audit_axioms(audit_log, accepted["endpoints"]) == accepted["observed_axioms"]
        assert all(set(v) <= ALLOWED for v in accepted["observed_axioms"].values())
        assert row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS" and row["trace"] is row["replay_key"] is row["report_id"] is None
        assert row["selected_source"] == accepted["source"] and row["selected_audit"] == accepted["imported_audit_source"]
        assert row["original_individual_acceptance"] == pins[acceptance_name] and row["restoration_authority"] == pins["root_intake"]
        assert row["registry_admission_claim"] is False and row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["kind"] == "partial94" and row["raw_provenance"]["source_commit"] == closure["candidate"]
        assert row["raw_provenance"]["endpoints"] == accepted["endpoints"] and row["raw_provenance"]["observed_axioms"] == accepted["observed_axioms"]
        members = [row["source"],row["object"],row["raw_provenance"]["summary"],row["raw_provenance"]["runtime"],row["raw_provenance"]["compiler_runtime"],row["raw_provenance"]["postcheck"],row["raw_provenance"]["audit_source"]]
        members += [p for stage in row["raw_provenance"]["stages"].values() for p in stage.values()]
        for p in members:
            assert p["archive_id"] == archive["id"] == intake["id"]
            assert sums[p["member"]] == {k:p[k] for k in ["bytes","sha256"]}
        assert {k:row["source"][k] for k in ["bytes","sha256"]} == {k:accepted["source"][k] for k in ["bytes","sha256"]}
        assert {k:row["object"][k] for k in ["bytes","sha256"]} == accepted["object"]
        assert module not in TARGETS and module not in {r["module"] for r in basis["modules"]}
    assert sorted(outcomes["module_acceptances"]) == sorted(acceptance_names)
    assert archive["bytes"] == publication["archive"]["bytes"] and archive["sha256"] == publication["archive"]["sha256"]
    assert len(archive["parts"]) == len(publication["archive"]["parts"]) and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert archive["parts"] == [{**{k:p[k] for k in ["path","bytes","sha256","index","offset"]},"blob":p["blob_sha"]} for p in publication["archive"]["parts"]]
    parts = exact_json(pins["parts_manifest"], "whole original parts metadata")
    assert parts["bytes"] == archive["bytes"] and parts["sha256"] == archive["sha256"]
    assert intake["raw"] == publication and all(intake[k] == pins["publication"][k] for k in ["path","blob","bytes","sha256"])
    assert DEPS["modules"] == basis["modules"] + rows
    assert DEPS["archives"] == basis["archives"] + [archive] and DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 232
    assert len(DEPS["archives"]) == 34 and len(DEPS["raw_intakes"]) == 23 and len(DEPS["reports"]) == 1
    for key in ["reports","original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation","comparison_base_commit","comparison_base_tree"]:
        assert DEPS[key] == basis[key], key
    registered = dict(basis["registered_pool_unchanged"])
    registered["additional_native_originals_for_restoration"] = 3
    assert DEPS["registered_pool_unchanged"] == registered
    global_overlay = json.loads(json.dumps(basis["global_native_success_overlay"]))
    global_overlay["additional_available_rows"] += rows
    global_overlay["additional_whole_contexts"] += [intake]
    global_overlay["additional_archives"] += [archive]
    global_overlay["combined_available_rows"] = 111
    global_overlay["combined_whole_contexts"] = 44
    assert DEPS["global_native_success_overlay"] == global_overlay
    expected_targets = json.loads(json.dumps(old_manifest["targets"][2:]))
    expected_targets[0]["source"] = pins["selected_source"]
    assert MANIFEST["targets"] == overlay["complete_current_targets"] == expected_targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in expected_targets]
    assert len(TARGETS) == 6 and not set(TARGETS) & {r["module"] for r in DEPS["modules"]}
    assert sum(len(r["endpoints"]) for r in expected_targets) == 6
    expected_interfaces = [p for p in old_inventory["complete_public_interfaces"] if p["module"] not in {r["module"] for r in rows}]
    assert overlay["complete_current_interfaces"] == expected_interfaces
    assert len(expected_interfaces) == 6 and sum(p["explicit_inputs"] for p in expected_interfaces) == 113
    for target in expected_targets:
        for label in ["source","audit"]:
            exact_bytes(target[label], target["module"] + " " + label)
    old_source = exact_bytes(old_manifest["targets"][2]["source"], "measured failed source")
    new_source = exact_bytes(pins["selected_source"], "one-line repaired source")
    audit = exact_bytes(old_manifest["targets"][2]["audit"], "unchanged full15 audit")
    repair = exact_json(pins["repair"], "complete measured source repair")
    peer = exact_json(pins["repair_peer"], "genuine root source18")
    assert peer["genuine_independent"] is True and peer["reviewer"] == "root R94/Serotine414"
    assert peer["source_author"] == "verification_route" and peer["all_checks_pass"] is True
    assert peer["independent_check_count"] == 18 and peer["source_API_assessment_count"] == 6
    assert peer["blocking_findings"] == [] and peer["source_corrections"] == peer["audit_corrections"] == 0
    assert all(x["pass"] is True for x in peer["checks"])
    assert all(peer["subject"][k] == pins["repair"][k] for k in ["blob","bytes","sha256"])
    assert peer["source"] == pins["selected_source"]
    assert all(peer["audit"][k] == old_manifest["targets"][2]["audit"][k] for k in ["blob","bytes","sha256"])
    assert repair["complete_failed_source"].encode("utf-8") == old_source
    assert repair["complete_source"].encode("utf-8") == new_source and repair["complete_audit"].encode("utf-8") == audit
    before = b"  have width := edge.1\n  exact \xe2\x9f\xa8by omega,\n"
    after = b"  have width := edge.1\n  have targetFit : 3 \xe2\x89\xa4 N := hp.1\n  exact \xe2\x9f\xa8by omega,\n"
    assert old_source.count(before) == new_source.count(after) == 1
    assert old_source.replace(before,after) == new_source and new_source.replace(after,before) == old_source
    assert old_source.replace(before,b"") == new_source.replace(after,b"")
    assert sha(old_source.replace(before,b"")) == "a191bcdcc845db56b1d95873dda5bd14ea289e687d1d89ee9f5279417f34d06c"
    assert len(new_source) - len(old_source) == 35
    assert DEPS["fresh_scope"] == {"modules":6,"endpoints":6,"explicit_inputs":113,"full_argument_counts":[[15],[27],[6],[23],[23],[19]],"imported_audit_processes":6,"visibility_only_helpers":0}
    limits = json.loads(json.dumps(basis["resource_limits"]))
    limits.update(native_targets=6,official_target_replays=6,explicit_imported_type_examples=6,accepted_dependency_modules=232,selected_dependency_modules=232,full_explicit_audit_arguments=113,fresh_target_imported_audit_processes=6)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == basis["conserved_original_restore_roots"]
    assert DEPS["requested_roots"] == sorted(set(basis["requested_roots"]) | {r["module"] for r in rows})
    assert len(DEPS["requested_roots"]) == 38
    expected_roots = sorted({m for r in expected_targets for m in r["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == expected_roots
    assert DEPS["requested_roots"] == sorted(set(expected_roots) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    assert DEPS["dependency_graph"]["edges"] == basis["dependency_graph"]["edges"]
    assert DEPS["dependency_graph"]["topological_order"] == basis["dependency_graph"]["topological_order"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 232 and not names & set(TARGETS)
    module_rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in module_rows
        reached.add(n)
        pending += [m for m in module_rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    assert DEPS["actual_current_kind_counts"] == {**basis["actual_current_kind_counts"],"RAW_OFFICIAL_CHECKER_RECEIPTS":65}
    assert DEPS["available_R94_originals"]["available_rows"] == basis["available_R94_originals"]["available_rows"] + rows
    assert DEPS["available_R94_originals"]["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert DEPS["available_R94_originals"]["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert DEPS["available_R94_originals"]["active_R94_rows"] == 65
    assert DEPS["available_R94_originals"]["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert DEPS["available_R94_originals"]["available_row_count"] == 110 and DEPS["available_R94_originals"]["available_whole_context_count"] == 43
    assert DEPS["available_R94_originals"]["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert DEPS["available_R94_originals"]["archival_only_R94_rows"] == 45
    assert DEPS["historical230_validation_interface"]["current_global_state"] is False
    assert DEPS["historical230_validation_interface"]["historical_READY"] == pins["READY"]
    assert DEPS["historical230_validation_interface"]["historical_originals"] == 230 and DEPS["historical230_validation_interface"]["current_originals"] == 232
    save("remaining6-original-success-restoration-binding.json",{
        "status":"CURRENT232_EXACT_ORIGINAL_RESTORATION_AND_REMAINING6_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":232,"new_original_successes":[r["module"] for r in rows],
        "new_original_objects":[r["object"] for r in rows],
        "targets":TARGETS,"endpoints":6,"full_explicit_inputs":113,
        "current_overlay":expected,"historical_validation":historical,
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def remaining6_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:230] == REMAINING6_HISTORICAL230_READY["modules"]
    assert len(current["modules"]) == 232
    try:
        DEPS = REMAINING6_HISTORICAL230_READY
        legacy, historical = remaining8_historical_original_view()
    finally:
        DEPS = current
    save("remaining6-historical230-validation-scope.json",{
        "status":"EXACT_HISTORICAL230_ROUTING_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":230,
        "current_originals":232,"current_mandatory_binding":"remaining6-original-success-restoration-binding.json",
        "historical_READY":json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c241-remaining8-original-success-READY-PREPARATION_ONLY.json","blob":"f28ec7d2af2fe9afc77464227553eedee88a97e9","bytes":7342950,"sha256":"e62ce282e4e26a8189db5a2bf6858e6a6794a078e68ebb2f753861424629e57d"}'''),
        "nested_historical229_scope":"remaining8-historical229-validation-scope.json",
        "original_schema_adapter_changed":False
    })
    return legacy, historical


# Current remaining8 validation is independent of the historical9 source checks.
# The old331/source helpers below remain source-literal and are not claimed current.
def remaining8_load_historical_ready():
    pin = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c233-same9-current331-READY-R2-PREPARATION_ONLY.json","blob":"fca0ea365fffd58420dc8b4dc38b1e0669ce5b49","bytes":7129184,"sha256":"129a7d2cf4ad79a9af67c3d410ca55c79e3656524649fba3e2c486c62dff9f7e"}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    assert pin["path"] in files
    assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"])
    path = ROOT / relative(pin["path"])
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    match(raw, pin, "exact historical229 READY")
    assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin["blob"]
    return json.loads(raw)

REMAINING8_HISTORICAL229_READY = remaining8_load_historical_ready()

def remaining8_original_success_binding():
    expected = json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c241-remaining8-original-success-overlay.json","blob":"c1c60dbf433ef186d9195db9457b15992eaa7327","bytes":255100,"sha256":"7c751ac93b31b5c7b0f35031e0d770005c6815a55a8014e8425d48d3b8c2bbcc"}''')
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_bytes(pin, label):
        assert pin["path"] in files, label
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"]), label
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), label
        data = path.read_bytes()
        match(data, pin, label)
        assert hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest() == pin["blob"], label
        return data
    def exact_json(pin, label):
        return json.loads(exact_bytes(pin, label))
    overlay = exact_json(expected, "current230 original-success overlay")
    assert overlay["schema"] == "P196_REMAINING8_ORIGINAL_SUCCESS_RESTORATION_V1"
    assert DEPS["remaining8_original_success"]["overlay"] == expected
    assert MANIFEST["provenance"]["remaining8_original_success"]["overlay"] == expected
    pins = overlay["input_pins"]
    basis = exact_json(pins["READY"], "whole historical229 READY")
    old_manifest = exact_json(pins["manifest"], "whole executed9 manifest")
    old_runner = exact_bytes(pins["runner"], "whole executed9 runner")
    assert basis == REMAINING8_HISTORICAL229_READY
    assert old_runner and old_manifest["targets"] == overlay["complete_historical_targets"]
    assert len(old_manifest["targets"]) == 9 and old_manifest["execution"]["full_explicit_audit_arguments"] == 197
    assert old_manifest["runtime"] == MANIFEST["runtime"] == DEPS["fixed_runtime"]
    assert old_manifest["policy"] == MANIFEST["policy"]
    assert old_manifest["source_parser"] == MANIFEST["source_parser"]
    assert old_manifest["base_commit"] == MANIFEST["base_commit"] == DEPS["comparison_base_commit"]
    assert MANIFEST["base_commit"] == "65c04074009dfc15152cc169b9ed002d34653964"
    assert MANIFEST["pending_later_targets"] == old_manifest["pending_later_targets"]
    historical = overlay["historical_validation"]
    assert historical["READY"] == pins["READY"] and historical["manifest"] == pins["manifest"]
    assert historical["runner"] == pins["runner"]
    previous331 = exact_json(historical["current331_execution"], "saved successful old331 validation")
    previous_strict = exact_json(historical["strict_simp_execution"], "saved successful old strict-simp validation")
    previous_measured = exact_json(historical["measured_R2_execution"], "saved successful old measured-source validation")
    strict_overlay = exact_json(historical["strict_simp_overlay"], "whole historical strict-simp overlay")
    assert previous331["status"] == "CURRENT331_GLOBAL_ORIGINAL_ACCEPTANCE_BOUND_SELECTED229_UNCHANGED"
    assert previous331["current_module_pool"] == 331 and previous331["selected_originals"] == 229
    assert previous331["global_available_rows"] == 108 and previous331["global_whole_contexts"] == 42
    assert previous331["historical_pool330_is_current_global_state"] is False
    assert previous331["complete_global_availability"] == basis["global_original_availability"]
    registry_context = exact_json(previous331["complete_global_availability"], "whole registered331 availability")
    root331 = exact_json(previous331["input_pins"]["root_intake"], "original pool331 root admission")
    peer331 = exact_json(previous331["input_pins"]["independent_intake"], "independent original pool331 evidence")
    assert root331["result"]["all_checks_pass"] is True and root331["result"]["check_count"] == 87
    assert root331["result"]["prior_admitted_pool"] == 330 and root331["result"]["new_admitted_pool"] == 331
    assert peer331["reviewer"] == "proof_inventory" and peer331["all_checks_pass"] is True
    assert peer331["check_count"] == 58 and peer331["findings"] == []
    assert registry_context["current_admitted_module_pool"] == 331
    assert len(registry_context["global_available_rows"]) == 108 and len(registry_context["global_whole_contexts"]) == 42
    assert previous331["new_original_module"] not in TARGETS
    assert previous331["new_original_module"] not in {r["module"] for r in DEPS["modules"]}
    assert previous_strict["status"] == "EXACT_STRICT_SIMP_R3_BOUND_NATIVE_PENDING"
    assert previous_strict["overlay"] == historical["strict_simp_overlay"]
    assert previous_strict["runtime_inputs"] == strict_overlay["runtime_inputs"]
    assert previous_strict["selected_originals"] == 229 and previous_strict["current_pool"] == 331
    assert previous_measured["selected_originals"] == 229 and previous_measured["current_module_pool"] == 331
    assert strict_overlay["complete_R3_targets"] == old_manifest["targets"]
    root = exact_json(pins["root_intake"], "root one-success intake")
    acceptance = exact_json(pins["acceptance"], "whole original individual acceptance")
    publication = exact_json(pins["publication"], "whole original failed publication")
    sums = exact_json(pins["checksums"], "whole original member metadata")
    closure = exact_json(pins["closure"], "permanently closed original custody")
    postcheck = exact_json(pins["import-postcheck.json"], "original unchanged import postcheck")
    outcomes = exact_json(pins["job-outcomes.json"], "complete original job outcomes")
    assert root["reviewer"] == "root" and root["all_checks_pass"] is True and root["check_count"] == 28
    assert all(c["pass"] is True for c in root["checks"])
    assert root["current_registry_pool"] == 331 and root["registry_mutation"] is False
    assert root["accepted_original_module"] == acceptance == overlay["complete_original_acceptance"]
    assert root == overlay["complete_root_intake"]
    assert root["candidate"] == acceptance["source_commit"] == publication["source_commit"] == "5a50ca3de34c4a7d7766de6e09803154976a49e9"
    assert root["evidence_commit"] == "ae85f053c08a51582e2f9f0f845de070f41f14b6"
    assert closure["head_commit"] == root["candidate"]
    assert closure["state"] == "CLOSED_1_PRESERVED" and closure["original_endpoint_calls"] == 1
    assert closure["live_original_reacquisition_forbidden"] is True
    assert closure["run"] == 52227230822 and closure["job"] == 161506566573 and closure["attempt"] == 1
    assert closure["original"] == root["original"] and closure["new_admissions"] == 0
    assert publication["run_id"] == 52227230822 and publication["attempt"] == 1
    assert publication["mathematical_acceptance"] is None
    assert outcomes["mathematical_acceptance_present"] is False
    assert outcomes["module_acceptances"] == ["acceptance-ThreeElevenFifteenSixOlderIncoming.json"]
    module = "P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"
    assert acceptance["module"] == module and acceptance["status"] == "passed"
    assert acceptance["verification_scope"] == "TARGET_ONLY" and acceptance["same_object_preserved"] is True
    assert acceptance["source"] == old_manifest["targets"][0]["source"] == pins["accepted_source"]
    assert acceptance["imported_audit_source"] == old_manifest["targets"][0]["audit"]
    assert acceptance["endpoints"] == old_manifest["targets"][0]["endpoints"] and len(acceptance["endpoints"]) == 3
    assert acceptance["object"] == {"bytes":1440968,"sha256":"9e1d1584c1bf9e0382c04a574558c2c1f5780c919d9fbad76efa6a00963f8774"}
    assert acceptance["accepted_dependency_rebuilds"] == acceptance["accepted_dependency_replays"] == 0
    assert acceptance["target_lake_trace"] is None and acceptance["canonical_accepted_module_key"] is None
    assert acceptance["canonical_active_integration"] == "BLOCKED_SEPARATE_GATE_REQUIRED"
    exact_bytes(acceptance["source"], "accepted source restored only")
    exact_bytes(acceptance["imported_audit_source"], "original full8/12/5 audit")
    checker = exact_json(pins["official-checker-identity.json"], "original official checker identity")
    compiler = exact_json(pins["runtime-identity.json"], "original runtime identity")
    assert acceptance["official_checker"] == checker
    assert checker["toolchain"] == TOOLCHAIN and checker["source_commit"] == CHECKER_COMMIT
    assert checker["executable_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    assert compiler["files"]["bin/lean"] == MANIFEST["runtime"]["compiler_sha256"]
    assert compiler["files"]["lib/lean/libleanshared.so"] == MANIFEST["runtime"]["libleanshared_sha256"]
    for stage in ["compile-ThreeElevenFifteenSixOlderIncoming","official-replay-ThreeElevenFifteenSixOlderIncoming","imported-type-audit-ThreeElevenFifteenSixOlderIncoming"]:
        record = exact_json(pins[stage+".json"], "original strict stage")
        assert record == root["stage_records"][stage]
        assert record["status"] == "passed" and record["returncode"] == 0
        assert record["address_space_bytes"] == 8589934592 and record["stack_bytes"] == 67108864
        assert record["wall_seconds_limit"] == 1200 and len(record["cpu_affinity"]) == 1
        if stage.startswith("official-replay-"):
            assert record["command"][0].endswith("/lean4checker") and record["command"][-1] == module
        else:
            assert all(x in record["command"] for x in ["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"])
        for suffix in [".json",".log"]:
            name = stage+suffix
            assert acceptance["actual_stage_receipts"][name] == sums[name]
            assert all(publication["readable_files"][name][key] == sums[name][key] for key in ["bytes","sha256"])
        assert acceptance["actual_stage_receipts"][stage+".json"] == {key:pins[stage+".json"][key] for key in ["bytes","sha256"]}
        assert acceptance["actual_stage_receipts"][stage+".log"] == {"bytes":record["log_bytes"],"sha256":record["log_sha256"]}
    audit_log = exact_bytes(pins["imported-type-audit-ThreeElevenFifteenSixOlderIncoming.log"], "original complete imported audit output").decode("utf-8")
    assert audit_axioms(audit_log, acceptance["endpoints"]) == acceptance["observed_axioms"]
    assert all(set(v) <= ALLOWED for v in acceptance["observed_axioms"].values())
    assert postcheck["status"] == "passed" and postcheck["canonical_active_tree_changed"] is False
    assert sorted(postcheck["selected_modules"]) == sorted(r["module"] for r in basis["modules"])
    row = overlay["new_original_descriptor"]
    archive = overlay["new_archive"]
    intake = overlay["new_raw_intake"]
    assert row["module"] == module and row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"
    assert module not in {r["module"] for r in registry_context["global_available_rows"]}
    assert row["trace"] is row["replay_key"] is row["report_id"] is None
    assert row["selected_source"] == acceptance["source"] and row["selected_audit"] == acceptance["imported_audit_source"]
    assert row["original_individual_acceptance"] == pins["acceptance"]
    assert row["restoration_authority"] == pins["root_intake"] and row["registry_admission_claim"] is False
    assert row["direct_imports"] == old_manifest["targets"][0]["imports"]
    assert row["raw_provenance"]["kind"] == "partial94" and row["raw_provenance"]["source_commit"] == root["candidate"]
    assert row["raw_provenance"]["endpoints"] == acceptance["endpoints"]
    assert row["raw_provenance"]["observed_axioms"] == acceptance["observed_axioms"]
    member_pins = [row["source"],row["object"],row["raw_provenance"]["summary"],row["raw_provenance"]["runtime"],row["raw_provenance"]["compiler_runtime"],row["raw_provenance"]["postcheck"],row["raw_provenance"]["audit_source"]]
    member_pins += [p for s in row["raw_provenance"]["stages"].values() for p in s.values()]
    for p in member_pins:
        assert p["archive_id"] == archive["id"] == intake["id"]
        assert sums[p["member"]] == {key:p[key] for key in ["bytes","sha256"]}
    assert {key:row["source"][key] for key in ["bytes","sha256"]} == {key:acceptance["source"][key] for key in ["bytes","sha256"]}
    assert {key:row["object"][key] for key in ["bytes","sha256"]} == acceptance["object"]
    assert archive["bytes"] == publication["archive"]["bytes"] == 47081805
    assert archive["sha256"] == publication["archive"]["sha256"]
    assert len(archive["parts"]) == 12 and sum(p["bytes"] for p in archive["parts"]) == archive["bytes"]
    assert archive["parts"] == [{**{key:p[key] for key in ["path","bytes","sha256","index","offset"]},"blob":p["blob_sha"]} for p in publication["archive"]["parts"]]
    parts_manifest = exact_json(pins["parts_manifest"], "whole original parts metadata")
    assert parts_manifest["bytes"] == archive["bytes"] and parts_manifest["sha256"] == archive["sha256"]
    assert DEPS["global_native_success_overlay"] == {"registered_availability":basis["global_original_availability"],"additional_available_rows":[row],"additional_whole_contexts":[intake],"additional_archives":[archive],"combined_available_rows":109,"combined_whole_contexts":43,"registered_pool":331,"new_registry_admission":False}
    assert intake["raw"] == publication and all(intake[key] == pins["publication"][key] for key in ["path","blob","bytes","sha256"])
    assert DEPS["modules"] == basis["modules"] + [row]
    assert DEPS["archives"] == basis["archives"] + [archive]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + [intake]
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 230
    assert len(DEPS["archives"]) == 33 and len(DEPS["raw_intakes"]) == 22
    for key in ["reports","original_schema_adapter","legacy_original_view","canonical_report_routing","original_closure_extension","current_original_extension","pending_source_queue","global_original_availability","current_global_original_admission","next9_pending_source_preservation"]:
        assert DEPS[key] == basis[key], key
    assert len(DEPS["reports"]) == 1
    assert DEPS["original_current_accepted_total"] == DEPS["available_R94_originals"]["current_accepted_total"] == 331
    assert DEPS["registered_pool_unchanged"] == {"module_pool":331,"registry_mutation":False,"additional_native_originals_for_restoration":1,"new_global_registry_admission":False}
    expected_targets = json.loads(json.dumps(old_manifest["targets"][1:]))
    expected_targets[0]["source"] = pins["selected_source"]
    assert MANIFEST["targets"] == overlay["complete_current_targets"] == expected_targets
    assert TARGETS == DEPS["selected_target_order"] == [r["module"] for r in expected_targets]
    assert len(TARGETS) == 8 and module not in TARGETS
    assert sum(len(r["endpoints"]) for r in expected_targets) == 10
    assert overlay["complete_current_interfaces"] == [r for r in exact_json(pins["inventory"],"whole previous inventory")["complete_public_interfaces"] if r["module"] != module]
    assert sum(r["explicit_inputs"] for r in overlay["complete_current_interfaces"]) == 172
    for target in expected_targets:
        for label in ["source","audit"]:
            exact_bytes(target[label], target["module"]+" "+label)
    old_source = exact_bytes(old_manifest["targets"][1]["source"], "failed source")
    new_source = exact_bytes(pins["selected_source"], "measured repaired source")
    unchanged_audit = exact_bytes(old_manifest["targets"][1]["audit"], "unchanged full19/full19 audit")
    source_peer = exact_json(pins["repair_peer"], "genuine measured-source peer37")
    assert source_peer["genuine_independent"] is True and source_peer["reviewer"] == "verification_route"
    assert source_peer["all_checks_pass"] is True and source_peer["check_count"] == 37 and source_peer["findings"] == []
    assert all(x["pass"] is True for x in source_peer["checks"])
    assert source_peer["subjects"]["old"] == old_manifest["targets"][1]["source"]
    assert source_peer["subjects"]["selected"] == pins["selected_source"] and source_peer["subjects"]["audit"] == old_manifest["targets"][1]["audit"]
    assert source_peer["complete_old_source"].encode("utf-8") == old_source
    assert source_peer["complete_selected_source"].encode("utf-8") == new_source
    assert source_peer["complete_unchanged_audit"].encode("utf-8") == unchanged_audit
    repair_raw = overlay["complete_source_repair_raw"].encode("utf-8")
    match(repair_raw, overlay["source_repair_pin"], "whole measured source repair")
    assert hashlib.sha1(b"blob "+str(len(repair_raw)).encode("ascii")+b"\0"+repair_raw).hexdigest() == overlay["source_repair_pin"]["blob"]
    repair = json.loads(repair_raw)
    op = repair["replacement"]
    before, after = op["old"].encode("utf-8"), op["new"].encode("utf-8")
    assert op["occurrences"] == old_source.count(before) == new_source.count(after) == 2
    assert old_source.replace(before,after) == new_source and new_source.replace(after,before) == old_source
    assert source_peer["subjects"]["repair"] == overlay["source_repair_pin"]
    assert old_source.replace(before,b"") == new_source.replace(after,b"")
    assert sha(old_source.replace(before,b"")) == source_peer["conservation"]["outside_identity"]["sha256"]
    assert DEPS["fresh_scope"] == {"modules":8,"endpoints":10,"explicit_inputs":172,"full_argument_counts":[[19,19],[15,6],[15],[27],[6],[23],[23],[19]],"imported_audit_processes":8,"visibility_only_helpers":0}
    limits = json.loads(json.dumps(basis["resource_limits"]))
    limits.update(native_targets=8,official_target_replays=8,explicit_imported_type_examples=10,accepted_dependency_modules=230,selected_dependency_modules=230,full_explicit_audit_arguments=172,fresh_target_imported_audit_processes=8)
    assert DEPS["resource_limits"] == limits
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["conserved_original_restore_roots"] == basis["conserved_original_restore_roots"]
    assert DEPS["requested_roots"] == sorted(set(basis["requested_roots"]) | {module})
    assert len(DEPS["requested_roots"]) == 36
    expected_roots = sorted({m for r in expected_targets for m in r["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"] == expected_roots
    assert DEPS["requested_roots"] == sorted(set(expected_roots)|set(DEPS["retained_original_restore_roots"])|set(DEPS["conserved_original_restore_roots"]))
    assert DEPS["dependency_graph"] == overlay["original_graph"]
    assert DEPS["dependency_graph"]["edges"] == basis["dependency_graph"]["edges"]
    assert DEPS["dependency_graph"]["topological_order"] == basis["dependency_graph"]["topological_order"]
    names = {r["module"] for r in DEPS["modules"]}
    assert len(names) == 230 and not names & set(TARGETS)
    rows = {r["module"]:r for r in DEPS["modules"]}
    reached = set()
    pending = list(DEPS["requested_roots"])
    while pending:
        n = pending.pop()
        if n in reached:
            continue
        assert n in rows
        reached.add(n)
        pending += [m for m in rows[n]["direct_imports"] if m.startswith("P196.")]
    assert reached == names
    assert DEPS["actual_current_kind_counts"] == {**basis["actual_current_kind_counts"],"RAW_OFFICIAL_CHECKER_RECEIPTS":63}
    assert DEPS["available_R94_originals"]["available_rows"] == basis["available_R94_originals"]["available_rows"] + [row]
    assert DEPS["available_R94_originals"]["available_raw_intakes"] == basis["available_R94_originals"]["available_raw_intakes"] + [intake]
    assert DEPS["available_R94_originals"]["available_archives"] == basis["available_R94_originals"]["available_archives"] + [archive]
    assert DEPS["available_R94_originals"]["active_R94_rows"] == 63
    assert DEPS["available_R94_originals"]["active_R94_module_names"] == sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS")
    assert DEPS["available_R94_originals"]["available_row_count"] == 108
    assert DEPS["available_R94_originals"]["available_whole_context_count"] == 42
    assert DEPS["available_R94_originals"]["archival_only_R94_module_names"] == basis["available_R94_originals"]["archival_only_R94_module_names"]
    assert DEPS["available_R94_originals"]["archival_only_R94_rows"] == 45
    assert DEPS["historical229_validation_interface"]["current_global_state"] is False
    assert DEPS["historical229_validation_interface"]["historical_READY"] == pins["READY"]
    assert DEPS["historical229_validation_interface"]["historical_originals"] == 229
    assert DEPS["historical229_validation_interface"]["current_originals"] == 230
    save("remaining8-original-success-restoration-binding.json",{
        "status":"CURRENT230_EXACT_ORIGINAL_RESTORATION_AND_REMAINING8_BOUND",
        "registry_pool":331,"registry_mutation":False,"new_registry_admission":False,
        "restored_originals":230,"new_original_success":module,"new_original_object":acceptance["object"],
        "targets":TARGETS,"endpoints":10,"full_explicit_inputs":172,
        "current_overlay":expected,"historical_validation":historical,
        "historical_execution_claimed_current":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "original_endpoint_calls":0,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
        "new_cohort_native_status":"PENDING"
    })

def remaining8_historical_original_view():
    global DEPS
    current = DEPS
    assert current["modules"][:229] == REMAINING8_HISTORICAL229_READY["modules"]
    assert len(current["modules"]) == 230
    try:
        DEPS = REMAINING8_HISTORICAL229_READY
        legacy, historical = legacy_original_view()
    finally:
        DEPS = current
    save("remaining8-historical229-validation-scope.json",{
        "status":"EXACT_HISTORICAL229_HELPER_EXECUTED_ON_ITS_AUTHENTICATED_VIEW",
        "historical_current_state":False,"historical_originals":229,
        "current_originals":230,"current_mandatory_binding":"remaining8-original-success-restoration-binding.json",
        "historical_READY":json.loads(r'''{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c233-same9-current331-READY-R2-PREPARATION_ONLY.json","blob":"fca0ea365fffd58420dc8b4dc38b1e0669ce5b49","bytes":7129184,"sha256":"129a7d2cf4ad79a9af67c3d410ca55c79e3656524649fba3e2c486c62dff9f7e"}'''),
        "original_schema_adapter_changed":False
    })
    return legacy, historical


# This is a local historical validation view, never the current global state.
# Exactly two counters change; all other READY fields, collections and rows remain.
NEXT9_HISTORICAL_POOL330_RESTORE_VIEW = json.loads(json.dumps(REMAINING8_HISTORICAL229_READY))
NEXT9_HISTORICAL_POOL330_RESTORE_VIEW["original_current_accepted_total"] = 330
NEXT9_HISTORICAL_POOL330_RESTORE_VIEW["available_R94_originals"]["current_accepted_total"] = 330

def retry11_original_closure_binding(DEPS=NEXT9_HISTORICAL_POOL330_RESTORE_VIEW):
    expected = {"basis_ready":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c223-repair14-exact-original-status-READY-R3.json","blob":"8bfbd3a5c975eff16ed7ad1f2071fcc050dab2b8","bytes":6864398,"sha256":"e3141e193c21605b60a42540f707eb02f93a3ca748eea22e059855fd24f497a3"},"provider":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/providers/c224-status-R3-original-partial-three.json","blob":"5a9be6395adbfce1fdf5696dbdad6fe161ec4d67","bytes":88748,"sha256":"ff44974ca54c735253107e475c1854030c8a47464cbe9c0bf2b8a16b299dc8e6"},"independent_intake":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c224-status-R3-original-three-independent46.json","blob":"b783d9af49ba19c2f28d6444c120a40027fdb666","bytes":819068,"sha256":"1610fcbc0168e90454bdb2608e3e1701e018558a55f9cc58f2dcc483dd8f747e"},"root_admission":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/native/c223-status-R3-three-admissions-fourth-failure-root22.json","blob":"a8af7e04e7e6473b12413884f53158c79b4a3816","bytes":361538,"sha256":"f6aa66c6f053aeb4c3cb89507b4372e53851712e4b539499b64176e64b6472b4"},"prior_admission327":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c215-next15-exact-one-root-admission327.json","blob":"5c40535ef2f0a438de72f449ecd7e506ab9ff9ba","bytes":53407,"sha256":"07c63afc622625fa11af3625dc260b692f626ed1e4147e95ea695a89542e2a14"},"pool_unit_admission326":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/intakes/c213-priority14-exact-ten-root-admission326.json","blob":"0517352f9e3a6d604eb99cfd81a45882b17379d4","bytes":264084,"sha256":"a9d9f4d7236e6c0f7ddd9f648cca204d02247a8b181e4a08bb5cbca126ecdac7"}}
    assert DEPS["current_original_extension"] == expected
    files = {row["path"]: row for row in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    def exact_json(pin, label):
        assert pin["path"] in files
        assert all(files[pin["path"]][key] == pin[key] for key in ["blob", "bytes", "sha256"])
        path = ROOT / relative(pin["path"])
        assert path.is_file() and not path.is_symlink(), pin["path"]
        data = path.read_bytes()
        match(data, pin, label)
        return json.loads(data)
    basis = exact_json(expected["basis_ready"], "whole executed status-R3 original226 basis")
    provider = exact_json(expected["provider"], "original status-R3 three-module provider")
    intake = exact_json(expected["independent_intake"], "independent original-three complete intake46")
    admission = exact_json(expected["root_admission"], "root original-three admission22")
    prior = exact_json(expected["prior_admission327"], "prior exact-one module admission327")
    unit = exact_json(expected["pool_unit_admission326"], "prior ten-module fifteen-endpoint admission326")
    assert intake["all_checks_pass"] is True and admission["all_checks_pass"] is True
    assert prior["all_checks_pass"] is True and unit["all_checks_pass"] is True
    assert unit["decision"]["previous_admitted_total"] == 316 and unit["decision"]["additions"] == 10
    assert unit["decision"]["accepted_endpoints"] == 15 and unit["decision"]["new_admitted_total"] == 326
    assert prior["decision"]["previous_admitted_total"] == 326 and prior["decision"]["additions"] == 1 and prior["decision"]["new_admitted_total"] == 327
    assert basis["original_current_accepted_total"] == 327
    expected_names = ["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine"]
    assert admission["status"] == "THREE_MODULES_FOUR_ENDPOINTS_ACCEPTED_FOURTH_COMPILE_FAILED_TEN_UNATTEMPTED"
    assert admission["accepted_module_delta"] == 3 and admission["accepted_endpoint_delta"] == 4
    assert [row["module"] for row in admission["accepted"]] == expected_names
    assert sum(len(row["endpoints"]) for row in admission["accepted"]) == 4
    assert provider["independent_original_intake"] == expected["independent_intake"]
    assert provider["root_intake"] is None
    assert provider["validation"]["root_admission"] is None
    assert provider["validation"]["pool_unit"] == "original module admissions; public endpoints are tracked separately"
    assert intake["executed_inputs"]["READY"] == expected["basis_ready"]
    assert intake["source_commit"] == admission["candidate"] == "41dba0e6e12c5cdbdab7999d5d45bf565b64f37e"
    assert intake["evidence_commit"] == admission["evidence_commit"]["sha"] == "1f2ef297ce8ead163df2222607a101f30e6b27c6"
    assert int(intake["run_id"]) == 52180574364 and int(intake["job_id"]) == 161356788120 and int(intake["attempt"]) == 1
    assert intake["scope"]["completed_modules"] == 3 and intake["scope"]["completed_endpoints"] == 4 and intake["scope"]["completed_explicit_inputs"] == 32
    assert intake["scope"]["strict_successful_stages"] == 9 and intake["scope"]["prior_originals"] == 226
    assert intake["scope"]["selected_modules"] == 14 and intake["scope"]["selected_endpoints"] == 22 and intake["scope"]["selected_inputs"] == 218
    assert intake["global_acceptance"] is None and intake["findings"] == []
    assert intake["original_endpoint"]["state"] == "CLOSED1" and intake["original_endpoint"]["root_original_acquisitions"] == 1 and intake["original_endpoint"]["reviewer_original_acquisitions"] == 0
    assert admission["original_endpoint_acquisitions"] == 1 and admission["opaque_bytes_requested"] == 0
    assert admission["complete_publication"] == intake["complete_publication"]
    assert admission["publication"] == intake["publication"] == {"blob":"594a3ff11f0d2fe788f41f30485747cdc47ebaef","bytes":30257,"sha256":"35d2cf8bb636e25c24543fcf792d15e88af5d9fef30629f202f116ee021f3f8d","path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52180574364-1/PUBLICATION.json"}
    assert len(basis["modules"]) == 226 and len(basis["archives"]) == 31 and len(basis["raw_intakes"]) == 20 and len(basis["reports"]) == 1
    assert len(provider["rows"]) == 3 and len(provider["archives"]) == len(provider["raw_intakes"]) == 1 and provider["reports"] == []
    assert provider["completed_modules"] == 3 and provider["completed_endpoints"] == 4 and provider["completed_explicit_inputs"] == 32 and provider["global_acceptance"] is None
    assert provider["accepted_modules"] == [row["module"] for row in provider["rows"]] == expected_names
    for index, row in enumerate(provider["rows"]):
        accepted = admission["accepted"][index]
        target = intake["whole_original_target_records"][index]
        assert row["module"] == accepted["module"] == target["module"]
        assert row["direct_imports"] == target["imports"]
        assert row["raw_provenance"]["endpoints"] == accepted["endpoints"] == target["endpoints"]
        assert accepted["source"] == target["source"]
        assert all(row["source"][key] == target["source"][key] for key in ["bytes", "sha256"])
        assert all(row["object"][key] == accepted["object"][key] for key in ["bytes", "sha256"])
        assert all(row["raw_provenance"]["audit_source"][key] == target["audit"][key] for key in ["bytes", "sha256"])
    assert provider["unattempted_modules"] == intake["unattempted_modules"] == ["P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"]
    assert [row["module"] for row in admission["unattempted"]] == intake["unattempted_modules"]
    assert admission["failed_target"] == intake["failed_module"]
    assert intake["failed_module"]["module"] == provider["original_failure"]["module"] == "P196.Direct196Nongrowth.FiveLargeFourthIncoming"
    assert DEPS["modules"] == basis["modules"] + provider["rows"]
    assert DEPS["archives"] == basis["archives"] + provider["archives"]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + provider["raw_intakes"]
    for key in ["reports", "original_schema_adapter", "legacy_original_view", "canonical_report_routing", "original_closure_extension"]:
        assert DEPS[key] == basis[key], key
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 229
    assert len(DEPS["archives"]) == 32 and len(DEPS["raw_intakes"]) == 21 and len(DEPS["reports"]) == 1
    assert DEPS["original_current_accepted_total"] == prior["decision"]["new_admitted_total"] + admission["accepted_module_delta"] == 330
    assert DEPS["conserved_original_restore_roots"] == sorted(basis["conserved_original_restore_roots"] + ["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual"]) == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"] == ["P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.StrongFourNineTerminalProduct"]
    assert DEPS["fresh_import_roots"] == ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Prefix10171.Branch1279.PhysicalTransport"]
    assert DEPS["requested_roots"] == sorted(set(DEPS["fresh_import_roots"]) | set(DEPS["retained_original_restore_roots"]) | set(DEPS["conserved_original_restore_roots"])) == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Foundations.LychrelDigitSums","P196.Prefix10171.Branch1279.PhysicalTransport"]
    previous_available = basis["available_R94_originals"]
    available = DEPS["available_R94_originals"]
    assert available["available_rows"] == previous_available["available_rows"] + provider["rows"]
    assert available["available_archives"] == previous_available["available_archives"] + provider["archives"]
    assert available["available_raw_intakes"] == previous_available["available_raw_intakes"] + provider["raw_intakes"]
    assert available["reports"] == previous_available["reports"]
    assert len(available["available_rows"]) == available["available_row_count"] == 107
    assert len(available["available_raw_intakes"]) == available["available_whole_context_count"] == 41
    assert available["current_accepted_total"] == 330 and available["active_R94_rows"] == 62 and available["archival_only_R94_rows"] == 45
    assert available["active_R94_fields_describe_current226_proposal"] is False and available["active_R94_fields_describe_current229_proposal"] is True
    for key in basis:
        if key.startswith("original_failed_"):
            assert DEPS[key] == basis[key], key
    assert DEPS["pending_source_queue"] == basis["pending_source_queue"]
    historical_binding = repair14_original_closure_binding(basis)
    binding = {
        "status": "EXACT_CURRENT226_PLUS_ORIGINAL_STATUS_R3_THREE_BOUND",
        "input_pins": expected,
        "complete_historical226_binding": historical_binding,
        "original_new_modules": expected_names,
        "whole_new_global_acceptance": None,
        "original_failed_module": "P196.Direct196Nongrowth.FiveLargeFourthIncoming",
        "original_unattempted_modules": ["P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"],
        "selected_original_modules": 229,
        "selected_archives": 32, "selected_raw_intakes": 21, "selected_full_reports": 1,
        "available_original_rows": 107, "available_whole_contexts": 41,
        "conserved_original_restore_roots": DEPS["conserved_original_restore_roots"],
        "requested_roots": DEPS["requested_roots"],
        "admitted_pool": 330, "admitted_pool_unit": "original module admissions",
        "accepted_dependency_rebuilds": 0, "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0
    }
    save("retry11-original-three-context-binding.json", binding)
    return binding

# Exact direct8 runtime projection; full current284 remains a separate historical view.
DIRECT8_RUNTIME10_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c309-direct8-runtime10-selection-PREPARATION_ONLY.json","blob":"e6d46cb70938ab0ca749baf520c0bdb1f4313625","bytes":88406,"sha256":"8e20d765537702f7d26c5526d5279ac06d2029a66aa62a74a12e108b17955238"}
DIRECT8_RUNTIME10_READY_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c309-direct8-runtime10-READY-PREPARATION_ONLY.json","blob":"6aaa426881d8234f4b9954048fa80b6e5b67cf92","bytes":249374,"sha256":"71f2271484bc0f54c6905ebcfacf7a1bfd93aa96c8e2af84a15eee83c77643a8"}
DIRECT8_RUNTIME10_VIEWS = None

def direct8_runtime10_historical_views():
    global DIRECT8_RUNTIME10_VIEWS
    if DIRECT8_RUNTIME10_VIEWS is None:
        selection = canonical239_exact_json(DIRECT8_RUNTIME10_SELECTION_PIN, "direct8 runtime10 selection")
        historical_ready = canonical239_exact_json(selection["historical"]["READY"], "literal full current284 provenance READY")
        historical_manifest = canonical239_exact_json(selection["historical"]["manifest"], "literal full current284 actual manifest")
        assert len(historical_ready["modules"]) == 284 and len(historical_ready["archives"]) == 43
        assert len(historical_ready["raw_intakes"]) == 32 and len(historical_ready["reports"]) == 2
        assert selection["historical"]["known_originals"] == 290 and selection["historical"]["registered_pool"] == 331
        assert historical_manifest["execution"]["accepted_dependency_modules"] == 284
        DIRECT8_RUNTIME10_VIEWS = (selection,historical_ready,historical_manifest)
    return DIRECT8_RUNTIME10_VIEWS

def direct8_runtime10_legacy_view():
    global MANIFEST, DEPS, TARGETS
    selection,historical_ready,historical_manifest = direct8_runtime10_historical_views()
    current_manifest,current_deps,current_targets = MANIFEST,DEPS,TARGETS
    try:
        MANIFEST,DEPS,TARGETS = historical_manifest,historical_ready,[r["module"] for r in historical_manifest["targets"]]
        legacy,historical = canonical284_historical283_original_view()
    finally:
        MANIFEST,DEPS,TARGETS = current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    return legacy,historical

def direct8_runtime10_original_context(adapter,reports):
    global MANIFEST, DEPS, TARGETS
    selection,historical_ready,historical_manifest = direct8_runtime10_historical_views()
    current_manifest,current_deps,current_targets = MANIFEST,DEPS,TARGETS
    try:
        MANIFEST,DEPS,TARGETS = historical_manifest,historical_ready,[r["module"] for r in historical_manifest["targets"]]
        whole_reports = {r["id"]:accepted_report(r) for r in DEPS["reports"]}
        assert set(whole_reports) == {"original-full","incoming-original-full"}
        legacy,historical = canonical284_historical283_original_view()
        legacy_reports = canonical239_report_legacy_view(DEPS,legacy,whole_reports,MANIFEST)
        schema_context = adapter.prepare(legacy,historical,legacy_reports,original_bytes,audit_axioms,ROOT,relative,match,save)
        legacy_r1_exact_git_blob_transport(schema_context)
    finally:
        MANIFEST,DEPS,TARGETS = current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    assert set(reports) == {"original-full"} and reports["original-full"] == whole_reports["original-full"]
    save("direct8-runtime10-original-context.json",{
        "status":"FULL_HISTORICAL_METADATA_VALIDATED_WITH_LAZY_SELECTED_PAYLOADS",
        "historical_READY":selection["historical"]["READY"],"historical_originals":284,
        "legacy_metadata_rows":166,"runtime_legacy_modules":["P196.Foundations.LychrelDigitSums"],
        "runtime_originals":10,"runtime_reports":["original-full"],
        "historical_report_ids":sorted(whole_reports),"native_proof_execution":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    return schema_context

def direct8_runtime10_binding():
    global MANIFEST, DEPS, TARGETS
    selection,historical_ready,historical_manifest = direct8_runtime10_historical_views()
    scope = {"fresh_modules":8,"endpoints":21,"explicit_inputs":326,"runtime_originals":10,
        "archives":6,"raw_intakes":4,"reports":1,"restore_roots":3,"project_nodes":18,
        "project_edges":22,"historical_selected_originals":284,"historical_known_originals":290,
        "registered_pool":331}
    assert selection["schema"] == "P196_DIRECT8_RUNTIME10_SELECTION_V1" and selection["scope"] == scope
    assert selection["current6_outcome"] is None and selection["new_current6_originals_selected"] == 0
    assert selection["historical"]["READY"]["blob"] == "72ac1277e8a29af05aee0dcfdec575a3d178eb12"
    assert selection["historical"]["manifest"]["blob"] == "269c630c8e440f7b587236ee04743b0c9a5c34f2"
    assert canonical239_exact_json(DIRECT8_RUNTIME10_READY_PIN, "exact runtime10 dependency projection") == DEPS
    targets = selection["targets"]
    assert targets == MANIFEST["targets"] and [r["module"] for r in targets] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 8
    assert sum(len(r["endpoints"]) for r in targets) == 21
    assert sum(sum(row) for row in selection["full_explicit_inputs"]) == 326
    assert DEPS["schema"] == "P196_DIRECT8_RUNTIME10_DEPENDENCIES_V1"
    assert DEPS["status"] == "READY_EXACT_ORIGINAL_INPUTS" and not DEPS["required_pending_modules"]
    assert DEPS["selection"] == DIRECT8_RUNTIME10_SELECTION_PIN and DEPS["historical_provenance"] == selection["historical"]
    full_modules = {r["module"]:r for r in historical_ready["modules"]}
    assert len(full_modules) == 284
    assert DEPS["modules"] == [full_modules[m] for m in selection["runtime_original_modules"]]
    assert len(DEPS["modules"]) == DEPS["selected_module_count"] == 10
    assert len(set(selection["runtime_original_modules"])) == 10
    for role,ids in [("archives",selection["archive_ids"]),("raw_intakes",selection["raw_intake_ids"]),("reports",selection["report_ids"])]:
        prior = {r["id"]:r for r in historical_ready[role]}
        assert len(prior) == len(historical_ready[role])
        assert DEPS[role] == [prior[i] for i in ids] and len(set(ids)) == len(ids)
    assert len(DEPS["archives"]) == 6 and len(DEPS["raw_intakes"]) == 4 and len(DEPS["reports"]) == 1
    assert DEPS["reports"][0]["id"] == "original-full"
    for key in selection["literal_historical_runtime_fields"]:
        assert DEPS[key] == historical_ready[key], key
    assert DEPS["original_cache_provenance"] is None
    assert DEPS["original_schema_adapter"]["native_proof_execution"] is False
    bindings = {r["module"]:r for r in DEPS["modules"]}
    fresh_roots = sorted({m for r in targets for m in r["imports"] if m.startswith("P196.") and m not in TARGETS})
    assert fresh_roots == selection["requested_roots"] == DEPS["requested_roots"] == DEPS["fresh_import_roots"]
    assert len(fresh_roots) == 3 and DEPS["retained_original_restore_roots"] == []
    assert DEPS["conserved_original_restore_roots"] == []
    reached = set()
    pending = list(fresh_roots)
    while pending:
        module = pending.pop()
        if module in reached: continue
        assert module in bindings and module not in TARGETS
        reached.add(module)
        for imported in bindings[module]["direct_imports"]:
            if imported.startswith("P196."): pending.append(imported)
            else: assert imported.split(".")[0] in {"Init","Std","Lean"}
    assert reached == set(bindings)
    kinds = {k:sum(r["acceptance_kind"] == k for r in bindings.values()) for k in selection["original_kind_counts"]}
    assert kinds == DEPS["actual_current_kind_counts"] == selection["original_kind_counts"]
    assert kinds["LEGACY_ORIGINAL_ACCEPTED"] == 1 and kinds["RAW_OFFICIAL_CHECKER_RECEIPTS"] == 8 and kinds["ORIGINAL_CANONICAL_REPORT"] == 1
    assert sum(kinds.values()) == 10
    archive_ids,raw_ids,report_ids = set(),set(),set()
    def visit(value):
        if not isinstance(value,(list,dict)): return
        if isinstance(value,dict):
            for key in ["archive_id","archive"]:
                if isinstance(value.get(key),str): archive_ids.add(value[key])
            if isinstance(value.get("intake_id"),str): raw_ids.add(value["intake_id"])
            if isinstance(value.get("report_id"),str): report_ids.add(value["report_id"])
            children = value.values()
        else: children = value
        for child in children: visit(child)
    for row in bindings.values(): visit(row)
    archive_map = {r["id"]:r for r in DEPS["archives"]}
    pending_archives = list(archive_ids)
    while pending_archives:
        name = pending_archives.pop()
        assert name in archive_map
        parent = archive_map[name].get("parent")
        if parent and parent not in archive_ids:
            archive_ids.add(parent);pending_archives.append(parent)
    assert archive_ids == set(selection["archive_ids"]) == set(archive_map)
    assert raw_ids == set(selection["raw_intake_ids"]) and report_ids == {"original-full"}
    assert archive_map["gate5"]["original_provider"] and "parts" not in archive_map["gate5"]
    assert DEPS["dependency_graph"] == selection["dependency_graph"]
    assert DEPS["resource_limits"] == MANIFEST["execution"] == selection["execution"]
    assert MANIFEST["execution"]["accepted_dependency_source_rebuilds"] == 0 and MANIFEST["execution"]["accepted_dependency_kernel_replays"] == 0

    source_selection = canonical239_exact_json(selection["source_inputs"]["source_selection"], "reviewed direct8 source selection")
    source_context = canonical239_exact_json(selection["source_inputs"]["source_context"], "reviewed direct8 original import context")
    source_authorities = canonical239_exact_json(selection["source_inputs"]["source_authorities"], "direct8 exact source authorities")
    assert source_selection["targets"] == selection["source_target_records"]
    assert source_context["original_descriptors"] == DEPS["modules"]
    assert (source_authorities.get("rows") or source_authorities.get("source_authorities")) == selection["source_authorities"]
    assert [r["module"] for r in selection["source_target_records"]] == TARGETS
    for source_target,target,authority in zip(selection["source_target_records"],targets,selection["mounted_source_authorities"]):
        assert source_target["source"] == target["source"] and source_target["audit"] == target["audit"]
        assert source_target["direct_imports"] == target["imports"] and source_target["qualified_endpoints"] == target["endpoints"]
        assert source_target["source_authority"]["module"] == authority["module"] == target["module"]
        assert all(source_target["source_authority"]["pin"][k] == authority["runtime_pin"][k] for k in ["blob","bytes","sha256"])
        canonical239_exact_json(authority["runtime_pin"], "selected source authority "+target["module"])
    parent_review = canonical239_exact_json(selection["source_inputs"]["parent7_review"], "independent parent seven selection172")
    assert parent_review["genuine_independent_selection_review"] is True and parent_review["all_checks_pass"] is True
    assert parent_review["check_count"] == 172 and parent_review["blocking_findings"] == [] and parent_review["subject_corrections"] == []
    assert parent_review["reviewed_inputs"]["S"] == selection["source_inputs"]["parent7_selection"]
    for pin in selection["source_inputs"].values():
        canonical239_exact_bytes(pin, "exact direct8 ordinary input")
    key = "direct8_runtime10"
    assert key not in historical_manifest["provenance"]
    layer = MANIFEST["provenance"][key]
    assert layer["schema"] == "P196_DIRECT8_RUNTIME10_ACTUAL_LAYER_V1"
    assert layer["selection"] == DIRECT8_RUNTIME10_SELECTION_PIN and layer["READY"] == DIRECT8_RUNTIME10_READY_PIN
    assert layer["historical_manifest"] == selection["historical"]["manifest"] and layer["historical_READY"] == selection["historical"]["READY"]
    assert layer["scope"] == scope and layer["current6_outcome_assumed"] is False
    controls_pin = layer["controls"]
    controls = canonical239_exact_json(controls_pin, "direct8 runtime10 selected controls")
    assert controls["schema"] == "P196_DIRECT8_RUNTIME10_CONTROLS_V1" and controls["scope"] == scope
    assert controls["selection"] == DIRECT8_RUNTIME10_SELECTION_PIN and controls["READY"] == DIRECT8_RUNTIME10_READY_PIN
    assert controls["targets"] == targets and controls["execution"] == MANIFEST["execution"]
    assert controls["baseline_controls"] == selection["historical"]["controls"]
    assert controls["source_authorities"] == selection["mounted_source_authorities"]
    for name,pin in controls["selected"].items():
        raw = canonical239_exact_bytes(pin, "exact direct8 "+name)
        if name in controls["complete_sources"]:
            assert raw.decode("utf-8") == controls["complete_sources"][name]
    conservation = canonical239_exact_json(controls["code_conservation"], "whole direct8 source conservation")
    assert conservation["baseline_runner"] == selection["historical"]["runner"]
    assert conservation["proof_loop"]["bytes"] == 3310
    assert conservation["proof_loop"]["sha256"] == "57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10"
    assert controls["complete_sources"]["runner"].count(conservation["proof_loop"]["source"]) == 1
    assert conservation["unchanged_function_count"] == 62 and len(conservation["protected_function_bodies"]) == 62
    data = canonical239_exact_json(layer["independent_DATA"], "genuine independent direct8 runtime DATA")
    assert data["all_checks_pass"] is True and data["check_count"] > 0
    assert data.get("genuine_independent_DATA") is True or (data.get("genuine_independent_review") is True and data.get("whole_DATA") is True)
    assert data["blocking_findings"] == [] and data["subject_corrections"] == []
    reviewed = data.get("reviewed_output_pins") or data.get("output_pins")
    assert reviewed["selection"] == DIRECT8_RUNTIME10_SELECTION_PIN and reviewed["READY"] == DIRECT8_RUNTIME10_READY_PIN
    assert reviewed["controls"] == controls_pin and reviewed["runner"] == controls["selected"]["runner"]

    assert MANIFEST["provenance"]["READY"] == DIRECT8_RUNTIME10_READY_PIN
    assert MANIFEST["provenance"]["current_controls"] == controls_pin
    assert MANIFEST["provenance"]["source_inventory"] == controls["selected"]["target_projection"]
    assert MANIFEST["provenance"]["scope"] == scope
    assert MANIFEST["provenance"]["selected_source_reviews"] == selection["mounted_source_authorities"]
    changed = ["READY","current_controls","source_inventory","scope","selected_source_reviews"]
    assert set(layer["old_provenance_preimages"]) == set(changed)
    recovered = dict(MANIFEST)
    recovered["provenance"] = dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    for name in changed:
        assert layer["old_provenance_preimages"][name] == historical_manifest["provenance"][name]
        recovered["provenance"][name] = layer["old_provenance_preimages"][name]
    recovered["targets"] = historical_manifest["targets"]
    recovered["execution"] = historical_manifest["execution"]
    recovered["files"] = historical_manifest["files"]
    assert recovered == historical_manifest
    files = {r["path"]:r for r in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    gate = selection["gate_directory"]
    same_pin = lambda a,b: all(a[k] == b[k] for k in ["blob","bytes","sha256"])
    for alias,name in [("run_gate.py","runner"),("target-registry.json","registry")]:
        assert same_pin(files[gate+alias],controls["selected"][name])
    assert same_pin(files[gate+"dependency-carriers.json"],DIRECT8_RUNTIME10_READY_PIN)
    assert gate+"gate_manifest.json" not in files and selection["workflow_alias"] not in files
    aliases = {gate+"run_gate.py",gate+"target-registry.json",gate+"dependency-carriers.json"}
    for row in historical_manifest["files"]:
        if row["path"] not in aliases: assert files[row["path"]] == row
    required = [DIRECT8_RUNTIME10_SELECTION_PIN,DIRECT8_RUNTIME10_READY_PIN,controls_pin,
        controls["code_conservation"],layer["independent_DATA"]]+list(controls["selected"].values())+list(selection["source_inputs"].values())
    required += [r["runtime_pin"] for r in selection["mounted_source_authorities"]]
    required += [selection["historical"]["READY"],selection["historical"]["manifest"]]
    required += [r[k] for r in targets for k in ["source","audit"]]
    for pin in required: assert files[pin["path"]] == pin, pin["path"]
    assert layer["selected_workflow_template"] == controls["selected"]["workflow_template"]
    current_manifest,current_deps,current_targets = MANIFEST,DEPS,TARGETS
    historical_ready_text = json.dumps(historical_ready,sort_keys=True)
    historical_manifest_text = json.dumps(historical_manifest,sort_keys=True)
    try:
        MANIFEST,DEPS,TARGETS = historical_manifest,historical_ready,[r["module"] for r in historical_manifest["targets"]]
        canonical284_remaining6_binding()
    finally:
        MANIFEST,DEPS,TARGETS = current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    assert json.dumps(historical_ready,sort_keys=True) == historical_ready_text
    assert json.dumps(historical_manifest,sort_keys=True) == historical_manifest_text
    save("direct8-runtime10-selection-binding.json",{
        "status":"EXACT_RUNTIME10_AFTER_COMPLETE_HISTORICAL284_VALIDATION",
        "selection":DIRECT8_RUNTIME10_SELECTION_PIN,"READY":DIRECT8_RUNTIME10_READY_PIN,
        "controls":controls_pin,"independent_DATA":layer["independent_DATA"],
        "historical":selection["historical"],"scope":scope,"targets":TARGETS,
        "runtime_original_modules":selection["runtime_original_modules"],"runtime_originals":10,
        "known_originals_at_historical_basis":290,"historical_selected_originals":284,
        "current6_outcome_assumed":False,"new_current6_originals_selected":0,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})


# Exact first-source proof repair; all prior direct8 runtime10 validation remains literal.
DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c313-direct8-runtime10-proof-R1-selection-PREPARATION_ONLY.json","blob":"51c8a155cd897db6d20f7bb87d2b18919847e87b","bytes":27187,"sha256":"af8ed0ae526cbf19cc28a2575d6723cb01f4be49ae5f6d359f6d263e8b89bd74"}

def direct8_runtime10_source_repair_R1_binding():
    global MANIFEST, DEPS, TARGETS
    overlay = canonical239_exact_json(DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN, "direct8 first-source proof R1 selection")
    assert overlay["schema"] == "P196_DIRECT8_RUNTIME10_SOURCE_REPAIR_R1_SELECTION_V1"
    assert overlay["selected_first_source"]["blob"] == "88e54f8bdc9cacc5d3c94e93da7750b4cc3b0d7e"
    assert overlay["old_first_source"]["blob"] == "696620d895784de0871ba567807a958fbd82c42c"
    baseline = overlay["baseline"]
    assert baseline["manifest"]["blob"] == "b9067d7b48afbaf7bb292977f0795ed0c34c01a2"
    assert baseline["selection"] == DIRECT8_RUNTIME10_SELECTION_PIN
    assert baseline["READY"] == DIRECT8_RUNTIME10_READY_PIN
    old_manifest = canonical239_exact_json(baseline["manifest"], "complete previously executed direct8 manifest")
    old_selection = canonical239_exact_json(baseline["selection"], "literal old direct8 selection")
    assert canonical239_exact_json(baseline["READY"], "unchanged runtime10 READY") == DEPS
    old_controls = canonical239_exact_json(baseline["controls"], "literal old direct8 controls")
    assert old_controls["selected"]["runner"] == baseline["runner"]
    assert old_controls["selected"]["registry"] == baseline["registry"]
    assert old_controls["selected"]["validator"] == baseline["validator"]
    assert old_selection["targets"] == old_manifest["targets"]
    assert overlay["scope"] == old_selection["scope"]
    scope = overlay["scope"]
    assert scope["fresh_modules"] == 8 and scope["endpoints"] == 21 and scope["explicit_inputs"] == 326
    assert scope["runtime_originals"] == 10 and scope["archives"] == 6 and scope["restore_roots"] == 3
    assert scope["raw_intakes"] == 4 and scope["reports"] == 1
    assert overlay["new_originals_selected"] == 0 and overlay["new_accepted_provider"] is None
    expected_targets = json.loads(json.dumps(old_manifest["targets"]))
    assert expected_targets[0]["module"] == "P196.Direct196Nongrowth.TwoNineEvenThirdOlderGrowth"
    assert expected_targets[0]["source"] == overlay["old_first_source"]
    assert expected_targets[0]["audit"] == overlay["unchanged_first_audit"]
    expected_targets[0]["source"] = overlay["selected_first_source"]
    assert overlay["targets"] == MANIFEST["targets"] == expected_targets
    assert MANIFEST["targets"][1:] == old_manifest["targets"][1:]
    assert [r["audit"] for r in MANIFEST["targets"]] == [r["audit"] for r in old_manifest["targets"]]
    assert [r["module"] for r in MANIFEST["targets"]] == TARGETS == DEPS["selected_target_order"]
    assert len(TARGETS) == len(set(TARGETS)) == 8
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"]) == 21
    assert MANIFEST["execution"] == old_manifest["execution"] == DEPS["resource_limits"]
    assert DEPS["modules"] and len(DEPS["modules"]) == 10 and DEPS["selected_module_count"] == 10

    old_source = canonical239_exact_bytes(overlay["old_first_source"], "historical failed first source").decode("utf-8")
    selected_source = canonical239_exact_bytes(overlay["selected_first_source"], "selected proof-only R1 first source").decode("utf-8")
    audit = canonical239_exact_bytes(overlay["unchanged_first_audit"], "unchanged first full8/full12 audit").decode("utf-8")
    repair = canonical239_exact_json(overlay["source_conservation"], "whole first-source proof inverse")
    peer = canonical239_exact_json(overlay["independent_source_review"], "genuine root22 proof repair authority")
    assert repair["old_source"] == overlay["old_first_source"] and repair["selected_source"] == overlay["selected_first_source"]
    assert repair["unchanged_audit"] == overlay["unchanged_first_audit"]
    assert repair["complete_old_source"] == old_source and repair["complete_selected_source"] == selected_source
    assert repair["complete_imported_audit"] == audit and repair["resource_changes"] == []
    before,after = repair["edit"]["before"],repair["edit"]["after"]
    assert old_source.count(before) == selected_source.count(after) == 1
    assert old_source.replace(before,after,1) == selected_source
    assert selected_source.replace(after,before,1) == old_source
    assert len(selected_source.encode("utf-8"))-len(old_source.encode("utf-8")) == repair["edit"]["delta_bytes"] == 535
    assert peer["reviewer"] == "root" and peer["source_author"] == "verification_route"
    assert peer["all_checks_pass"] is True and peer["check_count"] == len(peer["checks"]) == 22
    assert all(r["pass"] is True for r in peer["checks"])
    assert peer["source"] == overlay["selected_first_source"] and peer["old_source"] == overlay["old_first_source"]
    assert peer["audit"] == overlay["unchanged_first_audit"] and peer["native"] == "NOT_RUN"

    old_outcomes = canonical239_exact_json(overlay["saved_failure"]["outcomes"], "saved prior failed direct8 outcomes")
    old_compile = canonical239_exact_json(overlay["saved_failure"]["compile_meta"], "saved prior first-source compile metadata")
    canonical239_exact_bytes(overlay["saved_failure"]["compile_log"], "saved prior first-source compiler diagnostic")
    assert old_outcomes["run_id"] == "52458735053" and old_outcomes["attempt"] == "1"
    assert old_outcomes["mathematical_acceptance_present"] is False and old_outcomes["module_acceptances"] == []
    assert old_outcomes["outcomes"]["GATE_OUTCOME"] == "failure"
    assert old_compile["status"] == "failed" and old_compile["returncode"] == 1
    assert old_compile["log_bytes"] == overlay["saved_failure"]["compile_log"]["bytes"]
    assert old_compile["log_sha256"] == overlay["saved_failure"]["compile_log"]["sha256"]

    key = "direct8_source_repair_R1"
    assert key not in old_manifest["provenance"]
    layer = MANIFEST["provenance"][key]
    assert layer["schema"] == "P196_DIRECT8_RUNTIME10_SOURCE_REPAIR_R1_ACTUAL_LAYER_V1"
    assert layer["selection_overlay"] == DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN
    assert layer["baseline_manifest"] == baseline["manifest"] and layer["baseline_READY"] == baseline["READY"]
    assert layer["scope"] == scope and layer["new_originals_selected"] == 0
    controls_pin = layer["controls"]
    controls = canonical239_exact_json(controls_pin, "current proof-only R1 controls")
    assert controls["schema"] == "P196_DIRECT8_RUNTIME10_SOURCE_REPAIR_R1_CONTROLS_V1"
    assert controls["selection_overlay"] == DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN
    assert controls["baseline_controls"] == baseline["controls"] and controls["READY"] == baseline["READY"]
    assert controls["targets"] == MANIFEST["targets"] and controls["execution"] == MANIFEST["execution"]
    assert controls["scope"] == scope and controls["registry"] == baseline["registry"]
    assert controls["source_authorities"] == overlay["selected_source_authorities"]
    for name,pin in controls["selected"].items():
        raw = canonical239_exact_bytes(pin, "exact R1 "+name)
        if name in controls["complete_sources"]:
            assert raw.decode("utf-8") == controls["complete_sources"][name]
    conservation = canonical239_exact_json(controls["code_conservation"], "whole R1 controller inverse")
    assert conservation["baseline_runner"] == baseline["runner"]
    assert conservation["baseline_validator"] == baseline["validator"]
    assert conservation["READY_unchanged"] == baseline["READY"] and conservation["registry_unchanged"] == baseline["registry"]
    assert conservation["proof_loop"]["bytes"] == 3310
    assert conservation["proof_loop"]["sha256"] == "57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10"
    assert controls["complete_sources"]["runner"].count(conservation["proof_loop"]["source"]) == 1
    assert conservation["all_old_function_bodies_literal"] is True
    data = canonical239_exact_json(layer["independent_DATA"], "genuine independent proof-only retry DATA")
    assert data["all_checks_pass"] is True and data["check_count"] > 0
    assert data.get("genuine_independent_DATA") is True or (data.get("genuine_independent_review") is True and data.get("whole_DATA") is True)
    assert data["blocking_findings"] == [] and data["subject_corrections"] == []
    reviewed = data.get("reviewed_output_pins") or data.get("output_pins")
    assert reviewed["selection_overlay"] == DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN
    assert reviewed["controls"] == controls_pin and reviewed["runner"] == controls["selected"]["runner"]
    assert reviewed["validator"] == controls["selected"]["validator"]
    assert reviewed["workflow_template"] == controls["selected"]["workflow_template"]
    assert MANIFEST["provenance"]["READY"] == baseline["READY"]
    assert MANIFEST["provenance"]["scope"] == old_manifest["provenance"]["scope"]
    assert MANIFEST["provenance"]["current_controls"] == controls_pin
    assert MANIFEST["provenance"]["source_inventory"] == DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN
    assert MANIFEST["provenance"]["selected_source_reviews"] == overlay["selected_source_authorities"]
    changed = ["current_controls","source_inventory","selected_source_reviews"]
    assert set(layer["old_provenance_preimages"]) == set(changed)
    recovered = dict(MANIFEST)
    recovered["provenance"] = dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    for name in changed:
        assert layer["old_provenance_preimages"][name] == old_manifest["provenance"][name]
        recovered["provenance"][name] = layer["old_provenance_preimages"][name]
    recovered["targets"] = old_manifest["targets"]
    recovered["files"] = old_manifest["files"]
    assert recovered == old_manifest
    files = {r["path"]:r for r in MANIFEST["files"]}
    assert len(files) == len(MANIFEST["files"])
    gate = old_selection["gate_directory"]
    same_pin = lambda a,b: all(a[k] == b[k] for k in ["blob","bytes","sha256"])
    assert same_pin(files[gate+"run_gate.py"],controls["selected"]["runner"])
    assert same_pin(files[gate+"dependency-carriers.json"],baseline["READY"])
    assert same_pin(files[gate+"target-registry.json"],baseline["registry"])
    assert gate+"gate_manifest.json" not in files and old_selection["workflow_alias"] not in files
    for row in old_manifest["files"]:
        if row["path"] != gate+"run_gate.py":
            assert files[row["path"]] == row
    required = [DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN,controls_pin,controls["code_conservation"],layer["independent_DATA"],
        baseline["manifest"],baseline["READY"],baseline["controls"],baseline["selection"],baseline["runner"],baseline["registry"],
        overlay["source_conservation"],overlay["independent_source_review"],overlay["repair_handoff"]]
    required += list(controls["selected"].values())+list(overlay["saved_failure"].values())
    required += [r[k] for r in MANIFEST["targets"] for k in ["source","audit"]]
    for pin in required:
        assert files[pin["path"]] == pin, pin["path"]
    assert layer["selected_workflow_template"] == controls["selected"]["workflow_template"]

    current_manifest,current_deps,current_targets = MANIFEST,DEPS,TARGETS
    old_text = json.dumps(old_manifest,sort_keys=True)
    deps_text = json.dumps(DEPS,sort_keys=True)
    try:
        MANIFEST,DEPS,TARGETS = old_manifest,current_deps,[r["module"] for r in old_manifest["targets"]]
        direct8_runtime10_binding()
    finally:
        MANIFEST,DEPS,TARGETS = current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    assert json.dumps(old_manifest,sort_keys=True) == old_text and json.dumps(DEPS,sort_keys=True) == deps_text
    save("direct8-runtime10-source-repair-R1-binding.json",{
        "status":"EXACT_FIRST_SOURCE_PROOF_REPAIR_AFTER_COMPLETE_HISTORICAL_VALIDATION",
        "selection_overlay":DIRECT8_SOURCE_REPAIR_R1_SELECTION_PIN,"controls":controls_pin,
        "independent_DATA":layer["independent_DATA"],"independent_source_review":overlay["independent_source_review"],
        "baseline_manifest":baseline["manifest"],"unchanged_READY":baseline["READY"],
        "unchanged_registry":baseline["registry"],"scope":scope,"targets":TARGETS,
        "selected_first_source":overlay["selected_first_source"],"unchanged_first_audit":overlay["unchanged_first_audit"],
        "new_originals_selected":0,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,
        "no_acceptance_created_by_binding":True,"p196":"UNRESOLVED"})


def preflight():
    match((HERE/"gate_manifest.json").read_bytes(),
      {"bytes":(HERE/"gate_manifest.json").stat().st_size,"sha256":os.environ["P196_EXPECTED_MANIFEST_SHA256"]},"manifest")
    assert MANIFEST["base_commit"] is not None,"LAUNCH_BLOCKED: actual post-retry evidence base is missing"
    assert not DEPS["required_pending_modules"],"LAUNCH_BLOCKED: actual current-gate receipts missing for "+", ".join(DEPS["required_pending_modules"])
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert [r["module"] for r in MANIFEST["targets"]]==TARGETS
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==21
    registry=json.loads((HERE/"target-registry.json").read_text())
    assert registry["verification_scope"]=="TARGET_ONLY" and registry["active_registry_modified"] is False
    assert registry["modules"]==TARGETS and registry["roots"]==TARGETS
    assert registry["endpoints"]==[n for row in MANIFEST["targets"] for n in row["endpoints"]]
    assert registry["endpoint_modules"]=={n:row["module"] for row in MANIFEST["targets"] for n in row["endpoints"]}
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    for pin in MANIFEST["files"]:
        path=ROOT/relative(pin["path"]);assert path.is_file() and not path.is_symlink(),pin["path"]
        match(path.read_bytes(),pin,pin["path"])
    match((ROOT/"AGENTS.md").read_bytes(),MANIFEST["policy"],"live policy snapshot")
    active_tree_unchanged()
    assert DEPS["status"]=="READY_EXACT_ORIGINAL_INPUTS" and DEPS["modules"] and DEPS["archives"],"LAUNCH_BLOCKED: accepted import bindings are incomplete"
    assert len(DEPS["reports"])==1 and DEPS["reports"][0]["id"]=="original-full" and len(DEPS["raw_intakes"])==4,"Exact runtime10 report and RAW projection required"
    assert DEPS["original_schema_adapter"]["native_proof_execution"] is False
    assert DEPS["original_schema_adapter"]["metadata_files"],"LAUNCH_BLOCKED: original legacy receipt metadata is missing"
    modules={r["module"]:r for r in DEPS["modules"]}
    assert len(modules)==len(DEPS["modules"])==DEPS["selected_module_count"]==10 and not set(TARGETS)&set(modules)
    target_toolchain_imports=sorted({m for r in MANIFEST["targets"] for m in r["imports"] if not m.startswith("P196.")})
    assert target_toolchain_imports==DEPS["target_source_toolchain_imports"]==[]
    fresh_roots=sorted({m for r in MANIFEST["targets"] for m in r["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"]==fresh_roots==DEPS["requested_roots"]
    assert len(DEPS["requested_roots"])==3
    assert DEPS["retained_original_restore_roots"]==[] and DEPS["conserved_original_restore_roots"]==[]
    assert sum(r["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT" for r in modules.values())==1
    assert sum(r["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS" for r in modules.values())==8
    assert sum(r["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="original_history_native_ledger" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="ISOLATED_ACCEPTANCE" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED" for r in modules.values())==1
    direct8_runtime10_legacy_view()
    for row in modules.values():
        assert row["source"] and row["object"],"LAUNCH_BLOCKED: missing accepted source/object"
        if row["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT":
            assert row["trace"] and row["replay_key"] and row["report_id"],"LAUNCH_BLOCKED: missing original canonical binding"
            assert re.fullmatch(r"[0-9a-f]{64}",row["replay_key"])
        elif row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS":
            assert row["trace"] is None and row["replay_key"] is None
            assert row.get("raw_provenance"),"LAUNCH_BLOCKED: missing original raw receipt"
        elif row["acceptance_kind"]=="original_history_native_ledger":
            assert row["trace"] and row["replay_key"] and row["report_id"]
            assert row["original_custody_provider"]["proof_evidence_schema"]==row["acceptance_kind"]
            assert re.fullmatch(r"[0-9a-f]{64}",row["replay_key"])
        elif row["acceptance_kind"]=="ISOLATED_ACCEPTANCE":
            assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
            assert row["original_custody_provider"]["original_receipt_status"]=="ISOLATED_ACCEPTANCE"
        elif row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
            original=row["original_provider_row"]
            assert original["module"]==row["module"] and original["imports"]==row["direct_imports"]
            assert original["original_acceptance"]==row["original_acceptance"]
            for label in ["source","object"]:
                assert row[label]["bytes"]==original[label]["bytes"] and row[label]["sha256"]==original[label]["sha256"]
                assert isinstance(row[label]["bytes"],int) and row[label]["bytes"]>0
                assert re.fullmatch(r"[0-9a-f]{64}",row[label]["sha256"])
        else:
            assert row["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE"
            assert row["trace"] and row["replay_key"] is None and row["compiled_import_provenance"]["separate_official_replay_claim"] is False
            assert re.fullmatch(r"[0-9a-f]{64}",row["computed_object_trace_key"])
    seen=set(modules)|{"Std","Lean"}
    for row in MANIFEST["targets"]:
        assert set(row["imports"])<=seen,"New target order must be topological"
        seen.add(row["module"])
    parser=source_parser()
    for row in MANIFEST["targets"]:
        assert not (ROOT/"lean"/(row["module"].replace(".","/")+".lean")).exists(),"Target must remain excluded checkpoint source"
        for label in ["source","audit"]:
            raw=(ROOT/relative(row[label]["path"])).read_bytes();match(raw,row[label],row["module"]+" "+label)
            text=raw.decode("utf-8");clean=parser.strip(text)
            assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),row["module"]+" "+label
        text=(ROOT/relative(row["source"]["path"])).read_text()
        assert parser.imports(text)==row["imports"]
        audit=(ROOT/relative(row["audit"]["path"])).read_text()
        assert parser.imports(audit)==[row["module"]]
        assert re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit)==row["endpoints"]
        assert len(re.findall(r"(?m)^example\b",audit))==len(row["endpoints"])
    assert not WORK.exists(),"Fresh isolated object overlay required"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"endpoint_count":21,"canonical_active_tree_changed":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})
def archive_index(ident):
    if ident in ARCHIVES: return ARCHIVES[ident]
    row=next(r for r in DEPS["archives"] if r["id"]==ident)
    if row.get("parent"):
        data,actual=read_member({"archive_id":row["parent"],"member":row["member"],
          "bytes":row.get("bytes"),"sha256":row["sha256"],"size_provenance":row.get("size_provenance")})
        match(data,row,ident,archived=True)
    else:
        parts=[]
        for pin in row["parts"]:
            path=ROOT/relative(pin["path"]);assert path.is_file() and not path.is_symlink()
            payload=path.read_bytes();match(payload,pin,pin["path"]);parts.append(payload)
        data=b"".join(parts);match(data,row,ident)
    assert len(data)<95_000_000,ident
    if row["format"]=="zip":
        handle=zipfile.ZipFile(io.BytesIO(data))
        infos=handle.infolist();assert len(infos)<10000
        index={}
        for item in infos:
            if item.is_dir(): continue
            relative(item.filename)
            assert item.filename not in index and not item.flag_bits&1
            assert not stat.S_ISLNK(item.external_attr>>16)
            index[item.filename]=item
    elif row["format"]=="tar.gz":
        handle=tarfile.open(fileobj=io.BytesIO(data),mode="r:gz")
        infos=handle.getmembers();assert len(infos)<10000
        index={}
        for item in infos:
            if item.isdir(): continue
            relative(item.name);assert item.isfile() and item.name not in index
            index[item.name]=item
    else: raise AssertionError("Unknown original archive format")
    result={"row":row,"handle":handle,"index":index,"data":data}
    ARCHIVES[ident]=result;return result
def read_member(pin):
    archive=archive_index(pin["archive_id"]);index=archive["index"]
    if pin.get("member"):
        name=pin["member"];relative(name);assert name in index,name
    else:
        suffix=str(relative(pin["member_suffix"]))
        names=[name for name in index if name==suffix or name.endswith("/"+suffix)]
        assert len(names)==1,"Missing or ambiguous original archive member: "+suffix
        name=names[0]
    item=index[name]
    if archive["row"]["format"]=="zip":
        declared=item.file_size;assert 0<=declared<64*1024**2
        data=archive["handle"].read(item)
    else:
        declared=item.size;assert 0<=declared<64*1024**2
        data=archive["handle"].extractfile(item).read(declared+1)
    assert len(data)==declared
    match(data,pin,name,archived=True)
    return data,{"archive_id":pin["archive_id"],"member":name,"bytes":len(data),"sha256":sha(data)}
def accepted_report(row):
    raw=(ROOT/relative(row["path"])).read_bytes();match(raw,row,"original accepted report "+row["id"])
    report=json.loads(raw)
    assert report["status"]=="passed" and not report["errors"]
    assert report["source_commit"]==row["source_commit"] and report["toolchain"]==TOOLCHAIN
    assert set(report["allowed_axioms"])==ALLOWED
    for name in ["rules","build","kernel_replay","axioms"]: assert report["phases"][name]["status"]=="passed"
    assert not report["phases"]["kernel_replay"]["errors"]
    return report
def original_bytes(pin):
    data,actual=read_member(pin)
    path=OUT/"original-raw-evidence"/str(relative(pin["archive_id"]))/relative(actual["member"])
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists(): assert path.read_bytes()==data
    else: path.write_bytes(data)
    return data
def original_stage(binding):
    record=json.loads(original_bytes(binding["receipt"]))
    assert record["returncode"]==0,"Original stage was not successful"
    if "status" in record: assert record["status"] in {"passed","PASSED"}
    if "log" in binding:
        payload=original_bytes(binding["log"])
        assert record["log_sha256"]==sha(payload) and record["log_bytes"]==len(payload)
        output=payload.decode("utf-8")
    else:
        outputs={}
        for name in ["stdout","stderr"]:
            data=original_bytes(binding[name]);outputs[name]=data.decode("utf-8")
            if name in record: match(data,record[name],"original stage "+name)
            else: assert record[name+"_sha256"]==sha(data)
        output=outputs["stdout"]+outputs["stderr"]
    return record,output
def check_raw_runtime(pin,kind):
    data=json.loads(original_bytes(pin))
    if kind=="branch89":
        assert data["checker_commit"]==CHECKER_COMMIT
        lean=[v for k,v in data["files"].items() if k.endswith("/bin/lean")]
        assert lean==[MANIFEST["runtime"]["compiler_sha256"]]
        checker=[v for k,v in data["files"].items() if k.endswith("/bin/lean4checker")]
        assert checker==["4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"]
    elif kind=="ancestry69":
        assert data["checker_source_commit"]==CHECKER_COMMIT and data["toolchain"]==TOOLCHAIN
        assert data["lean_binary_sha256"]==MANIFEST["runtime"]["compiler_sha256"]
        assert data["checker_binary_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
        assert data["local_runtime_identity_substituted"] is False
    elif kind in {"pair94","partial94","recovery94"}:
        assert data["source_commit"]==CHECKER_COMMIT and data["toolchain"]==TOOLCHAIN
        assert re.fullmatch(r"[0-9a-f]{64}",data["executable_sha256"])
    else: raise AssertionError("Unknown original raw receipt kind")
    return data
def original_recovery_intake(row,intake,intake_pin):
    """Authenticate recovery94 without fabricating original PUBLICATION."""
    raw=row["raw_provenance"];cfg=raw["recovery"];module=row["module"]
    original={"source_commit":"d12e1e48c710c2425fcd089d0576d8b343d2ac32","source_tree":"8485b02997a6005a9a7407127807753c2fa0dae4","source_parent":"e0fead061fe9dde8b78f64aece2e9976e9e4043c","run_id":51887773514,"job_id":160421828320,"attempt":1,"artifact_id":17888189171,"artifact_name":"p196-serotine94-c101-remaining11-targets-51887773514-1","archive_bytes":8691172,"archive_sha256":"9719472bc4c73378b9ab1bbf91fe349379d9d886b656c05967393675a3f0f789"}
    transport_source="18fb7f209711e0553557f35d4029c0a9ffa8e7f1"
    transport_tree="15eb956aa5d106b5972c569e4c668c61dbb1d76e"
    recovery_branch="research/serotine94-remaining11-custody-20261224"
    prefix="research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c103-remaining11-original-recovery/evidence/run-51887773514-1/"
    source_pins=[{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c103-remaining11-original-recovery/recovery_stage.py","blob":"039be0097b65bac86f1a967d8d5019fa5e72c394","bytes":49810,"sha256":"2137885b58c69e71dbacc76c58132b464e94e2e5936232b622363ad8c2a48f83"},{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c103-remaining11-original-recovery/transport-manifest.json","blob":"eed448bb123ae060acac8841fd9f04f38cf1e93e","bytes":34124,"sha256":"4da2f6e04f61b7c8f87233350e8edcac1b0864d1ea19b9acaa5a6ff53fcd07c8"},{"path":".github/workflows/p196-r94-remaining11-custody.yml","blob":"1b63bca93153e3e5090d12758756899c5e58f724","bytes":3400,"sha256":"c0eca096173f7a379961c0dc0ab25735a0d8894c9fb7e58eef8190fef8bfc226"}]
    protected=[{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py","blob":"da985049e266847c60c103d8dd9f156a28ad1fc6","bytes":52215,"sha256":"116f2223de8782e386949e4762ac2acbf159d4c13273f03cd3f600e00daf1b01"},{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/dependency-carriers.json","blob":"7c52e05c8dd4db0cc9795909d51ac3e091909bca","bytes":522350,"sha256":"ecd0cadb917a84380fea6ca37db6fefdf5879d680c25b60f77067bef5cde9fca"},{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/target-registry.json","blob":"9595e66cb912ba5477bbd70ded9ac209ecdf6645","bytes":4582,"sha256":"2665ea0b7d3dda64b7c3fec73f89a60361abdd3ceab83d3934e6745a0280ce38"},{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/gate_manifest.json","blob":"b0d1a668eb3bdc1a08c37f40644253b3ef3849fe","bytes":762374,"sha256":"5fad3e4b07cf085eb9c184cbf0992b39074a5556e1bd4614b38340dd308890f9"},{"path":".github/workflows/serotine94-ten-seventeen-one.yml","blob":"3615a16a677087f7c426b1a07916435702597459","bytes":11731,"sha256":"378b66f698ead82ed9d45990f101d2341f5bccf31593a8bd414a81991a91f247"},{"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/persist.py","blob":"56a7a6f0bf78024c5631e3cc29e629c888c52428","bytes":11397,"sha256":"45e87f5c0fb007b756b98600a7a670235302e100e58c241ce9a0f67c8a2b1369"}]
    targets={"P196.Direct196Overflow.AZeroJ4ZeroFZeroFollower":{"name":"AZeroJ4ZeroFZeroFollower","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c101-AZeroJ4ZeroFZeroFollower-ordered-mod-R3.lean.txt","blob":"d969476465775bfe43bfa94b46424878a37a1e27","bytes":15148,"sha256":"57f4a450b3ccf5febad2838deb5b92e007ac6cce77fdd32674ef161c0825fe6a"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c91-AZeroJ4ZeroFZeroFollower-full6.lean.txt","blob":"f74f8e62b1b0e23cefa8f4a2697b03d0a027352f","bytes":713,"sha256":"f99d86aa6a123739777b3faaf3ccdf6db5703c984cb52398590973f35e77aa0d"},"endpoints":["Direct196Overflow.AZeroJ4ZeroFZeroFollower.zero_f_zero_next_rows"]},"P196.Direct196Overflow.AZeroJ4ZeroFZeroRetained":{"name":"AZeroJ4ZeroFZeroRetained","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c92-AZeroJ4ZeroFZeroRetained.lean.txt","blob":"bbb4d80bde7651320d362a037823053fa679a562","bytes":1529,"sha256":"a1a59e378542f7be03683dfef1ef30b22b22149b21d09b4dce2d6e7472f7ee41"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c92-AZeroJ4ZeroFZeroRetained-full8.lean.txt","blob":"dc7e98c94dd47602cbcf4345051a021afe648cd7","bytes":865,"sha256":"052ad5d24edc8fb9204de1b09b98b3d72b1bd5ed87b5f70b47c9c1937e603bc7"},"endpoints":["Direct196Overflow.AZeroJ4ZeroFZeroRetained.zero_f_zero_retained_follower"]}}
    assert module in targets and row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
    assert raw["kind"]=="recovery94" and cfg["schema"]=="R94_ORIGINAL_RECOVERY94_CONTEXT_V1"
    assert raw["source_commit"]==original["source_commit"] and str(raw["run_id"])==str(original["run_id"]) and str(raw["attempt"])=="1"
    assert cfg["transport_source"]==transport_source and cfg["transport_tree"]==transport_tree
    assert cfg["transport_run_id"]==51890710914 and cfg["transport_attempt"]==1
    assert re.fullmatch(r"[0-9a-f]{40}",cfg["evidence_commit"]) and re.fullmatch(r"[0-9a-f]{40}",cfg["evidence_tree"])
    assert raw["original_origin"]["publication"] is None and raw["original_origin"]["evidence_commit"] is None
    assert raw["original_origin"]["job_id"]==original["job_id"] and raw["original_origin"]["recovery_evidence_commit"]==cfg["evidence_commit"]
    assert intake_pin["path"]==prefix+"TRANSPORT_PUBLICATION.json"
    assert intake["schema"]=="R94_REMAINING11_ORIGINAL_RECOVERY_PUBLICATION_V1" and intake["status"]=="TRANSPORT_ONLY"
    assert intake["repository"]=="taco-jpg/p196-algorithm" and intake["branch"]==recovery_branch
    assert intake["transport_source"]==transport_source and intake["original"]==original
    assert intake["legacy_publication_envelope"] is False and intake["later_native_consumer_requires_separate_recovery_schema_review"] is True
    assert intake["mathematical_acceptance"] is None and intake["native_acceptance"] is None and intake["canonical_active_integration"] is False
    absence=intake["original_publication"]
    assert absence["exists"] is False and absence["original_publication"] is None and absence["original_evidence_commit"] is None
    assert absence["initial_reference_lookup_http_status"]==403 and absence["blob_tree_publication_occurred"] is False
    assert absence["recovery_schema_adapter_required"] is True and absence["legacy_publication_envelope_must_not_be_synthesized"] is True
    pin_keys=("path","blob","bytes","sha256")
    def key(pin): return {k:pin[k] for k in pin_keys}
    manifest_files={p["path"]:p for p in MANIFEST["files"]}
    def local(pin):
        assert pin["path"] in manifest_files and key(manifest_files[pin["path"]])==key(pin)
        path=ROOT/relative(pin["path"]);assert path.is_file() and not path.is_symlink()
        assert isinstance(pin["bytes"],int) and 0<=pin["bytes"]<=8*1024**2
        data=path.read_bytes();match(data,pin,"recovery metadata "+pin["path"])
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pin["blob"]
        return json.loads(data)
    assert key(manifest_files[intake_pin["path"]])==key(intake_pin)
    files={}
    for pin in intake["files"]:
        relative(pin["path"]);assert pin["path"].startswith(prefix) and pin["path"] not in files
        assert pin["path"]==prefix+str(relative(pin["output_member"]))
        assert isinstance(pin["bytes"],int) and 0<=pin["bytes"]<=8*1024**2
        assert re.fullmatch(r"[0-9a-f]{40}",pin["blob"]) and re.fullmatch(r"[0-9a-f]{64}",pin["sha256"])
        files[pin["path"]]=pin
    def published(label,name):
        pin=cfg["metadata"][label];assert pin["path"]==prefix+name and key(pin)==key(files[pin["path"]])
        return local(pin)
    report=published("report","transport-report.json")
    members=published("member_inventory","original-member-metadata.json")
    original_run=published("original_run","original-run-metadata.json")
    original_job=published("original_job","original-job-metadata.json")
    artifact=published("original_artifact","original-artifact-metadata.json")
    source=published("transport_source","transport-source-metadata.json")
    tar_parts=published("tar_parts","original-carrier-parts.json")
    zip_parts=published("zip_parts","original-zip-parts.json")
    assert report["schema"]=="R94_REMAINING11_ORIGINAL_RECOVERY_REPORT_V1" and report["status"]=="TRANSPORT_ONLY_ORIGINAL_BYTES_VERIFIED"
    assert report["repository"]==intake["repository"] and report["transport_source"]==transport_source and report["transport_tree"]==transport_tree
    assert report["original"]==original and report["original_publication"]==absence and report["original_member_count"]==206
    assert report["mathematical_acceptance"] is None and report["canonical_active_integration"] is False and report["original_native_branch_mutated"] is False
    assert report["original_workflow_conclusion"]=="failure" and report["later_native_consumer_requires_separate_recovery_schema_review"] is True
    assert report["proof_processes"]=={"compiler":0,"Lean":0,"official_checker":0,"original_validator":0,"proof_replays":0,"child_processes":0}
    assert {p["path"]:key(p) for p in report["three_transport_source_pins"]}=={p["path"]:key(p) for p in source_pins}
    assert {p["path"]:key(p) for p in report["protected_native_controls"]}=={p["path"]:key(p) for p in protected[:5]}
    assert report["protected_root_trees"]=={"lean":"87d6282eea0e0377030aaeb6a85a838a96cd08e8","tools":"9a7c0be5465ab81734ad87ead375173aca882e93"}
    assert {p["path"]:p for p in report["outputs"]}=={p:q for p,q in files.items() if p!=prefix+"transport-report.json"}
    assert original_run["id"]==original["run_id"] and original_run["head_sha"]==original["source_commit"]
    assert original_run["run_attempt"]==1 and original_run["head_branch"]=="research/serotine94-ten-seventeen-one-verify-20261224"
    assert original_run["status"]=="completed" and original_run["conclusion"]=="failure"
    assert original_job["id"]==original["job_id"] and original_job["run_id"]==original["run_id"] and original_job["head_sha"]==original["source_commit"]
    assert original_job["run_attempt"]==1 and original_job["status"]=="completed" and original_job["conclusion"]=="failure"
    assert artifact["id"]==original["artifact_id"] and artifact["name"]==original["artifact_name"] and artifact["size_in_bytes"]==original["archive_bytes"] and artifact["expired"] is False
    assert artifact["workflow_run"]["id"]==original["run_id"] and artifact["workflow_run"]["head_sha"]==original["source_commit"]
    assert artifact["workflow_run"]["head_branch"]==original_run["head_branch"]
    assert artifact.get("digest") in (None,"sha256:"+original["archive_sha256"])
    assert source["original_commit"]["sha"]==original["source_commit"] and source["original_commit"]["tree"]["sha"]==original["source_tree"]
    assert [p["sha"] for p in source["original_commit"]["parents"]]==[original["source_parent"]]
    assert source["transport_commit"]["sha"]==transport_source and source["transport_commit"]["tree"]["sha"]==transport_tree
    assert [p["sha"] for p in source["transport_commit"]["parents"]]==[original["source_commit"]]
    assert {p["path"]:key(p) for p in source["three_source_pins"]}=={p["path"]:key(p) for p in source_pins}
    compare=source["comparison"]
    assert compare["base_commit"]["sha"]==compare["merge_base_commit"]["sha"]==original["source_commit"]
    assert compare["ahead_by"]==compare["total_commits"]==1 and compare["behind_by"]==0
    assert len(compare["files"])==3 and {p["filename"]:p["sha"] for p in compare["files"]}=={p["path"]:p["blob"] for p in source_pins}
    assert all(p["status"]=="added" for p in compare["files"])
    assert members["schema"]=="R94_COMPLETE_ORIGINAL_MEMBER_METADATA_V1" and members["scope"]=="TRANSPORT_ONLY"
    assert members["original_artifact"]==original and members["file_count"]==len(members["members"])==206 and members["mathematical_acceptance"] is None
    inventory={}
    for item in members["members"]:
        relative(item["name"]);assert item["name"] not in inventory
        assert isinstance(item["bytes"],int) and 0<=item["bytes"]<64*1024**2
        assert re.fullmatch(r"[0-9a-f]{64}",item["sha256"]) and re.fullmatch(r"[0-9a-f]{40}",item["blob"])
        inventory[item["name"]]=item
    assert members["expanded_bytes"]==sum(x["bytes"] for x in inventory.values())<=512*1024**2
    assert "PUBLICATION.json" not in inventory and "acceptance.json" not in inventory
    def original_member(pin):
        assert pin["archive_id"]==cfg["archive_id"] and pin["member"] in inventory
        entry=inventory[pin["member"]]
        assert pin["bytes"]==entry["bytes"] and pin["sha256"]==entry["sha256"]
        if "blob" in pin: assert pin["blob"]==entry["blob"]
    for pin in protected:
        entry=inventory["actual-controls/"+pin["path"]]
        assert all(entry[k]==pin[k] for k in ("blob","bytes","sha256"))
    selected=targets[module]
    for label in ("source","audit"):
        entry=inventory["actual-controls/"+selected[label]["path"]]
        assert all(entry[k]==selected[label][k] for k in ("blob","bytes","sha256"))
    assert raw["endpoints"]==selected["endpoints"] and raw["audit_kind"]=="IMPORTED_EXPECTED_TYPES_AND_AXIOMS"
    assert row["source"]["member"]=="target-work/sources/"+module.replace(".","/")+".lean"
    assert row["object"]["member"]=="target-work/objects/"+module.replace(".","/")+".olean"
    assert raw["summary"]["member"]=="acceptance-"+selected["name"]+".json"
    assert raw["audit_source"]["member"]=="target-work/audits/Audit_"+selected["name"]+".lean"
    assert {k:row["source"][k] for k in ("bytes","sha256")}=={k:selected["source"][k] for k in ("bytes","sha256")}
    assert {k:raw["audit_source"][k] for k in ("bytes","sha256")}=={k:selected["audit"][k] for k in ("bytes","sha256")}
    pins=[row["source"],row["object"],raw["summary"],raw["runtime"],raw["compiler_runtime"],raw["postcheck"],raw["audit_source"]]+raw.get("supporting_files",[])
    for name in ("compile","replay","audit"): pins.extend(raw["stages"][name].values())
    for pin in pins: original_member(pin)
    assert raw["runtime"]["member"]=="official-checker-identity.json" and raw["compiler_runtime"]["member"]=="runtime-identity.json" and raw["postcheck"]["member"]=="import-postcheck.json"
    failure=inventory["compile-AZeroJ4ElevenAPOneContinuation.log"]
    assert failure["bytes"]==4134 and failure["sha256"]=="532b83bf4ec0181715214414b1e6a95f79d5cf36536b9d72f12c1e001c1c2a67"
    for parts,format_name in ((tar_parts,"tar.gz"),(zip_parts,"zip")):
        assert parts["schema"]=="R94_EXACT_ORIGINAL_CARRIER_PARTS_V1" and parts["scope"]=="TRANSPORT_ONLY" and parts["format"]==format_name
        assert parts["original_artifact_id"]==original["artifact_id"] and parts["original_run_id"]==original["run_id"] and parts["mathematical_acceptance"] is None
        assert parts["chunk_bytes"]==4*1024**2 and 1<=len(parts["parts"])<=130
        offset=0
        for index,part in enumerate(parts["parts"]):
            assert part["index"]==index and part["offset"]==offset and 0<part["bytes"]<=parts["chunk_bytes"]
            assert key(part)==key(files[part["path"]]) and part["path"]==prefix+part["member"]
            if index+1<len(parts["parts"]): assert part["bytes"]==parts["chunk_bytes"]
            offset+=part["bytes"]
        assert offset==parts["bytes"]
    assert zip_parts["bytes"]==original["archive_bytes"] and zip_parts["sha256"]==original["archive_sha256"]
    assert report["recovery"]["zip"]==zip_parts and report["recovery"]["exact_member_tar_gz"]==tar_parts
    assert report["recovery"]["file_count"]==206 and report["recovery"]["member_bytes_total"]==members["expanded_bytes"]
    assert report["recovery"]["successful_original_downloads"] in (0,1)
    assert report["recovery"]["successful_original_downloads"]==1 or report["recovery"]["cached_success_used"] is True
    archive=archive_index(cfg["archive_id"])
    assert archive["row"]["format"]=="tar.gz" and archive["row"]["bytes"]==tar_parts["bytes"] and archive["row"]["sha256"]==tar_parts["sha256"]
    assert [key(p) for p in archive["row"]["parts"]]==[key(p) for p in tar_parts["parts"]]
    assert set(archive["index"])==set(inventory) and all(archive["index"][n].size==v["bytes"] for n,v in inventory.items())
    evidence=local(cfg["metadata"]["evidence_commit"])
    actual_compare=local(cfg["metadata"]["evidence_compare"])
    transport_run=local(cfg["metadata"]["transport_run"])
    assert evidence["sha"]==cfg["evidence_commit"] and evidence["tree"]["sha"]==cfg["evidence_tree"] and [p["sha"] for p in evidence["parents"]]==[transport_source]
    assert transport_run["id"]==cfg["transport_run_id"] and transport_run["head_sha"]==transport_source and transport_run["run_attempt"]==1
    assert transport_run["head_branch"]==recovery_branch and transport_run["status"]=="completed" and transport_run["conclusion"]=="success"
    assert actual_compare["base_commit"]["sha"]==actual_compare["merge_base_commit"]["sha"]==transport_source
    assert actual_compare["ahead_by"]==actual_compare["total_commits"]==1 and actual_compare["behind_by"]==0
    output_map={p:q["blob"] for p,q in files.items()};output_map[intake_pin["path"]]=intake_pin["blob"]
    assert len(actual_compare["files"])==len(output_map) and {p["filename"]:p["sha"] for p in actual_compare["files"]}==output_map
    assert all(p["status"]=="added" for p in actual_compare["files"])
    save("original-recovery-schema-"+selected["name"]+".json",{
      "status":"RECOVERY94_ORIGINAL_BYTES_BOUND_COMMON_RECEIPT_CHECKS_FOLLOW","kind":"recovery94",
      "original":original,"transport_source":transport_source,"transport_run_id":cfg["transport_run_id"],
      "recovery_evidence_commit":cfg["evidence_commit"],"publication":intake_pin,"metadata":cfg["metadata"],
      "module":module,"original_publication":None,"source_recompiled":False,"object_replayed":False,
      "transport_does_not_confer_acceptance":True})

def original_raw_binding(row,source,object_data):
    raw=row["raw_provenance"];kind=raw["kind"];module=row["module"]
    intake_pin=next(x for x in DEPS["raw_intakes"] if x["id"]==raw["intake_id"])
    intake_data=(ROOT/relative(intake_pin["path"])).read_bytes()
    match(intake_data,intake_pin,"original raw intake")
    intake=json.loads(intake_data)
    assert kind in {"branch89","ancestry69","pair94","partial94","recovery94"}
    summary=json.loads(original_bytes(raw["summary"]))
    assert summary["source_commit"]==raw["source_commit"]
    runtime_record=check_raw_runtime(raw["runtime"],kind)
    if kind=="branch89":
        assert summary["status"]=="PASSED_TARGET_ONLY" and summary["scope"]=="TARGET_ONLY"
        records=[r for r in summary["targets"] if r["module"]==module]
        assert len(records)==1;accepted=records[0]
        assert accepted["status"]=="PASSED"
        assert accepted["source_sha256"]==sha(source) and accepted["object_sha256"]==sha(object_data)
        expected=accepted["axioms"]
    elif kind=="ancestry69":
        assert summary["status"]=="THREE_MODULES_ELEVEN_ENDPOINTS_STRICT_PASS"
        assert summary["toolchain"]==TOOLCHAIN and summary["runtime"]==runtime_record
        records=[r for r in summary["targets"] if r["module"]==module]
        assert len(records)==1;accepted=records[0]
        assert accepted["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS"
        assert accepted["source_sha256"]==sha(source) and accepted["object_sha256"]==sha(object_data)
        expected=raw["observed_axioms"]
    else:
        accepted=summary
        if kind=="pair94":
            assert intake["status"]=="passed" and intake["verification_scope"]=="TARGET_ONLY"
            assert [x for x in intake["modules"] if x["module"]==module]==[accepted]
        elif kind=="recovery94":
            original_recovery_intake(row,intake,intake_pin)
        else:
            assert intake["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
            assert intake["mathematical_status"]=="incomplete_or_failed" and intake["mathematical_acceptance"] is None
            assert intake["source_commit"]==raw["source_commit"]
            original=intake["readable_files"][raw["summary"]["member"]]
            assert original["bytes"]==raw["summary"]["bytes"] and original["sha256"]==raw["summary"]["sha256"]
        compiler_runtime=json.loads(original_bytes(raw["compiler_runtime"]))
        assert compiler_runtime["files"]["bin/lean"]==MANIFEST["runtime"]["compiler_sha256"]
        assert compiler_runtime["files"]["lib/lean/libleanshared.so"]==MANIFEST["runtime"]["libleanshared_sha256"]
        assert accepted["status"]=="passed" and accepted["verification_scope"]=="TARGET_ONLY"
        assert accepted["module"]==module and accepted["same_object_preserved"] is True
        assert accepted["official_checker"]==runtime_record
        match(source,accepted["source"],module+" accepted source")
        match(object_data,accepted["object"],module+" accepted object")
        assert accepted["target_lake_trace"] is None and accepted["canonical_accepted_module_key"] is None
        postcheck=json.loads(original_bytes(raw["postcheck"]))
        assert postcheck["status"]=="passed" and postcheck["canonical_active_tree_changed"] is False
        expected=accepted["observed_axioms"]
    records={};outputs={}
    for name in ["compile","replay","audit"]:
        records[name],outputs[name]=original_stage(raw["stages"][name])
    assert set(expected)==set(raw["endpoints"]) and expected==raw["observed_axioms"]
    module_file=module.replace(".","/")
    compile_command=records["compile"]["command"]
    assert pathlib.PurePosixPath(compile_command[0]).name=="lean"
    assert "-DwarningAsError=true" in compile_command and "-j1" in compile_command
    assert compile_command[-1].endswith(module_file+".lean")
    assert "-o" in compile_command
    assert compile_command[compile_command.index("-o")+1].endswith(module_file+".olean")
    replay_command=records["replay"]["command"]
    assert pathlib.PurePosixPath(replay_command[0]).name=="lean4checker" and replay_command[-1]==module
    audit_command=records["audit"]["command"]
    assert pathlib.PurePosixPath(audit_command[0]).name=="lean"
    assert "-DwarningAsError=true" in audit_command and "-j1" in audit_command
    assert records["compile"]["cwd"]==records["replay"]["cwd"]==records["audit"]["cwd"]
    if kind in {"branch89","ancestry69"}:
        assert outputs["replay"].strip()=="replaying "+module
    if kind=="ancestry69":
        assert accepted["stages"]==[records[name] for name in ["compile","replay","audit"]]
        for name,record in records.items():
            assert record["object_sha256"]==sha(object_data) and record["object_bytes"]==len(object_data)
            if name!="compile": assert record["input_object_sha256"]==sha(object_data)
    if kind in {"pair94","partial94","recovery94"}:
        for stage in raw["stages"].values():
            for pin in stage.values():
                name=pathlib.PurePosixPath(pin["member"]).name
                assert accepted["actual_stage_receipts"][name]=={"bytes":pin["bytes"],"sha256":pin["sha256"]}
    audit_source=original_bytes(raw["audit_source"]).decode("utf-8")
    assert source_parser().imports(audit_source)==[module]
    assert re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit_source)==raw["endpoints"]
    if raw["audit_kind"]=="IMPORTED_EXPECTED_TYPES_AND_AXIOMS":
        assert len(re.findall(r"(?m)^example\b",audit_source))==len(raw["endpoints"])
    else:
        assert raw["audit_kind"]=="IMPORTED_CHECK_AND_AXIOMS"
        assert len(re.findall(r"(?m)^#check\s+",audit_source))==len(raw["endpoints"])
        assert not re.search(r"(?m)^example\b",audit_source)
    assert audit_axioms(outputs["audit"],raw["endpoints"])==expected
    for pin in raw.get("supporting_files",[]): original_bytes(pin)
    return {"kind":kind,"source_commit":raw["source_commit"],"run_id":raw["run_id"],
      "original_origin":raw.get("original_origin"),"summary":raw["summary"],"runtime":raw["runtime"],
      "stages":raw["stages"],"audit_source":raw["audit_source"],"audit_kind":raw["audit_kind"],
      "endpoints":raw["endpoints"],"observed_axioms":expected,"source_recompiled":False,"object_replayed":False}

def original_cache_context(reports,bindings):
    spec=DEPS["original_cache_provenance"]
    assert spec["scope"]=="ORIGINAL_COMPILED_IMPORT_CACHE_ONLY" and spec["individual_replay_claim"] is False
    pins={r["id"]:r for r in spec["files"]};raws={};records={}
    for ident,pin in pins.items():
        raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"original cache provenance "+ident)
        raws[ident]=raw
        if pin["path"].endswith(".json"): records[ident]=json.loads(raw)
        dest=OUT/"original-cache-provenance"/pathlib.Path(pin["path"]).name
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    old=reports["incoming-nine-eighteen-original"];head=reports["head3-original"]
    report_pins={r["id"]:r for r in DEPS["reports"]}
    for report in [old,head]:
        assert report["compiler_version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
        assert report["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
        assert report["verification_support_sha256"]["lean_source.py"]==MANIFEST["source_parser"]["sha256"]
        assert report["phases"]["kernel_replay"]["incomplete_count"]==0
    assert old["source_commit"]==spec["old_source_commit"] and head["source_commit"]==spec["head_source_commit"]
    before=records["headBefore"];after=records["headAfter"]
    assert before["stage"]=="before" and after["stage"]=="after"
    assert {k:v for k,v in before.items() if k!="stage"}=={k:v for k,v in after.items() if k!="stage"}
    archive=next(a for a in DEPS["archives"] if a["id"]=="incoming-original-cache")
    assert before["status"]=="passed" and before["native_proof_commands"]==0 and before["ledger_modified_by_helper"] is False
    assert before["replaced_existing_companions"]==[] and before["old_module_count"]==len(before["original_old_keys"])==42
    assert before["import_closure_count"]==len(before["closure_records"])==5
    assert before["original_carrier"]==archive["original_evidence_commit"]
    assert before["original_archive_sha256"]==archive["sha256"]
    assert before["original_report_sha256"]==report_pins["incoming-nine-eighteen-original"]["sha256"]
    assert before["original_source_commit"]==spec["old_source_commit"] and before["original_run_id"]==spec["old_run_id"]
    exporter=records["incomingExport"]
    assert exporter["status"]=="exported" and exporter["toolchain"]==TOOLCHAIN and exporter["source_commit"]==spec["old_source_commit"]
    assert exporter["archive"]["sha256"]==archive["sha256"] and exporter["archive"]["bytes"]==archive["bytes"]
    assert exporter["canonical_report"]["sha256"]==report_pins["incoming-nine-eighteen-original"]["sha256"]
    assert exporter["workflow_provenance"]["GITHUB_RUN_ID"]==str(spec["old_run_id"])
    archived_report,_=read_member({"archive_id":archive["id"],"member":exporter["canonical_report"]["archive_member"],
      "bytes":exporter["canonical_report"]["bytes"],"sha256":exporter["canonical_report"]["sha256"]})
    assert archived_report==(ROOT/relative(report_pins["incoming-nine-eighteen-original"]["path"])).read_bytes()
    exported={r["module"]:r for r in exporter["modules"]}
    accepted=records["headCompleteAcceptance"];consumer=spec["accepted_consumer"];head_module=spec["accepted_head"]
    assert accepted["status"]=="PASSED_EXACT_HEAD3_WITH_ORIGINAL_IMPORT_PROVENANCE_AND_INTENDED_TYPES"
    assert accepted["source_commit"]==spec["head_source_commit"] and accepted["run_id"]==spec["head_run_id"]
    assert accepted["report_sha256"]==report_pins["head3-original"]["sha256"]
    assert accepted["original_import_archive_sha256"]==archive["sha256"]
    assert accepted["original_import_report_sha256"]==report_pins["incoming-nine-eighteen-original"]["sha256"]
    assert accepted["original_import_report_commit"]==spec["old_source_commit"]
    assert accepted["original_dependency_bindings_sha256"]==pins["headDependencyBindings"]["sha256"]
    assert accepted["native_commands_in_binder"]==0 and accepted["main_activation"] is False
    assert accepted["old_key_count_unchanged"]==42 and accepted["fresh_kernel_replays"]==1
    assert accepted["fresh_p196_builds_observed"]==[head_module] and accepted["new_module"]==head_module
    assert head["phases"]["kernel_replay"]["requested_replay_count"]==1
    assert head["phases"]["kernel_replay"]["accepted_unchanged_count"]==accepted["accepted_unchanged_replays"]==23
    cache_modules={m for m,r in bindings.items() if r["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE"}
    original_closure=cache_modules|{consumer,"P196.Foundations.LychrelDigitSums"}
    assert set(before["closure_records"])==set(accepted["original_import_provenance"])==original_closure
    context={}
    for module in sorted(original_closure):
        row=bindings[module];entry=exported[module];prior=before["closure_records"][module];carried=accepted["original_import_provenance"][module]
        assert entry["errors"]==[] and entry["trace_present"] is True
        assert entry["imports"]==[m for m in row["direct_imports"] if m.startswith("P196.")]
        assert entry["external_imports"]==[m for m in row["direct_imports"] if not m.startswith("P196.")]
        assert carried["new_individual_replay_claim"] is False and carried["original_status"]==entry["status"]
        expected_key=row.get("computed_object_trace_key") or row["replay_key"]
        assert entry["computed_object_trace_key"]==prior["canonical_replay_key"]==carried["original_key"]==expected_key
        assert before["original_old_keys"][module]==expected_key
        assert old["source_modules_sha256"][module]==head["source_modules_sha256"][module]==row["source"]["sha256"]
        for label in ["source","object","trace"]:
            original=entry["files"][label]
            assert original["bytes"]==row[label]["bytes"] and original["sha256"]==row[label]["sha256"]
            assert prior[label+"_sha256"]==carried[label+"_sha256"]==row[label]["sha256"]
            assert prior["files"][original["path"]]=={"bytes":original["bytes"],"sha256":original["sha256"]}
            if module!="P196.Foundations.LychrelDigitSums":
                assert row[label]["archive_id"]==archive["id"] and row[label]["member"]==original["path"]
        if module in cache_modules:
            assert entry["status"]=="compiled_import_cache" and row["replay_key"] is None
            assert entry.get("reported_accepted_key") is None
            assert module not in old["phases"]["kernel_replay"]["accepted_module_keys"]
            assert module not in head["phases"]["kernel_replay"]["accepted_module_keys"]
            context[module]={"kind":"ORIGINAL_COMPILED_IMPORT_CACHE","computed_object_trace_key":expected_key,
              "accepted_consumer":consumer,"consumer_report_sha256":report_pins["incoming-nine-eighteen-original"]["sha256"],
              "accepted_head":head_module,"head_report_sha256":report_pins["head3-original"]["sha256"],
              "before_sha256":pins["headBefore"]["sha256"],"after_sha256":pins["headAfter"]["sha256"],
              "original_export_sha256":pins["incomingExport"]["sha256"],
              "individual_official_replay_claim":False,"canonical_accepted_module_key":None}
        elif module==consumer:
            assert entry["status"]=="official_accepted_object_bound"
            assert entry["reported_accepted_key"]==row["replay_key"]==old["phases"]["kernel_replay"]["accepted_module_keys"][module]
    products=records["headProductsManifest"];head_row=bindings[head_module]
    assert products["source_commit"]==spec["head_source_commit"] and products["native_commands"]==0
    assert products["original_artifact_sha256"]==accepted["artifact_sha256"]
    head_archive=next(a for a in DEPS["archives"] if a["id"]=="head3-accepted-products")
    assert products["zip_sha256"]==head_archive["sha256"] and products["zip_bytes"]==head_archive["bytes"]
    head_binding=accepted["module_bindings"][head_module]
    assert head_binding["fresh_replay"] is True and head_binding["canonical_replay_key"]==head_row["replay_key"]
    assert accepted["new_source_sha256"]==head_row["source"]["sha256"]
    for label in ["source","object","trace"]:
        pin=head_row[label]
        assert products["files"][pin["member"]]=={"bytes":pin["bytes"],"sha256":pin["sha256"]}
        assert head_binding["archive_"+label]==pin["member"] and head_binding[label+"_sha256"]==pin["sha256"]
    receipt=records["headTypesReceipt"];audit=raws["headTypesSource"].decode("utf-8");endpoints=accepted["new_endpoints"]
    assert accepted["intended_type_count"]==len(endpoints)==3
    assert accepted["intended_type_receipt_sha256"]==pins["headTypesReceipt"]["sha256"]
    assert accepted["intended_type_audit_sha256"]==pins["headTypesSource"]["sha256"]==receipt["source_sha256"]
    assert receipt["status"]=="passed" and receipt["returncode"]==0 and receipt["exact_three_intended_types_compiled"] is True
    original_cwd="/home/runner/work/p196-algorithm/p196-algorithm/lean"
    assert receipt["cwd"]==original_cwd
    assert receipt["command"]==["lake","env","lean","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true",original_cwd+"/Head3ImportedTypes.lean"]
    assert source_parser().imports(audit)==[head_module] and len(re.findall(r"(?m)^example\b",audit))==3
    assert re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit)==endpoints
    observed=audit_axioms(raws["headTypesLog"].decode("utf-8"),endpoints)
    assert observed==receipt["observed_axioms"]==accepted["intended_type_observed_axioms"]
    for endpoint in endpoints:
        assert head["endpoint_audits"]["Actual196NongrowthAdjacency"]["observed_axioms"][endpoint]==observed[endpoint]
    restoration=records["headRestoration"]
    assert restoration["status"]=="EXACT_ORIGINAL_RECEIPT_RESTORED" and restoration["native_proof_commands"]==0
    assert restoration["before_and_after_sha256"]==pins["headCompleteAcceptance"]["sha256"]
    assert restoration["artifact_sha256"]==accepted["artifact_sha256"] and restoration["original_source_commit"]==spec["head_source_commit"]
    dependency_record=records["headDependencyBindings"]
    assert dependency_record["status"]=="passed" and dependency_record["unaccepted_modules"]==[]
    assert dependency_record["native_commands_performed_by_this_check"]==0 and dependency_record["ledger_modified"] is False
    assert dependency_record["prior_full_report"]["sha256"]==report_pins["original-full"]["sha256"]
    assert dependency_record["source_commit"]==spec["head_source_commit"] and dependency_record["toolchain"]==TOOLCHAIN
    save("original-cache-provenance-validation.json",{"status":"passed","scope":"ORIGINAL_COMPILED_IMPORT_CACHE_ONLY",
      "compiled_cache_modules":sorted(cache_modules),"original_consumers":[consumer,head_module],
      "individual_cache_replay_claim":False,"cache_replay_keys":None,"native_commands":0,
      "provenance_files":pins,"original_typed_audit_kind":"IMPORTED_EXPECTED_TYPES_AND_AXIOMS","original_typed_audit_count":3})
    return context

def legacy_original_view():
    expected={"descriptor":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c163-head5-three-selected-READY.json","blob":"fd604a0dc35799cccfaa49626ef2401da191fd84","bytes":3209255,"sha256":"b4fbcbab19d0b225465c9394c38d1690a559932f4b7afdeee358472d8435faec"},"manifest":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c163-head5-three-selected-gate-manifest.json","blob":"bb836f4a47086d17fec1e84368e19df5f3ac91c3","bytes":1592766,"sha256":"a45f60f070c8bfa0582a160a6c755eb5af5e5cb42ba3afdbe7d7b281dbd92689"}}
    assert DEPS["legacy_original_view"]==expected,"The legacy adapter view must be the exact executed head5 descriptor/manifest pair"
    files={row["path"]:row for row in MANIFEST["files"]}
    assert len(files)==len(MANIFEST["files"]),"Current manifest file paths must be unique"
    values={}
    for role,pin in expected.items():
        assert pin["path"] in files,"The historical adapter input must be pinned by the current manifest"
        assert all(files[pin["path"]][key]==pin[key] for key in ["blob","bytes","sha256"])
        path=ROOT/relative(pin["path"]);assert path.is_file() and not path.is_symlink()
        data=path.read_bytes();match(data,pin,"exact historical legacy "+role)
        values[role]=json.loads(data)
    legacy=values["descriptor"];historical=values["manifest"]
    assert legacy["status"]=="READY_EXACT_ORIGINAL_INPUTS" and legacy["selected_module_count"]==166
    assert DEPS["original_schema_adapter"]==legacy["original_schema_adapter"],"The entire legacy adapter envelope must remain literal"
    assert [row for row in DEPS["modules"] if row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"]==legacy["modules"]
    legacy_ids=[row["id"] for row in legacy["archives"]]
    assert len(set(legacy_ids))==len(legacy_ids)==10
    assert [row for row in DEPS["archives"] if row["id"] in legacy_ids]==legacy["archives"]
    assert len({row["id"] for row in DEPS["archives"]})==len(DEPS["archives"])==32
    assert len(DEPS["original_schema_adapter"]["metadata_files"])==14
    for pin in [DEPS["original_schema_adapter"]["pin"]]+DEPS["original_schema_adapter"]["metadata_files"]:
        assert pin["path"] in files and all(files[pin["path"]][key]==pin[key] for key in ["blob","bytes","sha256"])
    assert legacy["reports"]==[] and legacy["raw_intakes"]==[]
    assert DEPS["reports"]==[{"id":"original-full","path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/original-accepted-report.json","blob_sha":"fe957dc781a172e73ced728f21e2f10a62d5a337","bytes":4009636,"sha256":"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d","source_commit":"92af573a93dc23479019fd189ca711318fb086a1"}]
    assert DEPS["original_cache_provenance"] is legacy["original_cache_provenance"] is None
    assert DEPS["comparison_base_commit"]==MANIFEST["base_commit"]=="65c04074009dfc15152cc169b9ed002d34653964"
    assert historical["base_commit"]==legacy["comparison_base_commit"]==legacy["original_schema_adapter"]["context"]["base_commit"]=="d47a1f88ff0e4a81d6839e8519a135a3e5f0fa37"
    assert historical["runtime"]==MANIFEST["runtime"]==legacy["fixed_runtime"]==DEPS["fixed_runtime"]
    original_targets=historical["targets"];original_names=[row["module"] for row in original_targets]
    assert original_names==["P196.Direct196Nongrowth.FiveSmallIncoming","P196.Direct196Nongrowth.FiveSmallActualIncoming","P196.Direct196Nongrowth.StrongFourFiveIncoming"]
    assert len(original_targets)==3 and sum(len(row["endpoints"]) for row in original_targets)==3
    raw_rows={row["module"]:row for row in DEPS["modules"] if row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"}
    partial_names=["P196.Direct196Nongrowth.FourteenSevenIncoming","P196.Direct196Nongrowth.FourteenPrefixGuard","P196.Direct196Nongrowth.FiveSmallActualHistory"]
    terminal_names=["P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveNongrowingTerminalProduct"]
    continuation_names=["P196.Direct196Nongrowth.ThreeTwelveIncoming","P196.Direct196Nongrowth.FiveTwelveActualHistory","P196.Direct196Nongrowth.TwelveSixIncoming","P196.Direct196Nongrowth.FiveSixActualHistory","P196.Direct196Nongrowth.TwoTenTwelveIncoming","P196.Direct196Nongrowth.FiveTwoActualHistory","P196.Direct196Nongrowth.SixPrefixFourStep","P196.Direct196Nongrowth.FiveSixPrefixActualHistory","P196.Direct196Nongrowth.FiveSixTwoActualHistory"]
    repaired_names=["P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.ElevenEightIncoming"]
    next14_names=["P196.Direct196Nongrowth.FiveFourteenIncoming"]
    next18_names=["P196.Direct196Nongrowth.FiveSixTwoElevenActualHistory"]
    next27_names=["P196.Direct196Nongrowth.OneThreeElevenProductFourth","P196.Direct196Nongrowth.OneThreeEightProductFourth","P196.Direct196Nongrowth.OneThreeSixProductFourth"]
    next34_names=["P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry"]
    next49_names=["P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples"]
    next63r2_names=["P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming"]
    next74r1_names=["P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.TwoOneTwoSixIncoming"]
    next72_names=["P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory"]
    next67_names=["P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory"]
    historical_raw_names=["P196.Prefix10171.Branch1279.PhysicalTransport","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineSmallIncomingObstructions","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoFourSeventeenPrefixIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming"]
    priority14_names=["P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FourFourteenFifteenFourthPorts","P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth","P196.Direct196Nongrowth.FourNineFifteenLargeFourthIncoming","P196.Direct196Nongrowth.FourNineFifteenLargeFourthObstruction","P196.Direct196Nongrowth.NineNineElevenFourthPorts","P196.Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction","P196.Direct196Nongrowth.NineNineElevenFourStepFourthRefinement","P196.Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts","P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth"]
    current15_names=["P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory"]
    statusr3_names=["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine"]
    assert len(raw_rows)==62 and set(raw_rows)==set(original_names+partial_names+terminal_names+continuation_names+repaired_names+next14_names+next18_names+next27_names+next34_names+next49_names+next63r2_names+next74r1_names+next72_names+next67_names+historical_raw_names+priority14_names+current15_names+statusr3_names)
    assert len(DEPS["raw_intakes"])==21 and len({row["id"] for row in DEPS["raw_intakes"]})==21
    intake_pin=DEPS["raw_intakes"][0]
    assert intake_pin["path"] in files and all(files[intake_pin["path"]][key]==intake_pin[key] for key in ["blob","bytes","sha256"])
    intake_data=(ROOT/relative(intake_pin["path"])).read_bytes();match(intake_data,intake_pin,"original complete head5 intake")
    intake=json.loads(intake_data)
    assert intake["status"]=="passed" and intake["verification_scope"]=="TARGET_ONLY"
    assert intake["source_commit"]=="b4e280b86d6c6335706b5c3fd5f187c7ad9edda3" and intake["base"]==historical["base_commit"]
    assert intake["targets"]==original_names and [row["module"] for row in intake["modules"]]==original_names
    assert intake["endpoint_count"]==3 and intake["fresh_target_compilations"]==3 and intake["fresh_target_official_replays"]==3 and intake["explicit_imported_type_audits"]==3
    assert intake["canonical_verifier_invoked"] is False and intake["accepted_dependency_rebuilds"]==intake["accepted_dependency_replays"]==0
    for target,accepted in zip(original_targets,intake["modules"]):
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="pair94" and raw["intake_id"]==intake_pin["id"]
        assert raw["source_commit"]==intake["source_commit"] and str(raw["run_id"])=="52031705742"
        assert accepted["status"]=="passed" and accepted["verification_scope"]=="TARGET_ONLY" and accepted["same_object_preserved"] is True
        assert accepted["source_commit"]==intake["source_commit"] and str(accepted["run_id"])=="52031705742" and str(accepted["attempt"])=="1"
        assert accepted["source"]==target["source"] and accepted["imported_audit_source"]==target["audit"] and accepted["endpoints"]==target["endpoints"]
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==accepted["object"][key] for key in ["bytes","sha256"])
    partial_targets=[{"module":"P196.Direct196Nongrowth.FourteenSevenIncoming","name":"FourteenSevenIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c162-FourteenSevenIncoming.lean.txt","blob":"d5ca953748719190ef4f0ce2bd3704199bc110b4","bytes":7579,"sha256":"e7fa2a0feb830651ee80736ea9dce890a549b9009e16953b47ca29b9c906fad9"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c162-FourteenSevenIncoming-full6-6.lean.txt","blob":"40ea902ebf9f587f2afcf6236f70c60b5bde9806","bytes":1022,"sha256":"71d2cf3ec284749d9aafb1187e6b14d90f394aa9d681be59a487474146bd56d3"},"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["Direct196Nongrowth.FourteenSevenIncoming.fourteen_zero_nine_incoming_cover","Direct196Nongrowth.FourteenSevenIncoming.seven_zero_four_incoming_cover"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FourteenPrefixGuard","name":"FourteenPrefixGuard","source":{"blob":"9be00c1ac1fe46d162cade6fc5bf5ac098e237ba","bytes":3125,"sha256":"99648f1881561cb37e07f9fc04ee05ae5dd83a94dc2c846897bd5a8121ad5f12","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c163-FourteenPrefixGuard.lean.txt"},"audit":{"blob":"544c36ddadda10c2822612ee6e8d01cf16f1b917","bytes":1127,"sha256":"dc00437842955f097aacde6c4038ba18cc2f5152f391255b755aa483027b2370","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c163-FourteenPrefixGuard-full7-7.lean.txt"},"imports":["P196.Direct196Overflow.ForwardPrefix"],"endpoints":["Direct196Nongrowth.FourteenPrefixGuard.late_fourteen_zero_third_eighteen","Direct196Nongrowth.FourteenPrefixGuard.late_fourteen_nine_third_cases"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveSmallActualHistory","name":"FiveSmallActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c163-FiveSmallActualHistory-preserve-input-R1.lean.txt","blob":"075cc0f51ee5f549aca55b2cd9aa4d93a446473a","bytes":6592,"sha256":"590202efccc110665107e47f548c2b43194ead208aa136b960f4fb0ceaa04cff"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c163-FiveSmallActualHistory-full7-5-8.lean.txt","blob":"79eafef6c909712fe0de4e15d683a8ebed6590d3","bytes":1368,"sha256":"7c077fe09d61fab22c7c161a4f92d96dccf0b3b9016f72d67eeade45c73e7040"},"imports":["P196.Direct196Nongrowth.StrongFourFiveIncoming","P196.Direct196Nongrowth.FourteenSevenIncoming","P196.Direct196Nongrowth.FourteenPrefixGuard"],"endpoints":["Direct196Nongrowth.FiveSmallActualHistory.actual_fourteen_history","Direct196Nongrowth.FiveSmallActualHistory.actual_five_small_history","Direct196Nongrowth.FiveSmallActualHistory.strong_four_five_history"],"verification_scope":"TARGET_ONLY"}]
    assert [target["module"] for target in partial_targets]==partial_names
    assert sum(len(target["endpoints"]) for target in partial_targets)==7
    partial_pin=DEPS["raw_intakes"][1]
    assert partial_pin["path"] in files and all(files[partial_pin["path"]][key]==partial_pin[key] for key in ["blob","bytes","sha256"])
    partial_data=(ROOT/relative(partial_pin["path"])).read_bytes();match(partial_data,partial_pin,"original terminal-five partial3 publication")
    partial=json.loads(partial_data)
    assert partial["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert partial["mathematical_status"]=="incomplete_or_failed" and partial["mathematical_acceptance"] is None
    assert partial["source_commit"]=="39d837c1023ced6e548e3a79eb73832978e91323" and str(partial["run_id"])=="52036133198" and str(partial["attempt"])=="1"
    assert partial["source_commit"]!=intake["source_commit"]
    assert "acceptance.json" not in partial["readable_files"]
    partial_acceptances={name for name in partial["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert partial_acceptances=={"acceptance-"+target["name"]+".json" for target in partial_targets}
    for target in partial_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==partial_pin["id"]
        assert raw["source_commit"]==partial["source_commit"] and str(raw["run_id"])=="52036133198"
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=partial["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    terminal_targets=[{"module":"P196.Direct196Nongrowth.FiveGrowingTerminalProduct","name":"FiveGrowingTerminalProduct","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c166-FiveGrowingTerminalProduct-finite-cases-R2.lean.txt","blob":"cf468c9aace63417b9f4191638a3b17fb6105455","bytes":19116,"sha256":"98e6977704e18cbfe2cd1d503e1cd59bfe92aa697f17a6b0ae78e5c5cc7fbaa5"},"audit":{"blob":"96af7d15d02a0ab35fe53525897992cf9a6ed0c5","bytes":1893,"sha256":"96c3fdaa7a8b30862db1667d72678ce982f055041031e5d7678fea9e59068574","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c163-FiveGrowingTerminalProduct-full8-4-5-5-5-R1.lean.txt"},"imports":["P196.Direct196Nongrowth.FiveSmallActualHistory","P196.Direct196Nongrowth.TripleProductProfiles"],"endpoints":["Direct196Nongrowth.FiveGrowingTerminalProduct.strong_four_five_terminal_product","Direct196Nongrowth.FiveGrowingTerminalProduct.actual_ports_exact","Direct196Nongrowth.FiveGrowingTerminalProduct.growing_three_exact","Direct196Nongrowth.FiveGrowingTerminalProduct.nongrowing_three_exact","Direct196Nongrowth.FiveGrowingTerminalProduct.mapped_three"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveNongrowingTerminalProduct","name":"FiveNongrowingTerminalProduct","source":{"key":"nongrowing_source","blob":"0e8a508d5f5040b9869630e03c48729524f4d4e5","bytes":10454,"sha256":"c4f6688c2ea436937f1fbec472786734a7590f610ba6063804b68b32365fd63c","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c163-FiveNongrowingTerminalProduct.lean.txt"},"audit":{"key":"nongrowing_audit","blob":"884025f2da80241cc75db0c8c1b589ac70c3a9b0","bytes":610,"sha256":"abdc79ac43626c13c8a0d6a9d406b09f3bfa1b50dabe77052947c7dcf7e6ef88","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c163-FiveNongrowingTerminalProduct-full8.lean.txt"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.FiveNongrowingTerminalProduct.strong_four_five_both_terminal_product"],"verification_scope":"TARGET_ONLY"}]
    assert [target["module"] for target in terminal_targets]==terminal_names
    assert len(terminal_targets)==2 and sum(len(target["endpoints"]) for target in terminal_targets)==6
    terminal_pin=DEPS["raw_intakes"][2]
    assert terminal_pin["path"] in files and all(files[terminal_pin["path"]][key]==terminal_pin[key] for key in ["blob","bytes","sha256"])
    terminal_data=(ROOT/relative(terminal_pin["path"])).read_bytes();match(terminal_data,terminal_pin,"original complete terminal pair2 intake")
    terminal=json.loads(terminal_data)
    assert terminal["status"]=="passed" and terminal["verification_scope"]=="TARGET_ONLY"
    assert terminal["source_commit"]=="ca3b8dc3d9aba81d653259d51edd01efdd6b6458" and terminal["base"]=="bbe1843f686172f71d5f3fae72288c68bedc8466"
    assert terminal["source_commit"] not in {intake["source_commit"],partial["source_commit"]}
    assert terminal["targets"]==terminal_names and [row["module"] for row in terminal["modules"]]==terminal_names
    assert terminal["endpoint_count"]==terminal["explicit_imported_type_audits"]==terminal["explicit_imported_type_examples"]==6
    assert terminal["fresh_target_compilations"]==terminal["fresh_target_official_replays"]==terminal["fresh_target_imported_audit_processes"]==2
    assert terminal["canonical_verifier_invoked"] is False and terminal["accepted_dependency_rebuilds"]==terminal["accepted_dependency_replays"]==0
    for target,accepted in zip(terminal_targets,terminal["modules"]):
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="pair94" and raw["intake_id"]==terminal_pin["id"]
        assert raw["source_commit"]==terminal["source_commit"] and str(raw["run_id"])=="52042714763"
        assert accepted["status"]=="passed" and accepted["verification_scope"]=="TARGET_ONLY" and accepted["same_object_preserved"] is True
        assert accepted["source_commit"]==terminal["source_commit"] and str(accepted["run_id"])=="52042714763" and str(accepted["attempt"])=="1"
        assert accepted["source"]==target["source"] and accepted["imported_audit_source"]==target["audit"] and accepted["endpoints"]==target["endpoints"]
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==accepted["object"][key] for key in ["bytes","sha256"])
    continuation_targets=[{"module":"P196.Direct196Nongrowth.ThreeTwelveIncoming","name":"ThreeTwelveIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c164-ThreeTwelveIncoming.lean.txt","blob":"0de835a75ae6f99918ca0338afaf971b088c4e56","bytes":5736,"sha256":"f07b8ce2f4275c5944139999c76b50a4205fd9416c6f0c725f525d7191401955"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c164-ThreeTwelveIncoming-full6.lean.txt","blob":"54add0ffac9ae30f44f5cb6f54ca0dfcdd4b00c0","bytes":598,"sha256":"e6c5f6bddca8620582eafde6799e3766e99ba06d394776eda97569fa5be3e9a5"},"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["Direct196Nongrowth.ThreeTwelveIncoming.three_ten_twelve_incoming_cover"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveTwelveActualHistory","name":"FiveTwelveActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c164-FiveTwelveActualHistory.lean.txt","blob":"baedaba7eb12f863006ab8ddb6690ad040897465","bytes":7655,"sha256":"5ed473019edc330ede5ea1223f77df2a8e71f401607877eb4cdb37ac98701f5f"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c164-FiveTwelveActualHistory-full7-5-8.lean.txt","blob":"88158ecbdb8eaac0b1b1b84d36a3b0aefb206c5a","bytes":1423,"sha256":"bc1038887c77723b18cdc3ad678eff7b0865dfbcfcd1f00ff95a9b17b4c1ff7b"},"imports":["P196.Direct196Nongrowth.FiveNongrowingTerminalProduct","P196.Direct196Nongrowth.ThreeTwelveIncoming"],"endpoints":["Direct196Nongrowth.FiveTwelveActualHistory.late_one_large_second_impossible","Direct196Nongrowth.FiveTwelveActualHistory.actual_fourteen_twelve_history","Direct196Nongrowth.FiveTwelveActualHistory.strong_four_five_twelve_history"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.TwelveSixIncoming","name":"TwelveSixIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c165-TwelveSixIncoming.lean.txt","blob":"cbbdef3baf14a553af330ebf4c5b8eb91afc3e67","bytes":5254,"sha256":"d12889a12aa68d8e7d077c375394c8cfd674e7d3a597e946c90712cfbd7f73b5"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c165-TwelveSixIncoming-full6.lean.txt","blob":"1e2bd98396fd2575505db45d45074022b07d716e","bytes":642,"sha256":"94ea1980585bf2798463cf5ecb29fc74fac98d74f740747b0232800545070ce6"},"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["Direct196Nongrowth.TwelveSixIncoming.twelve_seven_sixteen_eighteen_incoming_cover"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveSixActualHistory","name":"FiveSixActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c165-FiveSixActualHistory.lean.txt","blob":"e31c36167e2453d87a47affe01ad79870c16dac5","bytes":6596,"sha256":"a123fdefcf8ee461f5bbec8a0c48ba511ae82dc42ec0dd38975a93559fbbdcf2"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c165-FiveSixActualHistory-full5-8.lean.txt","blob":"5f222de572e8b4cb43c56a6af78c4a5b3f1efb3a","bytes":909,"sha256":"27fc68cf3665cca6b99e3567c0e76c7f603876577cfc5bf86c75c65397103f32"},"imports":["P196.Direct196Nongrowth.FiveTwelveActualHistory","P196.Direct196Nongrowth.TwelveSixIncoming"],"endpoints":["Direct196Nongrowth.FiveSixActualHistory.actual_fourteen_six_history","Direct196Nongrowth.FiveSixActualHistory.strong_four_five_six_history"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.TwoTenTwelveIncoming","name":"TwoTenTwelveIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c166-TwoTenTwelveIncoming.lean.txt","blob":"c3a668f899a0762b4e048eec73ec8adda01b67aa","bytes":7419,"sha256":"5cf8b0574841333de1964c9863d72bc6fbdafa14e9e59a83af6a48748d8a183d"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c166-TwoTenTwelveIncoming-full6-7.lean.txt","blob":"0261fa77ca2fe8a8a85e6498a93f2de16fba6e7e","bytes":1100,"sha256":"28387bc468d90eb26593adc5b9cfc3e0b8f6e155bfdd1be2ffdb676be943b698"},"imports":["P196.Direct196Overflow.ForwardPrefix"],"endpoints":["Direct196Nongrowth.TwoTenTwelveIncoming.two_ten_twelve_incoming_cover","Direct196Nongrowth.TwoTenTwelveIncoming.late_two_ten_twelve_incoming"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveTwoActualHistory","name":"FiveTwoActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c167-FiveTwoActualHistory-public-constructor-R2.lean.txt","blob":"de5ed95f9210c701603017cd5d7a1e50afd66d21","bytes":4985,"sha256":"a54945dcfa49a88a8ae0b6ca56edbb0f5af39dbfa946d11603c4db0e95ddba0b"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c167-FiveTwoActualHistory-full7-8-R2.lean.txt","blob":"eed638ac654eb03707c2e3fb7122395a957d7269","bytes":1010,"sha256":"08f9eaf39a865afdece03e8a3cee2ccdf13207e5a34be7fdc5c1bcd7cc75b818"},"imports":["P196.Direct196Nongrowth.FiveNongrowingTerminalProduct","P196.Direct196Nongrowth.TwoTenTwelveIncoming"],"endpoints":["Direct196Nongrowth.FiveTwoActualHistory.actual_two_history","Direct196Nongrowth.FiveTwoActualHistory.strong_four_five_two_history"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.SixPrefixFourStep","name":"SixPrefixFourStep","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c166-SixPrefixFourStep.lean.txt","blob":"1ed2d01cc9ff4a9ca9da0e2a8963f1634dfed04b","bytes":9198,"sha256":"ff6bdd80405719789856fc49b61b082db1a293b9e230643eecc3c2e51aeb7c31"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c166-SixPrefixFourStep-full10.lean.txt","blob":"47dd74e22dd7686c227d0d0cd783aecde07b5d1e","bytes":571,"sha256":"b8c637da06fa18e926a056538e541f60de7f2f9abdc5af67f23fd28b3c299a6d"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.SixPrefixFourStep.four_step_six_prefixes"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveSixPrefixActualHistory","name":"FiveSixPrefixActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c166-FiveSixPrefixActualHistory.lean.txt","blob":"52fd678b035f0e005c60035d42fdc3d4ac23cea6","bytes":10073,"sha256":"c2ff8e1dc147e4b48ea3caa49a12a95cca9ad7b83273352a5049150d62afedde"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c166-FiveSixPrefixActualHistory-full4-7.lean.txt","blob":"aaec4ba957e39f712d4eece6c2e8edbbe402a39d","bytes":936,"sha256":"73723096daa5e7eba27c6770a7aa4840159d22ed6daa3d6cf079e276ead7bd39"},"imports":["P196.Direct196Nongrowth.FiveSixActualHistory","P196.Direct196Nongrowth.SixPrefixFourStep"],"endpoints":["Direct196Nongrowth.FiveSixPrefixActualHistory.actual_fourteen_six_prefix_history","Direct196Nongrowth.FiveSixPrefixActualHistory.strong_four_five_six_prefix_history"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.FiveSixTwoActualHistory","name":"FiveSixTwoActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c167-FiveSixTwoActualHistory.lean.txt","blob":"b3408f6901de089b7593f6a6ec26511c268c935b","bytes":4493,"sha256":"23f184e0834b2bedf332496fc5f07569be0439bec8519236ddba4b82deee1f0d"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c167-FiveSixTwoActualHistory-full8.lean.txt","blob":"ac582ba40cc8a645bd1f6152b0d73405077d7677","bytes":584,"sha256":"6de58c66a2f8ff656e48d62c0b841bc40a6b259053f08114cf689522627afe52"},"imports":["P196.Direct196Nongrowth.FiveSixPrefixActualHistory","P196.Direct196Nongrowth.FiveTwoActualHistory"],"endpoints":["Direct196Nongrowth.FiveSixTwoActualHistory.strong_four_five_six_two_history"],"verification_scope":"TARGET_ONLY"}]
    assert [target["module"] for target in continuation_targets]==continuation_names
    assert len(continuation_targets)==9 and sum(len(target["endpoints"]) for target in continuation_targets)==15
    continuation_pin=DEPS["raw_intakes"][3]
    assert continuation_pin["id"]=="next-ten-original-partial-nine-publication"
    assert continuation_pin["path"] in files and all(files[continuation_pin["path"]][key]==continuation_pin[key] for key in ["blob","bytes","sha256"])
    continuation_data=(ROOT/relative(continuation_pin["path"])).read_bytes();match(continuation_data,continuation_pin,"original next-ten partial9 publication")
    continuation=json.loads(continuation_data)
    assert continuation["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert continuation["mathematical_status"]=="incomplete_or_failed" and continuation["mathematical_acceptance"] is None
    assert continuation["source_commit"]=="13945d7ca9a0987eddf6cd305241b243b0e85a91" and str(continuation["run_id"])=="52047528309" and str(continuation["attempt"])=="1"
    assert continuation["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"]}
    assert "acceptance.json" not in continuation["readable_files"]
    continuation_acceptances={name for name in continuation["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert continuation_acceptances=={"acceptance-"+target["name"]+".json" for target in continuation_targets}
    for target in continuation_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==continuation_pin["id"]
        assert raw["source_commit"]==continuation["source_commit"] and str(raw["run_id"])=="52047528309" and str(raw["attempt"])=="1"
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=continuation["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    repaired_targets=[{"module":"P196.Direct196Nongrowth.StrongFourNineTerminalProduct","name":"StrongFourNineTerminalProduct","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c173-StrongFourNineTerminalProduct-natural-cases-R3.lean.txt","blob":"765489d6d262c2b5f455011ecd0d100f6312ec60","bytes":20559,"sha256":"9d0d087980ed2b2c9c3e61210534c3de460dfb4fc13362a05f61df643b19a770"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c167-StrongFourNineTerminalProduct-full8.lean.txt","blob":"7cf0a69abe632da867bf5d2451d1d0de1326a05e","bytes":629,"sha256":"697b9333c8c8057b8a5e28f810b3c3de6c2e93767548cbb35ba7f1bbc42af178"},"imports":["Lean","P196.Direct196Nongrowth.FiveTwoActualHistory"],"endpoints":["Direct196Nongrowth.StrongFourNineTerminalProduct.strong_four_nine_terminal_product"],"verification_scope":"TARGET_ONLY"},{"module":"P196.Direct196Nongrowth.ElevenEightIncoming","name":"ElevenEightIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c168-ElevenEightIncoming-core-cases-R1.lean.txt","blob":"854b0e444a14e8a56d8c7ec2deacc4e524478298","bytes":7305,"sha256":"5970187f6cc0f7f2bffd43742d5b9fd6839031af4c90a581fa793a27e6de245f"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c168-ElevenEightIncoming-full6-7-7.lean.txt","blob":"a4f03888a2b37009dbfdbc8ba4b529a4b69e18ea","bytes":1413,"sha256":"03084d332179f7e7e133f8802a993c188ea494fd7f9ae9cc165b2360e4539785"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual"],"endpoints":["Direct196Nongrowth.ElevenEightIncoming.eleven_eight_incoming_cover","Direct196Nongrowth.ElevenEightIncoming.late_eleven_eight_incoming","Direct196Nongrowth.ElevenEightIncoming.actual_eleven_eight_history"],"verification_scope":"TARGET_ONLY"}]
    assert [target["module"] for target in repaired_targets]==repaired_names
    assert len(repaired_targets)==2 and sum(len(target["endpoints"]) for target in repaired_targets)==4
    repaired_pin=DEPS["raw_intakes"][4]
    assert repaired_pin["id"]=="fixed-seven-r3-original-partial-two-publication"
    assert repaired_pin["path"] in files and all(files[repaired_pin["path"]][key]==repaired_pin[key] for key in ["blob","bytes","sha256"])
    repaired_data=(ROOT/relative(repaired_pin["path"])).read_bytes();match(repaired_data,repaired_pin,"original corrected fixed7 R3 partial2 publication")
    repaired=json.loads(repaired_data)
    assert repaired["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert repaired["mathematical_status"]=="incomplete_or_failed" and repaired["mathematical_acceptance"] is None
    assert repaired["source_commit"]=="0d0b78b610421587d05ada640742175d885ac026" and str(repaired["run_id"])=="52058090071" and str(repaired["attempt"])=="1"
    assert repaired["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"]}
    assert "acceptance.json" not in repaired["readable_files"]
    repaired_acceptances={name for name in repaired["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert repaired_acceptances=={"acceptance-"+target["name"]+".json" for target in repaired_targets}
    for target in repaired_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==repaired_pin["id"]
        assert raw["source_commit"]==repaired["source_commit"] and str(raw["run_id"])=="52058090071" and str(raw["attempt"])=="1"
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=repaired["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next14_targets=[{"module":"P196.Direct196Nongrowth.FiveFourteenIncoming","name":"FiveFourteenIncoming","source":{"blob":"66405ae13b7b3b12ac6f26e7b91e21ddbce2ff84","bytes":12083,"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c175-FiveFourteenIncoming-growing-private-split-R2.lean.txt","sha256":"b0fdc55fd09fa28c628c870dd47568d4913badd68baf5748aa3e45d44740a331"},"audit":{"blob":"a981b1ac1d35fe85df1464e4a4fc7189ac179313","bytes":1430,"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c169-FiveFourteenIncoming-full6-7-7.lean.txt","sha256":"05026f6848432c43148629cbc200b18d62ba9627298baa9561f2ec9183961a8a"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual"],"endpoints":["Direct196Nongrowth.FiveFourteenIncoming.five_fourteen_incoming_cover","Direct196Nongrowth.FiveFourteenIncoming.late_five_fourteen_incoming","Direct196Nongrowth.FiveFourteenIncoming.actual_five_fourteen_history"],"object":{"bytes":2057704,"sha256":"50af510e1a120d73208157f48ff22aea74b305ba534a6528e461a40a21622a74"},"verification_scope":"TARGET_ONLY"}]
    assert [target["module"] for target in next14_targets]==next14_names
    assert len(next14_targets)==1 and sum(len(target["endpoints"]) for target in next14_targets)==3
    next14_pin=DEPS["raw_intakes"][5]
    assert next14_pin["id"]=="next14-original-partial-one"
    assert {key:next14_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52064136451-1/PUBLICATION.json","blob":"008405f38ae2ea6f2cdb47c6ca4a3951743074bb","bytes":21693,"sha256":"969732ee3e41d1db07b2f429ac6ce58f59f7596f843a7e98e4a86f4fefcdbde0"}
    assert next14_pin["path"] in files and all(files[next14_pin["path"]][key]==next14_pin[key] for key in ["blob","bytes","sha256"])
    next14_data=(ROOT/relative(next14_pin["path"])).read_bytes();match(next14_data,next14_pin,"original next14 partial1 publication")
    next14=json.loads(next14_data)
    assert next14["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next14["mathematical_status"]=="incomplete_or_failed" and next14["mathematical_acceptance"] is None
    assert next14["source_commit"]=="ca3366ef3d5298cf9024402a263c6ddf999bdc71" and str(next14["run_id"])=="52064136451" and str(next14["attempt"])=="1"
    assert next14["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"]}
    assert "acceptance.json" not in next14["readable_files"]
    next14_acceptances={name for name in next14["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next14_acceptances=={"acceptance-"+target["name"]+".json" for target in next14_targets}
    next14_stage_files={name for name in next14["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next14_stage_files==set(["compile-FiveFourteenIncoming.json","compile-FiveFourteenIncoming.log","compile-FiveSixTwoElevenActualHistory.json","compile-FiveSixTwoElevenActualHistory.log","imported-type-audit-FiveFourteenIncoming.json","imported-type-audit-FiveFourteenIncoming.log","official-replay-FiveFourteenIncoming.json","official-replay-FiveFourteenIncoming.log"])
    next14_failed_module="P196.Direct196Nongrowth.FiveSixTwoElevenActualHistory"
    next14_unattempted_modules=["P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming"]
    assert len(next14_unattempted_modules)==len(set(next14_unattempted_modules))==12
    assert not set(next14_unattempted_modules)&set(next14_names+[next14_failed_module])
    next14_archive=next(row for row in DEPS["archives"] if row["id"]=="next14-original-partial-one")
    assert next14_archive["bytes"]==next14["archive"]["bytes"]==33699234
    assert next14_archive["sha256"]==next14["archive"]["sha256"]=="f4b7acaa518ea249e6c5a50a72ebabc2cedefea4c81e134e0d23b08f6cdaf55b"
    assert len(next14_archive["parts"])==len(next14["archive"]["parts"])==9
    for declared,published in zip(next14_archive["parts"],next14["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next14_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next14_pin["id"]
        assert raw["source_commit"]==next14["source_commit"] and str(raw["run_id"])=="52064136451" and str(raw["attempt"])=="1"
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next14_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next14["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next18_targets=[{"module":"P196.Direct196Nongrowth.FiveSixTwoElevenActualHistory","name":"FiveSixTwoElevenActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c178-FiveSixTwoElevenActualHistory-private-linear-split-R1.lean.txt","blob":"c0586b776a215c5026af7c82d59b0978600bcb65","bytes":12269,"sha256":"4df08afe5862c20cbc6f90df40a4ebce49e1ab30cdf408c8aed43d97a680eb98"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c170-FiveSixTwoElevenActualHistory-full6-8.lean.txt","blob":"9aae873e7f4ffc0ca9a991bed0a63714a89848ac","bytes":1111,"sha256":"d9c297a9d3a6c25e5f876aab04e95dd5c3ec7bc188d6bac7ac32c15f0fb979af"},"imports":["P196.Direct196Nongrowth.FiveSixTwoActualHistory","P196.Direct196Nongrowth.ElevenEightIncoming"],"endpoints":["Direct196Nongrowth.FiveSixTwoElevenActualHistory.actual_two_eleven_history","Direct196Nongrowth.FiveSixTwoElevenActualHistory.strong_four_five_six_two_eleven_history"],"verification_scope":"TARGET_ONLY","object":{"bytes":1035552,"sha256":"0969073f78c1de8a635efba93f6d7d3683cfdebb4e123b01a139127e3075ab6b"}}]
    assert [target["module"] for target in next18_targets]==next18_names
    assert len(next18_targets)==1 and sum(len(target["endpoints"]) for target in next18_targets)==2
    next18_pin=DEPS["raw_intakes"][6]
    assert next18_pin["id"]=="next18-original-partial-one"
    assert {key:next18_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52071757814-1/PUBLICATION.json","blob":"3c9de0a1e9528527181bda9c18260ea9d9badfdc","bytes":21831,"sha256":"7c1c52bde54b991a775f0cc4d66c325710652fa819133c2470c908049be6846b"}
    assert next18_pin["path"] in files and all(files[next18_pin["path"]][key]==next18_pin[key] for key in ["blob","bytes","sha256"])
    next18_data=(ROOT/relative(next18_pin["path"])).read_bytes();match(next18_data,next18_pin,"original next18 partial1 publication")
    next18=json.loads(next18_data)
    assert next18["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next18["mathematical_status"]=="incomplete_or_failed" and next18["mathematical_acceptance"] is None
    assert next18["source_commit"]=="17db0e7606c5c8486d3eaaf079eaee973e7cfcba" and str(next18["run_id"])=="52071757814" and str(next18["attempt"])=="1"
    assert next18["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"]}
    assert "acceptance.json" not in next18["readable_files"]
    next18_acceptances={name for name in next18["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next18_acceptances=={"acceptance-"+target["name"]+".json" for target in next18_targets}
    next18_stage_files={name for name in next18["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next18_stage_files==set(["compile-FiveSixTwoElevenActualHistory.json","compile-FiveSixTwoElevenActualHistory.log","compile-FiveSixTwoSeventeenActualHistory.json","compile-FiveSixTwoSeventeenActualHistory.log","imported-type-audit-FiveSixTwoElevenActualHistory.json","imported-type-audit-FiveSixTwoElevenActualHistory.log","official-replay-FiveSixTwoElevenActualHistory.json","official-replay-FiveSixTwoElevenActualHistory.log"])
    next18_failed_module="P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory"
    next18_unattempted_modules=["P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.OneThreeElevenProductFourth","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory"]
    assert len(next18_unattempted_modules)==len(set(next18_unattempted_modules))==16
    assert not set(next18_unattempted_modules)&set(next18_names+[next18_failed_module])
    next18_failed_pins={"compile-FiveSixTwoSeventeenActualHistory.json":{"blob_sha":"ad404e4fd471c65d5e8a42772f26f44c7389f34d","bytes":1133,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52071757814-1/compile-FiveSixTwoSeventeenActualHistory.json","sha256":"059d7872ef0a448b929e04c4cea87b72994b3b8fd2f656a032535313f9ecabe7","storage":"single_blob"},"compile-FiveSixTwoSeventeenActualHistory.log":{"blob_sha":"55f44ba01be7a81e39f0a773adbac0ddeae73e32","bytes":556,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52071757814-1/compile-FiveSixTwoSeventeenActualHistory.log","sha256":"05b26201593bcf29b5b36f86c777cf947c4e905a019b76abdcdf02e0563d33c5","storage":"single_blob"}}
    assert all(next18["readable_files"][name]==pin for name,pin in next18_failed_pins.items())
    next18_archive=next(row for row in DEPS["archives"] if row["id"]=="next18-original-partial-one")
    assert next18_archive["bytes"]==next18["archive"]["bytes"]==34099491
    assert next18_archive["sha256"]==next18["archive"]["sha256"]=="2d6e0204d4e9bd01b38b497d2ae81469f5899d98e5b17c7ee68aac094c3d6203"
    assert len(next18_archive["parts"])==len(next18["archive"]["parts"])==9
    for declared,published in zip(next18_archive["parts"],next18["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next18_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next18_pin["id"]
        assert raw["source_commit"]==next18["source_commit"] and str(raw["run_id"])=="52071757814" and str(raw["attempt"])=="1"
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next18_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next18["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next27_targets=[{"module":"P196.Direct196Nongrowth.OneThreeElevenProductFourth","name":"OneThreeElevenProductFourth","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c178-OneThreeElevenProductFourth.lean.txt","blob":"4b72e72cfabed70cb29da4c40ba77f7df2efc97c","bytes":6128,"sha256":"79f2fbc43b4673a6cf0346930828a7f2b07d888e799230026549ae5a871fb1c7"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c178-OneThreeElevenProductFourth-full7.lean.txt","blob":"9ac2ac08d34696362e675eb879edf8fd923ae123","bytes":530,"sha256":"5f862429316a875ca73a6344cd8bf40faf894f14375653291374fcaf2ff1b836"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.OneThreeElevenProductFourth.product_one_three_eleven_fourth"],"object":{"bytes":715768,"sha256":"2486e07e431f30938377eff897559ff83b4a36482f96b27649bd1c13f11df284"}},{"module":"P196.Direct196Nongrowth.OneThreeEightProductFourth","name":"OneThreeEightProductFourth","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c181-OneThreeEightProductFourth.lean.txt","blob":"4a82da6ff45f8b489f20e06cc4ec5fef96da06b3","bytes":5818,"sha256":"1c3819a052a5a413e6237fcd5210e1e89f9c35bb0ba46e33c2e1b5174935362c"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c181-OneThreeEightProductFourth-full7.lean.txt","blob":"b1a1e768c27f31d6368b14a1b3ffbc97823d0d05","bytes":540,"sha256":"e96931e8e96338a9776ec5f8602d2a669a5efc1be504f6b1c7cdf905aebb4437"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.OneThreeEightProductFourth.product_one_three_eight_fourth_not_six"],"object":{"bytes":625184,"sha256":"2eae038a216be00c7cc9c269a6c88a74df0f9afa2e929bb72b39ce3eb5d2ea41"}},{"module":"P196.Direct196Nongrowth.OneThreeSixProductFourth","name":"OneThreeSixProductFourth","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c182-OneThreeSixProductFourth.lean.txt","blob":"02d50b237ab5dd7b6bb28a5b9430208fc13678c2","bytes":8721,"sha256":"272ff88cd3d9bcdff0dbd8da14f3cb07e74450a13c91095ce45ab900de634857"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c182-OneThreeSixProductFourth-full7.lean.txt","blob":"71d1419c68cfa46d1f727045250dd13a6d4b273a","bytes":512,"sha256":"08fd96eff567fa7eb29cb9efac63b1f13250c4cd2102d9a4c903e2796936d8ba"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.OneThreeSixProductFourth.product_one_three_six_fourth"],"object":{"bytes":969216,"sha256":"291bd18250173922b15793d5e34b9ce5a77515491f25abfda37f89e7b99bdd75"}}]
    assert [target["module"] for target in next27_targets]==next27_names
    assert len(next27_targets)==3 and sum(len(target["endpoints"]) for target in next27_targets)==3
    next27_pin=DEPS["raw_intakes"][7]
    assert next27_pin["id"]=="next27-original-partial-three"
    assert {key:next27_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52078918473-1/PUBLICATION.json","blob":"b4f3fff628fb963518b772f0397100601163ac57","bytes":27479,"sha256":"1000d01de8273cc49783994c601fc978215f4fb1c27c40f0e237a8e55408cbff"}
    assert next27_pin["path"] in files and all(files[next27_pin["path"]][key]==next27_pin[key] for key in ["blob","bytes","sha256"])
    next27_data=(ROOT/relative(next27_pin["path"])).read_bytes();match(next27_data,next27_pin,"original next27 partial3 publication")
    next27=json.loads(next27_data)
    assert next27["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next27["mathematical_status"]=="incomplete_or_failed" and next27["mathematical_acceptance"] is None
    assert next27["source_commit"]=="f4322d1da0e278952f25ee429b96abf85803bf32" and str(next27["run_id"])=="52078918473" and str(next27["attempt"])=="1"
    assert next27["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"]}
    assert "acceptance.json" not in next27["readable_files"]
    next27_acceptances={name for name in next27["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next27_acceptances=={"acceptance-"+target["name"]+".json" for target in next27_targets}
    next27_stage_files={name for name in next27["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next27_stage_files==set(["compile-OneThreeEightProductFourth.json","compile-OneThreeEightProductFourth.log","compile-OneThreeElevenProductFourth.json","compile-OneThreeElevenProductFourth.log","compile-OneThreeSixProductFourth.json","compile-OneThreeSixProductFourth.log","compile-ThirdFourteenTerminalObstruction.json","compile-ThirdFourteenTerminalObstruction.log","imported-type-audit-OneThreeEightProductFourth.json","imported-type-audit-OneThreeEightProductFourth.log","imported-type-audit-OneThreeElevenProductFourth.json","imported-type-audit-OneThreeElevenProductFourth.log","imported-type-audit-OneThreeSixProductFourth.json","imported-type-audit-OneThreeSixProductFourth.log","official-replay-OneThreeEightProductFourth.json","official-replay-OneThreeEightProductFourth.log","official-replay-OneThreeElevenProductFourth.json","official-replay-OneThreeElevenProductFourth.log","official-replay-OneThreeSixProductFourth.json","official-replay-OneThreeSixProductFourth.log"])
    next27_failed_module="P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction"
    next27_unattempted_modules=["P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory"]
    assert len(next27_unattempted_modules)==len(set(next27_unattempted_modules))==23
    assert not set(next27_unattempted_modules)&set(next27_names+[next27_failed_module])
    next27_failed_pins={"compile-ThirdFourteenTerminalObstruction.json":{"blob_sha":"cd515c5555dab1c3a03752199eebcf5ac7b4a09b","bytes":1135,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52078918473-1/compile-ThirdFourteenTerminalObstruction.json","sha256":"ae9e2e5eb5dd431204178d66254544c33f591f7dd9cc1c68b86f427f39bbe44a","storage":"single_blob"},"compile-ThirdFourteenTerminalObstruction.log":{"blob_sha":"7ab6c67b3adbf0b024f707592bdc6e34eba0ead3","bytes":2064,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52078918473-1/compile-ThirdFourteenTerminalObstruction.log","sha256":"2eea45616d3b4be350261bfbaa4e3a052b7f39b9de359b24dbc278aee9d666fd","storage":"single_blob"}}
    assert all(next27["readable_files"][name]==pin for name,pin in next27_failed_pins.items())
    next27_archive=next(row for row in DEPS["archives"] if row["id"]=="next27-original-partial-three")
    assert next27_archive["bytes"]==next27["archive"]["bytes"]==34956451
    assert next27_archive["sha256"]==next27["archive"]["sha256"]=="e5064a69c3a7147893f5fdd4adacd6d8e7a719a89f518dacd13d797e67ef73f8"
    assert len(next27_archive["parts"])==len(next27["archive"]["parts"])==9
    for declared,published in zip(next27_archive["parts"],next27["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next27_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next27_pin["id"]
        assert raw["source_commit"]==next27["source_commit"] and str(raw["run_id"])=="52078918473" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="28500dd5dd35251d5e36433b5d5ce5b7db63350f" and str(raw["original_origin"]["job_id"])=="161030757379"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52078918473-1/PUBLICATION.json","blob":"b4f3fff628fb963518b772f0397100601163ac57","bytes":27479,"sha256":"1000d01de8273cc49783994c601fc978215f4fb1c27c40f0e237a8e55408cbff"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next27_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next27["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next34_targets=[{"module":"P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","name":"ThirdFourteenTerminalObstruction","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c187-ThirdFourteenTerminalObstruction-safe-prefixData-R1.lean.txt","blob":"50935c565ceae7ff14a01ec51c3c052380692591","bytes":10962,"sha256":"1b87f6d595d5ccdcfc49ee294ff7d0107f4badc3b0f554aa08748492a89bdda4"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c179-ThirdFourteenTerminalObstruction-full6.lean.txt","blob":"a22f767fad31fc360481678c31206f0a8ae03030","bytes":565,"sha256":"70e274a2ee15d06ba841b8e7108958c3e7e678856ce232a0da24237f576b4d4c"},"imports":["P196.Direct196Nongrowth.OneThreeElevenProductFourth"],"endpoints":["Direct196Nongrowth.ThirdFourteenTerminalObstruction.third_fourteen_terminal_impossible"],"object":{"bytes":922352,"sha256":"553b4c484026346132e2778a7a9e2d7342ddcea34fda079c52c8019798454a96"}},{"module":"P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","name":"ThirdThirteenTerminalCarry","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c187-ThirdThirteenTerminalCarry-safe-prefixData-R1.lean.txt","blob":"9d114ca8d7dd1cc5cc030c18cc986d680ce229e8","bytes":15109,"sha256":"c54b4884419c4af54f4c3225fb8f6b99bc702c7d35ca3b5dabba0fc459a358be"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c181-ThirdThirteenTerminalCarry-product-eight-R1-full6.lean.txt","blob":"29ee972abfcc09d0b17296da2bcfbf4abb38294a","bytes":695,"sha256":"a8edff2735813de2178137841d5ea8f3481d9cd1a78dd817a0e24cc3a6136895"},"imports":["P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.OneThreeEightProductFourth"],"endpoints":["Direct196Nongrowth.ThirdThirteenTerminalCarry.third_thirteen_terminal_refinement"],"object":{"bytes":915728,"sha256":"356704470cac9afffe1341097d915676995d216b71d3823bb5c3af526007fd2a"}}]
    assert [target["module"] for target in next34_targets]==next34_names
    assert len(next34_targets)==2 and sum(len(target["endpoints"]) for target in next34_targets)==2
    next34_pin=DEPS["raw_intakes"][8]
    assert next34_pin["id"]=="next34-original-partial-two"
    assert {key:next34_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52087189699-1/PUBLICATION.json","blob":"2c54c6780bea2f21efbe361b0be0946ca002b4a3","bytes":24693,"sha256":"90f7e9d2df295dd06a7d36eb5e290e76aad3f3d811e0ac82d5517f7c5b7a28af"}
    assert next34_pin["path"] in files and all(files[next34_pin["path"]][key]==next34_pin[key] for key in ["blob","bytes","sha256"])
    next34_data=(ROOT/relative(next34_pin["path"])).read_bytes();match(next34_data,next34_pin,"original next34 partial2 publication")
    next34=json.loads(next34_data)
    assert next34["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next34["mathematical_status"]=="incomplete_or_failed" and next34["mathematical_acceptance"] is None
    assert next34["source_commit"]=="ae9fb01089c5f3cade5cb2993db7b16dda0ed69b" and str(next34["run_id"])=="52087189699" and str(next34["attempt"])=="1"
    assert next34["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"]}
    assert "acceptance.json" not in next34["readable_files"]
    next34_acceptances={name for name in next34["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next34_acceptances=={"acceptance-"+target["name"]+".json" for target in next34_targets}
    next34_stage_files={name for name in next34["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next34_stage_files==set(["compile-ThirdElevenTerminalCarry.json","compile-ThirdElevenTerminalCarry.log","compile-ThirdFourteenTerminalObstruction.json","compile-ThirdFourteenTerminalObstruction.log","compile-ThirdThirteenTerminalCarry.json","compile-ThirdThirteenTerminalCarry.log","imported-type-audit-ThirdFourteenTerminalObstruction.json","imported-type-audit-ThirdFourteenTerminalObstruction.log","imported-type-audit-ThirdThirteenTerminalCarry.json","imported-type-audit-ThirdThirteenTerminalCarry.log","official-replay-ThirdFourteenTerminalObstruction.json","official-replay-ThirdFourteenTerminalObstruction.log","official-replay-ThirdThirteenTerminalCarry.json","official-replay-ThirdThirteenTerminalCarry.log"])
    next34_failed_module="P196.Direct196Nongrowth.ThirdElevenTerminalCarry"
    next34_unattempted_modules=["P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory"]
    assert len(next34_unattempted_modules)==len(set(next34_unattempted_modules))==31
    assert not set(next34_unattempted_modules)&set(next34_names+[next34_failed_module])
    next34_failed_pins={"compile-ThirdElevenTerminalCarry.json":{"blob_sha":"36b260935b589be77282726858e3e7037df56d9b","bytes":1118,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52087189699-1/compile-ThirdElevenTerminalCarry.json","sha256":"f78df330c89b25cf6b8f65275b4ba8d02ba0af083aec3d5f538bdcac64dcc5be","storage":"single_blob"},"compile-ThirdElevenTerminalCarry.log":{"blob_sha":"2c174143686a7c35e04cc977845992b14aae576e","bytes":227,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52087189699-1/compile-ThirdElevenTerminalCarry.log","sha256":"0984aafb276e3ccff79af23e0167aeb84ddb0c65dabbcf1a8c1876429c19ba24","storage":"single_blob"}}
    assert all(next34["readable_files"][name]==pin for name,pin in next34_failed_pins.items())
    next34_archive=next(row for row in DEPS["archives"] if row["id"]=="next34-original-partial-two")
    assert next34_archive["bytes"]==next34["archive"]["bytes"]==35653682
    assert next34_archive["sha256"]==next34["archive"]["sha256"]=="359b90023f86f8d1ff78468a5f5ee58532c2b7a6fa65885b85b377772c62012f"
    assert len(next34_archive["parts"])==len(next34["archive"]["parts"])==9
    for declared,published in zip(next34_archive["parts"],next34["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next34_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next34_pin["id"]
        assert raw["source_commit"]==next34["source_commit"] and str(raw["run_id"])=="52087189699" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="6c50211b5487eb787cce01e9b7210443c35f7d34" and str(raw["original_origin"]["job_id"])=="161057263559"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52087189699-1/PUBLICATION.json","blob":"2c54c6780bea2f21efbe361b0be0946ca002b4a3","bytes":24693,"sha256":"90f7e9d2df295dd06a7d36eb5e290e76aad3f3d811e0ac82d5517f7c5b7a28af"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next34_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next34["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next49_targets=[{"module":"P196.Direct196Nongrowth.ThirdElevenTerminalCarry","name":"ThirdElevenTerminalCarry","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c190-ThirdElevenTerminalCarry-unused-Q-R2.lean.txt","blob":"0277b0d0f0308102e0c66a6e71f651a703ab52f2","bytes":11815,"sha256":"2fe2dbf460ef5bb452f435c9c4f5b345ae23ee3c938ddf6d871ae43cc4cca539"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c181-ThirdElevenTerminalCarry-full6.lean.txt","blob":"8479aebbc2964b7db528eb923b7d2555a809efd1","bytes":732,"sha256":"7fb6f17a1437540df67bab0f3835c79b5f9c5398f778b5e9aa9b5cf7f33e9fdc"},"imports":["P196.Direct196Nongrowth.ThirdThirteenTerminalCarry"],"endpoints":["Direct196Nongrowth.ThirdElevenTerminalCarry.third_eleven_terminal_refinement"],"object":{"bytes":597520,"sha256":"7633f6625a6b71c0154326b921b7e10c192ba71c7af78923c6bdd35b671a1bb9"}},{"module":"P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","name":"ThirdTwelveTerminalCarry","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c187-ThirdTwelveTerminalCarry-safe-prefixData-R1.lean.txt","blob":"b9fa0d49800f6aa6e5147d286459e1c82c2ef2dd","bytes":6070,"sha256":"84b8d996dd9d55f8775d9e07c4187f7970898e9e75f326dd0c805db0f8338e51"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c182-ThirdTwelveTerminalCarry-full6.lean.txt","blob":"49c7b5afdd5fdc100b2a78e8ef99b08d619a79e8","bytes":667,"sha256":"23689742a9617eabcce94de8cae3d5f22d58531fb53c481a8a71f7616331dbd3"},"imports":["P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.OneThreeSixProductFourth"],"endpoints":["Direct196Nongrowth.ThirdTwelveTerminalCarry.third_twelve_terminal_refinement"],"object":{"bytes":319104,"sha256":"01327a67eb5794f7967f53b8b8ed84c1879efd0ed39de3ca102bf663b6dc7e8f"}},{"module":"P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","name":"OneThreeSevenTerminalCounterexample","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c180-OneThreeSevenTerminalCounterexample.lean.txt","blob":"e3163ca6323ca9a0d4dd48fa065a20b8263441ea","bytes":2023,"sha256":"bd35e15ac3a31618ad9b7b0263044957f19fe1c23fac4df41e52b9a2b1dc8bc0"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c180-OneThreeSevenTerminalCounterexample-full0.lean.txt","blob":"9f1b7005efb12ac7ea3b7785c6a464abca0faa33","bytes":584,"sha256":"5e5d11229fe9a6677b60d87cdec59f97748d40382c2b651f2a3981636b16bcb3"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.OneThreeSevenTerminalCounterexample.symmetric_terminal_counterexample"],"object":{"bytes":368160,"sha256":"73605f75e90ece9e4e08df78efdee8f494816897c31eb557afd527cba164a7f3"}},{"module":"P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","name":"OneThreeTenTerminalCounterexamples","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c181-OneThreeTenTerminalCounterexamples.lean.txt","blob":"ee54486204ff32729b1858f78939196c5f9a5b1a","bytes":3192,"sha256":"53baf009b64b469a64d6a04e8cfa0904cacd07244fd35a2d81aa61126c75789f"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c181-OneThreeTenTerminalCounterexamples-full0-0.lean.txt","blob":"1e250dde20592d8e03f908857bcd4f8333b598c3","bytes":921,"sha256":"4451e3d909f07b427f34b888bd19f2dfc31fa2091226707cd881cfa9af05dffa"},"imports":["P196.Direct196Nongrowth.FiveGrowingTerminalProduct"],"endpoints":["Direct196Nongrowth.OneThreeTenTerminalCounterexamples.symmetric_eleven_terminal_counterexample","Direct196Nongrowth.OneThreeTenTerminalCounterexamples.symmetric_sixteen_terminal_counterexample"],"object":{"bytes":334264,"sha256":"5f937a1f0db9010463bca28336437fd43ca0c5caa353f65d925549b2c7838a4b"}}]
    assert [target["module"] for target in next49_targets]==next49_names
    assert len(next49_targets)==4 and sum(len(target["endpoints"]) for target in next49_targets)==5
    next49_pin=DEPS["raw_intakes"][9]
    assert next49_pin["id"]=="next49-original-partial-four"
    assert {key:next49_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52096968118-1/PUBLICATION.json","blob":"9bec7f2ca7f5274988edecf505dccd0947a6a84e","bytes":30497,"sha256":"720cc6e7abdd60e54eb87895ad6a5d5f030fa90842b8bc0d028cad3341472113"}
    assert next49_pin["path"] in files and all(files[next49_pin["path"]][key]==next49_pin[key] for key in ["blob","bytes","sha256"])
    next49_data=(ROOT/relative(next49_pin["path"])).read_bytes();match(next49_data,next49_pin,"original next49 partial4 publication")
    next49=json.loads(next49_data)
    assert next49["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next49["mathematical_status"]=="incomplete_or_failed" and next49["mathematical_acceptance"] is None
    assert next49["source_commit"]=="6a362ff6672ede2d78986fd14049f0999dd8f766" and str(next49["run_id"])=="52096968118" and str(next49["attempt"])=="1"
    assert next49["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"]}
    assert "acceptance.json" not in next49["readable_files"]
    next49_acceptances={name for name in next49["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next49_acceptances=={"acceptance-"+target["name"]+".json" for target in next49_targets}
    next49_stage_files={name for name in next49["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next49_stage_files==set(["compile-OneThreeSevenTerminalCounterexample.json","compile-OneThreeSevenTerminalCounterexample.log","compile-OneThreeTenTerminalCounterexamples.json","compile-OneThreeTenTerminalCounterexamples.log","compile-ThirdElevenTerminalCarry.json","compile-ThirdElevenTerminalCarry.log","compile-ThirdTwelveTerminalCarry.json","compile-ThirdTwelveTerminalCarry.log","compile-TwoSeventeenSmallIncoming.json","compile-TwoSeventeenSmallIncoming.log","imported-type-audit-OneThreeSevenTerminalCounterexample.json","imported-type-audit-OneThreeSevenTerminalCounterexample.log","imported-type-audit-OneThreeTenTerminalCounterexamples.json","imported-type-audit-OneThreeTenTerminalCounterexamples.log","imported-type-audit-ThirdElevenTerminalCarry.json","imported-type-audit-ThirdElevenTerminalCarry.log","imported-type-audit-ThirdTwelveTerminalCarry.json","imported-type-audit-ThirdTwelveTerminalCarry.log","official-replay-OneThreeSevenTerminalCounterexample.json","official-replay-OneThreeSevenTerminalCounterexample.log","official-replay-OneThreeTenTerminalCounterexamples.json","official-replay-OneThreeTenTerminalCounterexamples.log","official-replay-ThirdElevenTerminalCarry.json","official-replay-ThirdElevenTerminalCarry.log","official-replay-ThirdTwelveTerminalCarry.json","official-replay-ThirdTwelveTerminalCarry.log"])
    next49_failed_module="P196.Direct196Nongrowth.TwoSeventeenSmallIncoming"
    next49_unattempted_modules=["P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.TenSevenSixteenIncoming","P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory","P196.Direct196Nongrowth.FourteenThreeFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenABFourthActualHistory","P196.Direct196Nongrowth.ThreeTenFourthScalar","P196.Direct196Nongrowth.ThreeTenPrefixQueries","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenIncoming","P196.Direct196Nongrowth.ThreeTenFourthChain","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenRFourthActualHistory","P196.Direct196Nongrowth.SixThreeEightFourthScalar","P196.Direct196Nongrowth.SixThreeEightFourthPredecessor","P196.Direct196Nongrowth.SixThreeEightPrefixQueries","P196.Direct196Nongrowth.CanonicalNonEightHeadClock","P196.Direct196Nongrowth.SixThreeEightFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenWFourthActualHistory","P196.Direct196Nongrowth.SixEightPrefixQueries","P196.Direct196Nongrowth.SixEightFourEightIncoming","P196.Direct196Nongrowth.SixEightFourFourthPositive"]
    assert len(next49_unattempted_modules)==len(set(next49_unattempted_modules))==44
    assert not set(next49_unattempted_modules)&set(next49_names+[next49_failed_module])
    next49_failed_pins={"compile-TwoSeventeenSmallIncoming.json":{"blob_sha":"d8bf680ca2627d16d6865588380c13c96b1499d5","bytes":1120,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52096968118-1/compile-TwoSeventeenSmallIncoming.json","sha256":"01b4aab54e527d30482922843f4012b4146c4c77e386fad13e86206c1b217840","storage":"single_blob"},"compile-TwoSeventeenSmallIncoming.log":{"blob_sha":"83d13ab5b56c8111e52bd4cbc7d9395de0806f46","bytes":929,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52096968118-1/compile-TwoSeventeenSmallIncoming.log","sha256":"46036f153eea03ca7c5180f36a6d6f5405cd1e6182f6a0eb51aa72b8e0c851ac","storage":"single_blob"}}
    assert all(next49["readable_files"][name]==pin for name,pin in next49_failed_pins.items())
    next49_archive=next(row for row in DEPS["archives"] if row["id"]=="next49-original-partial-four")
    assert next49_archive["bytes"]==next49["archive"]["bytes"]==36309582
    assert next49_archive["sha256"]==next49["archive"]["sha256"]=="5537afb21d9df3c4571ded94e929ee0ff228060a060215aca4b0e3fa83a2c087"
    assert len(next49_archive["parts"])==len(next49["archive"]["parts"])==9
    for declared,published in zip(next49_archive["parts"],next49["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next49_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next49_pin["id"]
        assert raw["source_commit"]==next49["source_commit"] and str(raw["run_id"])=="52096968118" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="c7b07e11e19e7108b2996d313d314eb89ecde5ba" and str(raw["original_origin"]["job_id"])=="161088761823"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52096968118-1/PUBLICATION.json","blob":"9bec7f2ca7f5274988edecf505dccd0947a6a84e","bytes":30497,"sha256":"720cc6e7abdd60e54eb87895ad6a5d5f030fa90842b8bc0d028cad3341472113"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next49_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next49["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next63r2_targets=[{"name":"TwoSeventeenSmallIncoming","module":"P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","endpoints":["Direct196Nongrowth.TwoSeventeenSmallIncoming.two_seventeen_small_incoming_cover","Direct196Nongrowth.TwoSeventeenSmallIncoming.late_two_seventeen_small_incoming","Direct196Nongrowth.TwoSeventeenSmallIncoming.actual_two_seventeen_small_history"],"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual"],"source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c196-TwoSeventeenSmallIncoming-unused-private-binders-R2.lean.txt","blob":"990f7c341b592ce83bb3c2d7db018ae7854d28ec","bytes":10450,"sha256":"e8ce200c9ef83dd445c745b36287e1ce500f6f49721070c25dcd00843c6ce22b"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c170-TwoSeventeenSmallIncoming-full7-8-8.lean.txt","blob":"fdf0a5b65e549e654565fbd64069fc24430c4caa","bytes":1671,"sha256":"09448fe1e9eb446ed971d76f5fff5872c60622e7f4691020ed5f0810ba88e627"},"object":{"bytes":700384,"sha256":"63bfa884960bfeac5e9fea957d97ab049ce59bd98d25cc0d8a320443afcfafe1"}},{"name":"OneEightTenElevenIncoming","module":"P196.Direct196Nongrowth.OneEightTenElevenIncoming","endpoints":["Direct196Nongrowth.OneEightTenElevenIncoming.one_eight_ten_eleven_incoming_cover","Direct196Nongrowth.OneEightTenElevenIncoming.late_one_eight_ten_eleven_incoming","Direct196Nongrowth.OneEightTenElevenIncoming.actual_one_eight_ten_eleven_history"],"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent104P620Witness.PalindromeBridge"],"source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c175-OneEightTenElevenIncoming-original-import-R1.lean.txt","blob":"bc58f8adf784776c4d0b9015dccaa3dc9326a1c2","bytes":11771,"sha256":"a5edb6c5c696c7461aff76d53be00c0aa45d4789d3ba0fa5ccf83885546c0761"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c171-OneEightTenElevenIncoming-full7-8-8.lean.txt","blob":"26bfc47ce47b42cb06f79947fab3736713436076","bytes":1760,"sha256":"8f53291a3689c73766bd39943c1c5e6b1a815df48fac8fed90d9d4c62901003e"},"object":{"bytes":1497248,"sha256":"b5b611a5fcb8290b2ad595cb4cb32c239a2e1bc33abd1d5cf9ec52091b437ed2"}}]
    assert [target["module"] for target in next63r2_targets]==next63r2_names
    assert len(next63r2_targets)==2 and sum(len(target["endpoints"]) for target in next63r2_targets)==6
    next63r2_pin=DEPS["raw_intakes"][10]
    assert next63r2_pin["id"]=="next63-r2-original-partial-two"
    assert {key:next63r2_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52109749850-1/PUBLICATION.json","blob":"eec3bb2ff72f13676322446b8f228bb540f3cb47","bytes":24579,"sha256":"66d0dd8cf95de9686c53c35d8b31c9ba23501863e66fdf4c5f1d1b16139523db"}
    assert next63r2_pin["path"] in files and all(files[next63r2_pin["path"]][key]==next63r2_pin[key] for key in ["blob","bytes","sha256"])
    next63r2_data=(ROOT/relative(next63r2_pin["path"])).read_bytes();match(next63r2_data,next63r2_pin,"original next63R2 partial2 publication")
    next63r2=json.loads(next63r2_data)
    assert next63r2["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next63r2["mathematical_status"]=="incomplete_or_failed" and next63r2["mathematical_acceptance"] is None
    assert next63r2["source_commit"]=="c1042be4c2b983ddb0574f7bb79595c80254997e" and str(next63r2["run_id"])=="52109749850" and str(next63r2["attempt"])=="1"
    assert next63r2["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"]}
    assert "acceptance.json" not in next63r2["readable_files"]
    next63r2_acceptances={name for name in next63r2["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next63r2_acceptances=={"acceptance-"+target["name"]+".json" for target in next63r2_targets}
    next63r2_stage_files={name for name in next63r2["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next63r2_stage_files==set(["compile-OneEightTenElevenIncoming.json","compile-OneEightTenElevenIncoming.log","compile-TenSevenSixteenIncoming.json","compile-TenSevenSixteenIncoming.log","compile-TwoSeventeenSmallIncoming.json","compile-TwoSeventeenSmallIncoming.log","imported-type-audit-OneEightTenElevenIncoming.json","imported-type-audit-OneEightTenElevenIncoming.log","imported-type-audit-TwoSeventeenSmallIncoming.json","imported-type-audit-TwoSeventeenSmallIncoming.log","official-replay-OneEightTenElevenIncoming.json","official-replay-OneEightTenElevenIncoming.log","official-replay-TwoSeventeenSmallIncoming.json","official-replay-TwoSeventeenSmallIncoming.log"])
    next63r2_failed_module="P196.Direct196Nongrowth.TenSevenSixteenIncoming"
    next63r2_unattempted_modules=["P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory","P196.Direct196Nongrowth.FourteenThreeFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenABFourthActualHistory","P196.Direct196Nongrowth.ThreeTenFourthScalar","P196.Direct196Nongrowth.ThreeTenPrefixQueries","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenIncoming","P196.Direct196Nongrowth.ThreeTenFourthChain","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenRFourthActualHistory","P196.Direct196Nongrowth.SixThreeEightFourthScalar","P196.Direct196Nongrowth.SixThreeEightFourthPredecessor","P196.Direct196Nongrowth.SixThreeEightPrefixQueries","P196.Direct196Nongrowth.CanonicalNonEightHeadClock","P196.Direct196Nongrowth.SixThreeEightFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenWFourthActualHistory","P196.Direct196Nongrowth.SixEightPrefixQueries","P196.Direct196Nongrowth.SixEightFourEightIncoming","P196.Direct196Nongrowth.SixEightFourFourthPositive","P196.Direct196Nongrowth.FifteenSourcePrefixQueries","P196.Direct196Nongrowth.FifteenTwoElevenIncoming","P196.Direct196Nongrowth.SixEightFourEightActualHistory","P196.Direct196Nongrowth.SixEightEightFourthPorts","P196.Direct196Nongrowth.SixEightEightFourthWidth","P196.Direct196Nongrowth.FifteenTwoElevenFourthPorts","P196.Direct196Nongrowth.FifteenTwoElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenUFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSevenFourthActualHistory","P196.Direct196Nongrowth.CanonicalThreePrefixClock","P196.Direct196Nongrowth.SevenElevenFifteenSourcePrefixQueries","P196.Direct196Nongrowth.SevenElevenFifteenIncoming","P196.Direct196Nongrowth.SixteenSourcePrefixQueries","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenIncoming","P196.Direct196Nongrowth.EightSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightIncoming","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenActualHistory","P196.Direct196Nongrowth.SevenElevenFifteenActualHistory"]
    assert len(next63r2_unattempted_modules)==len(set(next63r2_unattempted_modules))==60
    assert not set(next63r2_unattempted_modules)&set(next63r2_names+[next63r2_failed_module])
    next63r2_failed_pins={"compile-TenSevenSixteenIncoming.json":{"blob_sha":"9e6488455a47bff549ed6e2ea1f0ccc3b99a093e","bytes":1117,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52109749850-1/compile-TenSevenSixteenIncoming.json","sha256":"f953cd796ff36759c980cec659a783a9906351c76e14232fb73523d7f4f008e7","storage":"single_blob"},"compile-TenSevenSixteenIncoming.log":{"blob_sha":"fd761de5d551d68fe6214eb10a20bb6ccdf84d9d","bytes":1146,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52109749850-1/compile-TenSevenSixteenIncoming.log","sha256":"0ab809d5fdafdb9fa2ddd64c602025723ab0196991e8ba4ea4d9c10a3d2e7cdf","storage":"single_blob"}}
    assert all(next63r2["readable_files"][name]==pin for name,pin in next63r2_failed_pins.items())
    next63r2_archive=next(row for row in DEPS["archives"] if row["id"]=="next63-r2-original-partial-two")
    assert next63r2_archive["bytes"]==next63r2["archive"]["bytes"]==37168687
    assert next63r2_archive["sha256"]==next63r2["archive"]["sha256"]=="f559832c01c38c3e1abd2c0894d0750150bdba5beaa9d0cc65f5f094c84d91a4"
    assert len(next63r2_archive["parts"])==len(next63r2["archive"]["parts"])==9
    for declared,published in zip(next63r2_archive["parts"],next63r2["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next63r2_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next63r2_pin["id"]
        assert raw["source_commit"]==next63r2["source_commit"] and str(raw["run_id"])=="52109749850" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="43e7edafcd88b0db50c40b4c87eb9385199165eb" and str(raw["original_origin"]["job_id"])=="161129743052"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52109749850-1/PUBLICATION.json","blob":"eec3bb2ff72f13676322446b8f228bb540f3cb47","bytes":24579,"sha256":"66d0dd8cf95de9686c53c35d8b31c9ba23501863e66fdf4c5f1d1b16139523db"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next63r2_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next63r2["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next74r1_targets=[{"name":"OneZeroElevenTwoIncoming","module":"P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","endpoints":["Direct196Nongrowth.OneZeroElevenTwoIncoming.one_zero_eleven_two_incoming_cover"],"imports":["P196.Foundations.LychrelDigitSums"],"source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c203-OneZeroElevenTwoIncoming-fourth-bit-R1.lean.txt","blob":"6612804c496a451b0ec048f9ccf4b8526216adbe","bytes":8869,"sha256":"e7b189891ba71757af2ff58542233c8484e16369eed41f02158c436e182cb7e0"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c200-OneZeroElevenTwoIncoming-full8.lean.txt","blob":"07f2f97eee1b39c7cee4a851e969718b67bfa927","bytes":700,"sha256":"7bd0819738381476369245619dcbe30664c6ec37632c8866c5281baab0b649cc"},"object":{"bytes":722048,"sha256":"81c62a0b3b8293e6d9f0f9923af5651d579845c21f8277fd78626b74bfc5f340"}},{"name":"TwoOneTwoSixIncoming","module":"P196.Direct196Nongrowth.TwoOneTwoSixIncoming","endpoints":["Direct196Nongrowth.TwoOneTwoSixIncoming.two_one_two_six_incoming_cover"],"imports":["P196.Foundations.LychrelDigitSums"],"source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c198-TwoOneTwoSixIncoming.lean.txt","blob":"8f19016830f985f135c207afb1cc8f771edd9976","bytes":9224,"sha256":"1aefa8f25fc7dcdf2b19ee05ad58487508a8b604e46f7c6d5bfeadad5338cc8a"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c198-TwoOneTwoSixIncoming-full8.lean.txt","blob":"4dbd818a51c1f08e086f1cce42d2782a84b97006","bytes":691,"sha256":"4c7e06ed5a64a82c795baaf30436c1c888febf06f16b6571315812aef65b119f"},"object":{"bytes":761344,"sha256":"4cd922c5d3ab864ee198b83dbf5497c181b87a5033f907b0b29a8e027c340363"}}]
    assert [target["module"] for target in next74r1_targets]==next74r1_names
    assert len(next74r1_targets)==2 and sum(len(target["endpoints"]) for target in next74r1_targets)==2
    next74r1_pin=DEPS["raw_intakes"][11]
    assert next74r1_pin["id"]=="next74-r1-original-partial-two"
    assert {key:next74r1_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52124269509-1/PUBLICATION.json","blob":"fb9e016e23e051d1d38f7ab6c9e2cfec4c3d30d8","bytes":24872,"sha256":"41c96cc1dba0676bedbb946fb1c149ad980407ce0dbbe19fa8a12aab5aaa8611"}
    assert next74r1_pin["path"] in files and all(files[next74r1_pin["path"]][key]==next74r1_pin[key] for key in ["blob","bytes","sha256"])
    next74r1_data=(ROOT/relative(next74r1_pin["path"])).read_bytes();match(next74r1_data,next74r1_pin,"original next74R1 partial2 publication")
    next74r1=json.loads(next74r1_data)
    assert next74r1["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next74r1["mathematical_status"]=="incomplete_or_failed" and next74r1["mathematical_acceptance"] is None
    assert next74r1["source_commit"]=="4ca87acb18326a9dd9bb01b9e36c1462fb86f886" and str(next74r1["run_id"])=="52124269509" and str(next74r1["attempt"])=="1"
    assert next74r1["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"]}
    assert "acceptance.json" not in next74r1["readable_files"]
    next74r1_acceptances={name for name in next74r1["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next74r1_acceptances=={"acceptance-"+target["name"]+".json" for target in next74r1_targets}
    next74r1_stage_files={name for name in next74r1["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next74r1_stage_files==set(["compile-OneZeroElevenTwoIncoming.json","compile-OneZeroElevenTwoIncoming.log","compile-TenSevenSixteenIncoming.json","compile-TenSevenSixteenIncoming.log","compile-TwoOneTwoSixIncoming.json","compile-TwoOneTwoSixIncoming.log","imported-type-audit-OneZeroElevenTwoIncoming.json","imported-type-audit-OneZeroElevenTwoIncoming.log","imported-type-audit-TwoOneTwoSixIncoming.json","imported-type-audit-TwoOneTwoSixIncoming.log","official-replay-OneZeroElevenTwoIncoming.json","official-replay-OneZeroElevenTwoIncoming.log","official-replay-TwoOneTwoSixIncoming.json","official-replay-TwoOneTwoSixIncoming.log"])
    next74r1_failed_module="P196.Direct196Nongrowth.TenSevenSixteenIncoming"
    next74r1_unattempted_modules=["P196.Direct196Nongrowth.FiveEightSixIncoming","P196.Direct196Nongrowth.FourteenThreeIncoming","P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory","P196.Direct196Nongrowth.FourteenThreeFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenABFourthActualHistory","P196.Direct196Nongrowth.ThreeTenFourthScalar","P196.Direct196Nongrowth.ThreeTenPrefixQueries","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenIncoming","P196.Direct196Nongrowth.ThreeTenFourthChain","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenRFourthActualHistory","P196.Direct196Nongrowth.SixThreeEightFourthScalar","P196.Direct196Nongrowth.SixThreeEightFourthPredecessor","P196.Direct196Nongrowth.SixThreeEightPrefixQueries","P196.Direct196Nongrowth.CanonicalNonEightHeadClock","P196.Direct196Nongrowth.SixThreeEightFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenWFourthActualHistory","P196.Direct196Nongrowth.SixEightPrefixQueries","P196.Direct196Nongrowth.SixEightFourEightIncoming","P196.Direct196Nongrowth.SixEightFourFourthPositive","P196.Direct196Nongrowth.FifteenSourcePrefixQueries","P196.Direct196Nongrowth.FifteenTwoElevenIncoming","P196.Direct196Nongrowth.SixEightFourEightActualHistory","P196.Direct196Nongrowth.SixEightEightFourthPorts","P196.Direct196Nongrowth.SixEightEightFourthWidth","P196.Direct196Nongrowth.FifteenTwoElevenFourthPorts","P196.Direct196Nongrowth.FifteenTwoElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenUFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSevenFourthActualHistory","P196.Direct196Nongrowth.CanonicalThreePrefixClock","P196.Direct196Nongrowth.SevenElevenFifteenSourcePrefixQueries","P196.Direct196Nongrowth.SevenElevenFifteenIncoming","P196.Direct196Nongrowth.SixteenSourcePrefixQueries","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenIncoming","P196.Direct196Nongrowth.EightSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightIncoming","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenActualHistory","P196.Direct196Nongrowth.SevenElevenFifteenActualHistory","P196.Direct196Nongrowth.FourThreeTwoFourIncoming","P196.Direct196Nongrowth.FourSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightActualHistory","P196.Direct196Nongrowth.SixteenEightNineFourthObstruction","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSixteenFourthActualHistory","P196.Direct196Nongrowth.SixteenEightFourTwoFourthPorts","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenEightFourTwoFourthActualHistory","P196.Direct196Nongrowth.TwoOneTwoSixActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenOneZeroFourthActualHistory","P196.Direct196Nongrowth.OneZeroElevenTwoActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenTenNineFourthActualHistory"]
    assert len(next74r1_unattempted_modules)==len(set(next74r1_unattempted_modules))==71
    assert not set(next74r1_unattempted_modules)&set(next74r1_names+[next74r1_failed_module])
    next74r1_failed_pins={"compile-TenSevenSixteenIncoming.json":{"blob_sha":"11c2db860f9bebbfcc1dc10ed523461dc67fb88a","bytes":1115,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52124269509-1/compile-TenSevenSixteenIncoming.json","sha256":"2fd183556e7334b98df5489f893cb90078762a99b9d0f78946adcc6f51cd8928","storage":"single_blob"},"compile-TenSevenSixteenIncoming.log":{"blob_sha":"e6dd598f7d01b39753001e9d36326bb8dd08172c","bytes":226,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52124269509-1/compile-TenSevenSixteenIncoming.log","sha256":"7e923168695d1ddffcfd2bf498c7508b686b3f3dcd15cb267e88ff5e2b9e524e","storage":"single_blob"}}
    assert all(next74r1["readable_files"][name]==pin for name,pin in next74r1_failed_pins.items())
    next74r1_archive=next(row for row in DEPS["archives"] if row["id"]=="next74-r1-original-partial-two")
    assert next74r1_archive["bytes"]==next74r1["archive"]["bytes"]==37856292
    assert next74r1_archive["sha256"]==next74r1["archive"]["sha256"]=="e0eac11470d01e71f637af4b399eda8ef6c41a88e3b18582abaa56d4c6c3aa8f"
    assert len(next74r1_archive["parts"])==len(next74r1["archive"]["parts"])==10
    for declared,published in zip(next74r1_archive["parts"],next74r1["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next74r1_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next74r1_pin["id"]
        assert raw["source_commit"]==next74r1["source_commit"] and str(raw["run_id"])=="52124269509" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="016d1f74a014c2bf4f4c293df196d9c4b7e10797" and str(raw["original_origin"]["job_id"])=="161176054146"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52124269509-1/PUBLICATION.json","blob":"fb9e016e23e051d1d38f7ab6c9e2cfec4c3d30d8","bytes":24872,"sha256":"41c96cc1dba0676bedbb946fb1c149ad980407ce0dbbe19fa8a12aab5aaa8611"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next74r1_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next74r1["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next72_targets=[{"module":"P196.Direct196Nongrowth.TenSevenSixteenIncoming","name":"TenSevenSixteenIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c204-TenSevenSixteenIncoming-unused-private-binder-R2.lean.txt","blob":"b534f8cd0a14f243b5355c9dbe5da3d45eaaf254","bytes":15428,"sha256":"9332602ce5179effa1dc14fe1a9a267dffffc8fc9c4a90e4ffaecb904172a718"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c172-TenSevenSixteenIncoming-full7-8-8.lean.txt","blob":"0e6ab5ec5427b66b08e5afa4aea997d3354f2585","bytes":1822,"sha256":"e497b146986e1c14c8ef13d0c03819c5fa86c6be458bbb978d5e0d939f602905"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual"],"endpoints":["Direct196Nongrowth.TenSevenSixteenIncoming.ten_seven_sixteen_incoming_cover","Direct196Nongrowth.TenSevenSixteenIncoming.late_ten_seven_sixteen_incoming","Direct196Nongrowth.TenSevenSixteenIncoming.actual_ten_seven_sixteen_history"],"object":{"archive_id":"next72-original-partial-five","member":"target-work/objects/P196/Direct196Nongrowth/TenSevenSixteenIncoming.olean","bytes":1321848,"sha256":"332a02bc844649a3e3afb1b2ee3fa004ac8376b8af4b33c43bab14ddc7e01f0f"}},{"module":"P196.Direct196Nongrowth.FiveEightSixIncoming","name":"FiveEightSixIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c175-FiveEightSixIncoming-original-import-R1.lean.txt","blob":"c927e474ef364f81a4304b961042b70dc41d7c6d","bytes":11786,"sha256":"521b9cf5b95cdb02ccfd1511033176e77dd789085e1f2ee368bd5b7aa7f55cfa"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c172-FiveEightSixIncoming-full7-8-8.lean.txt","blob":"24a4853c6a966e1ad36616d0309cfa8b3870a299","bytes":1567,"sha256":"ac64178f88c5f92bd82e67763e83e6f80c693b09d8b733f0d79e3640ebbcf68a"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent104P620Witness.PalindromeBridge"],"endpoints":["Direct196Nongrowth.FiveEightSixIncoming.five_eight_six_incoming_cover","Direct196Nongrowth.FiveEightSixIncoming.late_five_eight_six_incoming","Direct196Nongrowth.FiveEightSixIncoming.actual_five_eight_six_history"],"object":{"archive_id":"next72-original-partial-five","member":"target-work/objects/P196/Direct196Nongrowth/FiveEightSixIncoming.olean","bytes":1615984,"sha256":"a658a35faf67decc87fdd28a3981346be0f9df86b70b640b2b7a9809df7dc9a4"}},{"module":"P196.Direct196Nongrowth.FourteenThreeIncoming","name":"FourteenThreeIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c173-FourteenThreeIncoming-original-import-R1.lean.txt","blob":"35f8e072ddf6bb366b6ee946a3834b2ef3e7a75b","bytes":8751,"sha256":"59e99e7f88936e133d90d22f1a0d19fdd46163fe465d19d74779f7ad5d8939cc"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c173-FourteenThreeIncoming-full7-8-8.lean.txt","blob":"a7d7f74d7ca4f872bfdd53e98354cb350fae05bc","bytes":1723,"sha256":"862019b1fa240e2df8f4cec76844db36d353e220220f2cd8cf7da5ce18058ae5"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent104P620Witness.PalindromeBridge"],"endpoints":["Direct196Nongrowth.FourteenThreeIncoming.fourteen_three_incoming_cover","Direct196Nongrowth.FourteenThreeIncoming.late_fourteen_three_incoming","Direct196Nongrowth.FourteenThreeIncoming.actual_fourteen_three_history"],"object":{"archive_id":"next72-original-partial-five","member":"target-work/objects/P196/Direct196Nongrowth/FourteenThreeIncoming.olean","bytes":968152,"sha256":"a36779a3c1736893674495dd249dada755f7c8c79400dda1a139e6c4acf152e8"}},{"module":"P196.Direct196Nongrowth.SevenOneElevenSixteenIncoming","name":"SevenOneElevenSixteenIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c175-SevenOneElevenSixteenIncoming.lean.txt","blob":"af3d2ca8a5b7a0d1a5ea2b55b031e7d8d9dc97fc","bytes":9298,"sha256":"114e5157205c4cb8715289c1d38e05954dfcd3ada44ebb3ab245d563cea5cfdc"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c175-SevenOneElevenSixteenIncoming-full7-8-8.lean.txt","blob":"acbd4ec893adbfcd16deaa083a1e966252945f3b","bytes":1871,"sha256":"c8670079a914d8868249b55d45ecd07b66d429d2a712e1dd93eda31556ca10bc"},"imports":["P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent104P620Witness.PalindromeBridge"],"endpoints":["Direct196Nongrowth.SevenOneElevenSixteenIncoming.seven_one_eleven_sixteen_incoming_cover","Direct196Nongrowth.SevenOneElevenSixteenIncoming.late_seven_one_eleven_sixteen_incoming","Direct196Nongrowth.SevenOneElevenSixteenIncoming.actual_seven_one_eleven_sixteen_history"],"object":{"archive_id":"next72-original-partial-five","member":"target-work/objects/P196/Direct196Nongrowth/SevenOneElevenSixteenIncoming.olean","bytes":1143960,"sha256":"b9c4663bd910825cd823d9759f895ee2a0f7992edb6ea6b61afbb415a90aadd8"}},{"module":"P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","name":"FiveSixTwoSeventeenActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c182-FiveSixTwoSeventeenActualHistory-private-explicit-six-cases-R1.lean.txt","blob":"012774eb460e08270afa4d263b430a4dea73fca8","bytes":10366,"sha256":"b062506f363b5e41311e42b7a110109ad077ec989ab479cf18d6609f5857241a"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c170-FiveSixTwoSeventeenActualHistory-full5-8.lean.txt","blob":"8d749e852e1e3ff61a22f7336896f9bee1e2d303","bytes":1061,"sha256":"e66f3bdf7736d22a1099c7c0581c2072e9bf8178df1f8c02388eb330d75c2c57"},"imports":["P196.Direct196Nongrowth.FiveSixTwoElevenActualHistory","P196.Direct196Nongrowth.FiveFourteenIncoming"],"endpoints":["Direct196Nongrowth.FiveSixTwoSeventeenActualHistory.actual_two_eleven_seventeen_history","Direct196Nongrowth.FiveSixTwoSeventeenActualHistory.strong_four_five_six_two_seventeen_history"],"object":{"archive_id":"next72-original-partial-five","member":"target-work/objects/P196/Direct196Nongrowth/FiveSixTwoSeventeenActualHistory.olean","bytes":736136,"sha256":"e94887cfc357454da5550383282e65b8a413963fac2f9e4e27a6d0dfb6d9d96a"}}]
    assert [target["module"] for target in next72_targets]==next72_names
    assert len(next72_targets)==5 and sum(len(target["endpoints"]) for target in next72_targets)==14
    next72_pin=DEPS["raw_intakes"][12]
    assert next72_pin["id"]=="next72-original-partial-five"
    assert {key:next72_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52131212711-1/PUBLICATION.json","blob":"a191757693eaecab7d31ba729bb0331bda40a4bd","bytes":33500,"sha256":"04b31a49b76ba499462f612169482fb7e448f78b00ac5cb546959610d2c7c5b9"}
    assert next72_pin["path"] in files and all(files[next72_pin["path"]][key]==next72_pin[key] for key in ["blob","bytes","sha256"])
    next72_data=(ROOT/relative(next72_pin["path"])).read_bytes();match(next72_data,next72_pin,"original next72 partial5 publication")
    next72=json.loads(next72_data)
    assert next72["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next72["mathematical_status"]=="incomplete_or_failed" and next72["mathematical_acceptance"] is None
    assert next72["source_commit"]=="fb5f30810c10dafb6cb737ffce98d2580a8dbb58" and str(next72["run_id"])=="52131212711" and str(next72["attempt"])=="1"
    assert next72["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"],next74r1["source_commit"]}
    assert "acceptance.json" not in next72["readable_files"]
    next72_acceptances={name for name in next72["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next72_acceptances=={"acceptance-"+target["name"]+".json" for target in next72_targets}
    next72_stage_files={name for name in next72["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next72_stage_files==set(["compile-FiveEightSixIncoming.json","compile-FiveEightSixIncoming.log","compile-FiveSixTwoOneEightActualHistory.json","compile-FiveSixTwoOneEightActualHistory.log","compile-FiveSixTwoSeventeenActualHistory.json","compile-FiveSixTwoSeventeenActualHistory.log","compile-FourteenThreeIncoming.json","compile-FourteenThreeIncoming.log","compile-SevenOneElevenSixteenIncoming.json","compile-SevenOneElevenSixteenIncoming.log","compile-TenSevenSixteenIncoming.json","compile-TenSevenSixteenIncoming.log","imported-type-audit-FiveEightSixIncoming.json","imported-type-audit-FiveEightSixIncoming.log","imported-type-audit-FiveSixTwoSeventeenActualHistory.json","imported-type-audit-FiveSixTwoSeventeenActualHistory.log","imported-type-audit-FourteenThreeIncoming.json","imported-type-audit-FourteenThreeIncoming.log","imported-type-audit-SevenOneElevenSixteenIncoming.json","imported-type-audit-SevenOneElevenSixteenIncoming.log","imported-type-audit-TenSevenSixteenIncoming.json","imported-type-audit-TenSevenSixteenIncoming.log","official-replay-FiveEightSixIncoming.json","official-replay-FiveEightSixIncoming.log","official-replay-FiveSixTwoSeventeenActualHistory.json","official-replay-FiveSixTwoSeventeenActualHistory.log","official-replay-FourteenThreeIncoming.json","official-replay-FourteenThreeIncoming.log","official-replay-SevenOneElevenSixteenIncoming.json","official-replay-SevenOneElevenSixteenIncoming.log","official-replay-TenSevenSixteenIncoming.json","official-replay-TenSevenSixteenIncoming.log"])
    next72_failed_module="P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory"
    next72_unattempted_modules=["P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory","P196.Direct196Nongrowth.FourteenThreeFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenABFourthActualHistory","P196.Direct196Nongrowth.ThreeTenFourthScalar","P196.Direct196Nongrowth.ThreeTenPrefixQueries","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenIncoming","P196.Direct196Nongrowth.ThreeTenFourthChain","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenRFourthActualHistory","P196.Direct196Nongrowth.SixThreeEightFourthScalar","P196.Direct196Nongrowth.SixThreeEightFourthPredecessor","P196.Direct196Nongrowth.SixThreeEightPrefixQueries","P196.Direct196Nongrowth.CanonicalNonEightHeadClock","P196.Direct196Nongrowth.SixThreeEightFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenWFourthActualHistory","P196.Direct196Nongrowth.SixEightPrefixQueries","P196.Direct196Nongrowth.SixEightFourEightIncoming","P196.Direct196Nongrowth.SixEightFourFourthPositive","P196.Direct196Nongrowth.FifteenSourcePrefixQueries","P196.Direct196Nongrowth.FifteenTwoElevenIncoming","P196.Direct196Nongrowth.SixEightFourEightActualHistory","P196.Direct196Nongrowth.SixEightEightFourthPorts","P196.Direct196Nongrowth.SixEightEightFourthWidth","P196.Direct196Nongrowth.FifteenTwoElevenFourthPorts","P196.Direct196Nongrowth.FifteenTwoElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenUFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSevenFourthActualHistory","P196.Direct196Nongrowth.CanonicalThreePrefixClock","P196.Direct196Nongrowth.SevenElevenFifteenSourcePrefixQueries","P196.Direct196Nongrowth.SevenElevenFifteenIncoming","P196.Direct196Nongrowth.SixteenSourcePrefixQueries","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenIncoming","P196.Direct196Nongrowth.EightSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightIncoming","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenActualHistory","P196.Direct196Nongrowth.SevenElevenFifteenActualHistory","P196.Direct196Nongrowth.FourThreeTwoFourIncoming","P196.Direct196Nongrowth.FourSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightActualHistory","P196.Direct196Nongrowth.SixteenEightNineFourthObstruction","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSixteenFourthActualHistory","P196.Direct196Nongrowth.SixteenEightFourTwoFourthPorts","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenEightFourTwoFourthActualHistory","P196.Direct196Nongrowth.TwoOneTwoSixActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenOneZeroFourthActualHistory","P196.Direct196Nongrowth.OneZeroElevenTwoActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenTenNineFourthActualHistory"]
    assert len(next72_unattempted_modules)==len(set(next72_unattempted_modules))==66
    assert not set(next72_unattempted_modules)&set(next72_names+[next72_failed_module])
    next72_failed_pins={"compile-FiveSixTwoOneEightActualHistory.json":{"blob_sha":"433ad6250baeca87d76a2a7f55985d2782277678","bytes":1126,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52131212711-1/compile-FiveSixTwoOneEightActualHistory.json","sha256":"f7b74a203764fb1eb1d57574a5f1f5d66f21944ba843acd29fada407b75403a0","storage":"single_blob"},"compile-FiveSixTwoOneEightActualHistory.log":{"blob_sha":"9a2841e07c62389c65e1dc375a2ed66b67fa57fe","bytes":553,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52131212711-1/compile-FiveSixTwoOneEightActualHistory.log","sha256":"4ee4f726bbb797b69d84b0ceb0da12e18c1a12717fff81d5c76add66b12040a9","storage":"single_blob"}}
    assert all(next72["readable_files"][name]==pin for name,pin in next72_failed_pins.items())
    next72_archive=next(row for row in DEPS["archives"] if row["id"]=="next72-original-partial-five")
    assert next72_archive["bytes"]==next72["archive"]["bytes"]==39853165
    assert next72_archive["sha256"]==next72["archive"]["sha256"]=="a0dfa123f7dc7245c97e5e4938b5a66325d3921e18a26988563bafcc382ef67b"
    assert len(next72_archive["parts"])==len(next72["archive"]["parts"])==10
    for declared,published in zip(next72_archive["parts"],next72["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next72_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next72_pin["id"]
        assert raw["source_commit"]==next72["source_commit"] and str(raw["run_id"])=="52131212711" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="732fe37540a6933e4cdaa01c93cb65ddce66cbc4" and str(raw["original_origin"]["job_id"])=="161198280289"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52131212711-1/PUBLICATION.json","blob":"a191757693eaecab7d31ba729bb0331bda40a4bd","bytes":33500,"sha256":"04b31a49b76ba499462f612169482fb7e448f78b00ac5cb546959610d2c7c5b9"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next72_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next72["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    next67_targets=[{"module":"P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","name":"FiveSixTwoOneEightActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c208-FiveSixTwoOneEightActualHistory-explicit-row-cases-R1.lean.txt","blob":"c06100aef12374d2dc1b62af304c55d09619c7c6","bytes":10654,"sha256":"e109cc73dcd8e7199d4b5f808cb53d9ea4b9d11231422232150abd62a27be850"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c170-FiveSixTwoOneEightActualHistory-full5-8.lean.txt","bytes":1006,"sha256":"79791960cda5805e5c0ee76c7df292af857d9afff4279aaacd3601d9ae2c28e5","blob":"2efbe2942d5a39b05f662f444ed4bd1607340c25"},"imports":["P196.Direct196Nongrowth.FiveSixTwoSeventeenActualHistory","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming"],"endpoints":["Direct196Nongrowth.FiveSixTwoOneEightActualHistory.actual_two_eleven_seventeen_one_history","Direct196Nongrowth.FiveSixTwoOneEightActualHistory.strong_four_five_six_two_one_eight_history"],"verification_scope":"TARGET_ONLY","object":{"archive_id":"next67-original-partial-one","member":"target-work/objects/P196/Direct196Nongrowth/FiveSixTwoOneEightActualHistory.olean","bytes":733256,"sha256":"c3d34ec5436b43c1511b37acde541943258523e5251be7355818f5a86d34f6b3"}}]
    assert [target["module"] for target in next67_targets]==next67_names
    assert len(next67_targets)==1 and sum(len(target["endpoints"]) for target in next67_targets)==2
    next67_pin=DEPS["raw_intakes"][13]
    assert next67_pin["id"]=="next67-original-partial-one"
    assert {key:next67_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52141194003-1/PUBLICATION.json","blob":"bd204484ddd082448e003cb5b611dd8cae89da76","bytes":22228,"sha256":"9773017af15523ad5e3f13e5c6bf5de3475c072bf78a71137d61856753141a79"}
    assert next67_pin["path"] in files and all(files[next67_pin["path"]][key]==next67_pin[key] for key in ["blob","bytes","sha256"])
    next67_data=(ROOT/relative(next67_pin["path"])).read_bytes();match(next67_data,next67_pin,"original next67 partial1 publication")
    next67=json.loads(next67_data)
    assert next67["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert next67["mathematical_status"]=="incomplete_or_failed" and next67["mathematical_acceptance"] is None
    assert next67["source_commit"]=="79aa74bc3553114b89763ed12b68362b66ad8173" and str(next67["run_id"])=="52141194003" and str(next67["attempt"])=="1"
    assert next67["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"],next74r1["source_commit"],next72["source_commit"]}
    assert "acceptance.json" not in next67["readable_files"]
    next67_acceptances={name for name in next67["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert next67_acceptances=={"acceptance-"+target["name"]+".json" for target in next67_targets}
    next67_stage_files={name for name in next67["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert next67_stage_files==set(["compile-FiveSixTwoOneEightActualHistory.json","compile-FiveSixTwoOneEightActualHistory.log","compile-FiveSixTwoOneTenActualHistory.json","compile-FiveSixTwoOneTenActualHistory.log","imported-type-audit-FiveSixTwoOneEightActualHistory.json","imported-type-audit-FiveSixTwoOneEightActualHistory.log","official-replay-FiveSixTwoOneEightActualHistory.json","official-replay-FiveSixTwoOneEightActualHistory.log"])
    next67_failed_module="P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory"
    next67_unattempted_modules=["P196.Direct196Nongrowth.FiveSixTwoOneTenSevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFiveActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneFourteenThreeActualHistory","P196.Direct196Nongrowth.OneTenFourthColumn","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdSafeActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdCarryActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdTwelveActualHistory","P196.Direct196Nongrowth.OneThreeEightProductFourthUpper","P196.Direct196Nongrowth.ElevenZeroHighFourthScalar","P196.Direct196Nongrowth.ThirdElevenFourthTerminalCarry","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthActualHistory","P196.Direct196Nongrowth.OneTenElevenFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenFourthChainActualHistory","P196.Direct196Nongrowth.TenSevenFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenYFourthActualHistory","P196.Direct196Nongrowth.FiveEightSixFourthPredecessor","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenZFourthActualHistory","P196.Direct196Nongrowth.FourteenThreeFourthChain","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenABFourthActualHistory","P196.Direct196Nongrowth.ThreeTenFourthScalar","P196.Direct196Nongrowth.ThreeTenPrefixQueries","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenIncoming","P196.Direct196Nongrowth.ThreeTenFourthChain","P196.Direct196Nongrowth.ThreeTenFifteenSeventeenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenRFourthActualHistory","P196.Direct196Nongrowth.SixThreeEightFourthScalar","P196.Direct196Nongrowth.SixThreeEightFourthPredecessor","P196.Direct196Nongrowth.SixThreeEightPrefixQueries","P196.Direct196Nongrowth.CanonicalNonEightHeadClock","P196.Direct196Nongrowth.SixThreeEightFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenWFourthActualHistory","P196.Direct196Nongrowth.SixEightPrefixQueries","P196.Direct196Nongrowth.SixEightFourEightIncoming","P196.Direct196Nongrowth.SixEightFourFourthPositive","P196.Direct196Nongrowth.FifteenSourcePrefixQueries","P196.Direct196Nongrowth.FifteenTwoElevenIncoming","P196.Direct196Nongrowth.SixEightFourEightActualHistory","P196.Direct196Nongrowth.SixEightEightFourthPorts","P196.Direct196Nongrowth.SixEightEightFourthWidth","P196.Direct196Nongrowth.FifteenTwoElevenFourthPorts","P196.Direct196Nongrowth.FifteenTwoElevenActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenUFourthActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSevenFourthActualHistory","P196.Direct196Nongrowth.CanonicalThreePrefixClock","P196.Direct196Nongrowth.SevenElevenFifteenSourcePrefixQueries","P196.Direct196Nongrowth.SevenElevenFifteenIncoming","P196.Direct196Nongrowth.SixteenSourcePrefixQueries","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenIncoming","P196.Direct196Nongrowth.EightSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightIncoming","P196.Direct196Nongrowth.SixteenEightThirteenSeventeenActualHistory","P196.Direct196Nongrowth.SevenElevenFifteenActualHistory","P196.Direct196Nongrowth.FourThreeTwoFourIncoming","P196.Direct196Nongrowth.FourSourcePrefixQueries","P196.Direct196Nongrowth.EightSixFourEightActualHistory","P196.Direct196Nongrowth.SixteenEightNineFourthObstruction","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenSixteenFourthActualHistory","P196.Direct196Nongrowth.SixteenEightFourTwoFourthPorts","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenEightFourTwoFourthActualHistory","P196.Direct196Nongrowth.TwoOneTwoSixActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenOneZeroFourthActualHistory","P196.Direct196Nongrowth.OneZeroElevenTwoActualHistory","P196.Direct196Nongrowth.FiveSixTwoOneTenSevenThirdElevenTenNineFourthActualHistory"]
    assert len(next67_unattempted_modules)==len(set(next67_unattempted_modules))==65
    assert not set(next67_unattempted_modules)&set(next67_names+[next67_failed_module])
    next67_failed_pins={"compile-FiveSixTwoOneTenActualHistory.json":{"blob_sha":"3981c1c926d22263a0344389dbca3b74cd22067d","bytes":1127,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52141194003-1/compile-FiveSixTwoOneTenActualHistory.json","sha256":"d00724c37cca82f6d0341ddd02bf47db3b675df2b77f8a6087663c4c1d0c7d80","storage":"single_blob"},"compile-FiveSixTwoOneTenActualHistory.log":{"blob_sha":"8decfc0d5c0b128c557512871bb07cef4298bed1","bytes":547,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52141194003-1/compile-FiveSixTwoOneTenActualHistory.log","sha256":"4a735992e811c12dc13a399a1ccbf330f143720a1b62ae326772300b2ee6dabd","storage":"single_blob"}}
    assert all(next67["readable_files"][name]==pin for name,pin in next67_failed_pins.items())
    next67_archive=next(row for row in DEPS["archives"] if row["id"]=="next67-original-partial-one")
    assert next67_archive["bytes"]==next67["archive"]["bytes"]==40209539
    assert next67_archive["sha256"]==next67["archive"]["sha256"]=="b23743a257c081cadd01abca133245ca5809dbfdd36084f04abc52dbe9862017"
    assert len(next67_archive["parts"])==len(next67["archive"]["parts"])==10
    for declared,published in zip(next67_archive["parts"],next67["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in next67_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==next67_pin["id"]
        assert raw["source_commit"]==next67["source_commit"] and str(raw["run_id"])=="52141194003" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="da7f9afc94192282cb56906d169ff690203fb1ec" and str(raw["original_origin"]["job_id"])=="161230337019"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52141194003-1/PUBLICATION.json","blob":"bd204484ddd082448e003cb5b611dd8cae89da76","bytes":22228,"sha256":"9773017af15523ad5e3f13e5c6bf5de3475c072bf78a71137d61856753141a79"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==next67_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=next67["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    priority14_targets=[{"module":"P196.Direct196Nongrowth.FiveSixTwoOneTenActualHistory","name":"FiveSixTwoOneTenActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c210-FiveSixTwoOneTenActualHistory-explicit-row-cases-R1.lean.txt","blob":"e66b216094d738be9b0375dc3641d9568672c081","bytes":11895,"sha256":"ed83609e1604233cc96c1c8b0ba73d96ebe0487a372231e6776914074808efa7"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c172-FiveSixTwoOneTenActualHistory-full5-8.lean.txt","blob":"8fabb394ef85c1c9918384d627b3bc67d1b69d21","bytes":1000,"sha256":"42b663a1182d0ad6338b5c9f120b95179d3467827c1183e25c28330720b0b2bb"},"imports":["P196.Direct196Nongrowth.FiveSixTwoOneEightActualHistory","P196.Direct196Nongrowth.OneEightTenElevenIncoming"],"endpoints":["Direct196Nongrowth.FiveSixTwoOneTenActualHistory.actual_two_eleven_seventeen_one_ten_history","Direct196Nongrowth.FiveSixTwoOneTenActualHistory.strong_four_five_six_two_one_ten_history"],"object":{"bytes":929344,"sha256":"336060356a0cac5bb78229efc4ccc18b8a5adb778320b1aed4ac89e79c3b2a2b"}},{"module":"P196.Direct196Nongrowth.FourFourteenFifteenFourthPorts","name":"FourFourteenFifteenFourthPorts","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c202-FourFourteenFifteenFourthPorts.lean.txt","blob":"dba31c9a3425dac3f6f526985dbdcaae827d6ae9","bytes":6547,"sha256":"1362cb337be0064b5c95e054e79c09b9ad309be708df659b267f8a4675860d17"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c202-FourFourteenFifteenFourthPorts-full8-6.lean.txt","blob":"c213b06ae225563715294c9052a0fcd508781ca0","bytes":1335,"sha256":"4ec8f745fb44900376062104bed74901926eedd97c1b7b6f926bedfd5c48de28"},"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["Direct196Nongrowth.FourFourteenFifteenFourthPorts.four_fourteen_fifteen_fourth_ports","Direct196Nongrowth.FourFourteenFifteenFourthPorts.four_fourteen_fifteen_fourth_with_upper"],"object":{"bytes":467176,"sha256":"cd9b3a16dd7ae11da76ebacc9581fc0e182e26ab24dde9661fe1918de9c79b08"}},{"module":"P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth","name":"FourFourteenFifteenTwoStepFourth","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c202-FourFourteenFifteenTwoStepFourth.lean.txt","blob":"e9e493ee6e3180f63d9939170f0c4981386470cc","bytes":2688,"sha256":"89dccd91324941144a0f77e36015fcfc0d2cef116b801f2b1e82dd87cd9091c7"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c202-FourFourteenFifteenTwoStepFourth-full14.lean.txt","blob":"f9c333b2acbbb2ba5e5a111c91da2152bd922c24","bytes":1054,"sha256":"15e2f08db6a5ebeb529cd767692d2966d66697a6773ea408d44f698b2339bad2"},"imports":["P196.Direct196Nongrowth.FourFourteenFifteenFourthPorts","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound"],"endpoints":["Direct196Nongrowth.FourFourteenFifteenTwoStepFourth.physical_four_fourteen_fifteen_fourth_after_two"],"object":{"bytes":54304,"sha256":"7fbcc398ae1fb602febbba8ef2946cad0137ecbbac7c41b56536a4749b561deb"}},{"module":"P196.Direct196Nongrowth.FourNineFifteenLargeFourthIncoming","name":"FourNineFifteenLargeFourthIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c203-FourNineFifteenLargeFourthIncoming.lean.txt","blob":"a938516e69b6ac928db2d3b5bb02ff791a8ddef0","bytes":10781,"sha256":"74d67ba414b993f059d3acd6c2e35467358e573228a2c0525aa185f78da4889f"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c203-FourNineFifteenLargeFourthIncoming-full8.lean.txt","blob":"fff3bfe3a07d44c4c9b9b1781bdaea28d987141f","bytes":852,"sha256":"bc1dce2f3fe59d50fcd9a92517d2169a48e83d84c9fbfdd117e36dee94b97e8c"},"imports":["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming"],"endpoints":["Direct196Nongrowth.FourNineFifteenLargeFourthIncoming.physical_incoming_four_nine_fifteen_large_fourth"],"object":{"bytes":933720,"sha256":"9de9f5218a04fa7bc13b52633cdabe62adb56d1ad9a4c2e6b82d4dcc764afb2e"}},{"module":"P196.Direct196Nongrowth.FourNineFifteenLargeFourthObstruction","name":"FourNineFifteenLargeFourthObstruction","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c203-FourNineFifteenLargeFourthObstruction.lean.txt","blob":"c40f463b1e2befde4a8188e9d61f1de0213010dc","bytes":1336,"sha256":"b72fa9060b5716be1654682dcfa2455f7fe5d575415118ce3a7526d23df083a0"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c203-FourNineFifteenLargeFourthObstruction-full6.lean.txt","blob":"91c31f9b7e06edd1b1c9c694e9a3a90e772c2263","bytes":737,"sha256":"d9bce73739dd942816b52c12a70c41ba36367f62b9acac2dc354a99c98e3a634"},"imports":["P196.Direct196Nongrowth.FourNineFifteenLargeFourthIncoming"],"endpoints":["Direct196Nongrowth.FourNineFifteenLargeFourthObstruction.four_nine_fifteen_large_fourth_not_upper_fifteen"],"object":{"bytes":117616,"sha256":"9b545ffb1258521ff1e444095466030b7dce9faa1a5f7cab858b12d4d44eac3d"}},{"module":"P196.Direct196Nongrowth.NineNineElevenFourthPorts","name":"NineNineElevenFourthPorts","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c202-NineNineElevenFourthPorts.lean.txt","blob":"7a4cac30fbe5b40c32941f253757828824a46e07","bytes":5201,"sha256":"6c829974dc1f96ef3155f1988dbe0c1de7e6e79d34fa27b601473fa440f51b34"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c202-NineNineElevenFourthPorts-full8.lean.txt","blob":"6a1bed4d6538b0c421a36c9e03b0e9cc586c2b72","bytes":711,"sha256":"54caf76a15de3d615fe56e419e86eb2b5d69ad92a27835d939d7c1a4ede877f6"},"imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["Direct196Nongrowth.NineNineElevenFourthPorts.nine_nine_eleven_fourth_ports"],"object":{"bytes":415008,"sha256":"dfdffe753cab2117e6952b9534d8c29a6b2d5913b8f7b463b50bd72dc8a8e2e0"}},{"module":"P196.Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction","name":"NineNineElevenFourthSeventeenObstruction","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c208-NineNineElevenFourthSeventeenObstruction-accepted-bound-R1.lean.txt","blob":"90c38d3b408cbd4c364dbdf4c77f455346af0cd3","bytes":4772,"sha256":"67493e35c546603376bab35fcfa2e8ec8ce3194e3d9db3fe9f2dd3f436089faa"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c206-NineNineElevenFourthSeventeenObstruction-full14-17.lean.txt","blob":"c5ed5ae8a16d1ffffc23ef55c75652460a1ec1a5","bytes":1704,"sha256":"8d2234dddefe2e35164f4e4382ba04ea36bbde8de74b217bcf934ab270b509d2"},"imports":["P196.Direct196Nongrowth.FourNineFifteenLargeFourthObstruction","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineInitialSixEarlierHistory","P196.Direct196Nongrowth.NineNineElevenFourthPorts","P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth"],"endpoints":["Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction.physical_four_nine_fifteen_large_fourth_three_step_impossible","Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction.physical_nine_nine_eleven_fourth_seventeen_four_step_impossible"],"object":{"bytes":185016,"sha256":"237bca987f39ed7302a75222c49d7f03052e823470eba8d8ddcd458137b7ea6c"}},{"module":"P196.Direct196Nongrowth.NineNineElevenFourStepFourthRefinement","name":"NineNineElevenFourStepFourthRefinement","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c206-NineNineElevenFourStepFourthRefinement-exact-projections-R2.lean.txt","blob":"80ad9c82534f6dbc59e3e0fe94f5f20dbef5081d","bytes":9199,"sha256":"43f0e422e9ae84cf0af5340bb287f1532e8bd155054877e20d5ab9d28507b2ca"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c206-NineNineElevenFourStepFourthRefinement-full17.lean.txt","blob":"6a5ebd095c08e868eb399f80983636ae33638ee4","bytes":1075,"sha256":"c2812e7be81683de0b8e99367af72366fc0f84be584dbfa65829e3dfa03efd7a"},"imports":["P196.Direct196Nongrowth.NineNineElevenFourthSeventeenObstruction"],"endpoints":["Direct196Nongrowth.NineNineElevenFourStepFourthRefinement.physical_nine_nine_eleven_four_step_fourth_refinement"],"object":{"bytes":270904,"sha256":"53f40dcf0e3bc769d22f51f7de07d4f81365346938301526d3ace351d0818aaf"}},{"module":"P196.Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts","name":"FourFourteenFifteenEarlierFourthPorts","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c204-FourFourteenFifteenEarlierFourthPorts.lean.txt","blob":"a1083d01a31e3819ef1f2d6d8ced53b3e9634323","bytes":10868,"sha256":"3e39b44fc9526fdbe071ae1a8f9dbc6f0e7a12d1dc99674499118287bfe3444d"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c204-FourFourteenFifteenEarlierFourthPorts-full9-14.lean.txt","blob":"3ba98a9da229ac337669a70c2f8ea47ba632525a","bytes":1531,"sha256":"d52058bad41a4648b87a9151d732caa35514959cab875cd31805f3cf5400461d"},"imports":["P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth"],"endpoints":["Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts.four_fourteen_fifteen_earlier_fourth_ports","Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts.physical_four_fourteen_fifteen_earlier_fourth_after_two"],"object":{"bytes":726712,"sha256":"0724cdc554f06b02df8cfd6123b7246a657620bfef551617ef381f9e3d3771b3"}},{"module":"P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth","name":"NineNineElevenEarlierFiveFourth","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c207-NineNineElevenEarlierFiveFourth.lean.txt","blob":"def7fe488b48ecd2895b17e3fda7bf43e5a93922","bytes":11185,"sha256":"e28e2c45dbeaa1d60b8fe4572b9ac7a270904fb808b82e2d7f0345dbd764c878"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c207-NineNineElevenEarlierFiveFourth-full11-17.lean.txt","blob":"6de89ce0837605c9b50dc46a3705980d4d55ce25","bytes":1592,"sha256":"404d1e196e77ec3f40747845c43bce12e37d1cc4e94104f2db6ed2b8aed0d749"},"imports":["P196.Direct196Nongrowth.NineNineElevenFourStepFourthRefinement","P196.Direct196Nongrowth.FourFourteenFifteenEarlierFourthPorts","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineElevenFirstThreeIncoming"],"endpoints":["Direct196Nongrowth.NineNineElevenEarlierFiveFourth.nine_nine_eleven_earlier_five_fourth","Direct196Nongrowth.NineNineElevenEarlierFiveFourth.physical_nine_nine_eleven_earlier_five_fourth"],"object":{"bytes":650072,"sha256":"97a8d9ba3a6dba3df470ecc09456176138a898f6756cceac706fee3ae72eb9f3"}}]
    assert [target["module"] for target in priority14_targets]==priority14_names
    assert len(priority14_targets)==10 and sum(len(target["endpoints"]) for target in priority14_targets)==15
    priority14_pin=DEPS["raw_intakes"][18]
    assert priority14_pin["id"]=="priority14-original-partial-ten"
    assert {key:priority14_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52150348435-1/PUBLICATION.json","blob":"52f1b729573acf6b58c88f74dd991fdd344e29a8","bytes":49667,"sha256":"638c0c3fbce2844221d725aad1499c590f5ee8a48f8f6dbcc160d0721251fbd2"}
    assert priority14_pin["path"] in files and all(files[priority14_pin["path"]][key]==priority14_pin[key] for key in ["blob","bytes","sha256"])
    priority14_data=(ROOT/relative(priority14_pin["path"])).read_bytes();match(priority14_data,priority14_pin,"original priority14 partial10 publication")
    priority14=json.loads(priority14_data)
    assert priority14["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert priority14["mathematical_status"]=="incomplete_or_failed" and priority14["mathematical_acceptance"] is None
    assert priority14["source_commit"]=="5e2923f24a9cdf6d53f3151176fce803a12622f0" and str(priority14["run_id"])=="52150348435" and str(priority14["attempt"])=="1"
    assert priority14["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"],next74r1["source_commit"],next72["source_commit"],next67["source_commit"]}
    assert "acceptance.json" not in priority14["readable_files"]
    priority14_acceptances={name for name in priority14["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert priority14_acceptances=={"acceptance-"+target["name"]+".json" for target in priority14_targets}
    priority14_stage_files={name for name in priority14["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert priority14_stage_files==set(["compile-FiveSixTwoOneTenActualHistory.json","compile-FiveSixTwoOneTenActualHistory.log","compile-FourFourteenFifteenEarlierFourthPorts.json","compile-FourFourteenFifteenEarlierFourthPorts.log","compile-FourFourteenFifteenFourthPorts.json","compile-FourFourteenFifteenFourthPorts.log","compile-FourFourteenFifteenTwoStepFourth.json","compile-FourFourteenFifteenTwoStepFourth.log","compile-FourNineFifteenLargeFourthIncoming.json","compile-FourNineFifteenLargeFourthIncoming.log","compile-FourNineFifteenLargeFourthObstruction.json","compile-FourNineFifteenLargeFourthObstruction.log","compile-NineNineElevenEarlierFiveActualHistory.json","compile-NineNineElevenEarlierFiveActualHistory.log","compile-NineNineElevenEarlierFiveFourth.json","compile-NineNineElevenEarlierFiveFourth.log","compile-NineNineElevenFourStepFourthRefinement.json","compile-NineNineElevenFourStepFourthRefinement.log","compile-NineNineElevenFourthPorts.json","compile-NineNineElevenFourthPorts.log","compile-NineNineElevenFourthSeventeenObstruction.json","compile-NineNineElevenFourthSeventeenObstruction.log","imported-type-audit-FiveSixTwoOneTenActualHistory.json","imported-type-audit-FiveSixTwoOneTenActualHistory.log","imported-type-audit-FourFourteenFifteenEarlierFourthPorts.json","imported-type-audit-FourFourteenFifteenEarlierFourthPorts.log","imported-type-audit-FourFourteenFifteenFourthPorts.json","imported-type-audit-FourFourteenFifteenFourthPorts.log","imported-type-audit-FourFourteenFifteenTwoStepFourth.json","imported-type-audit-FourFourteenFifteenTwoStepFourth.log","imported-type-audit-FourNineFifteenLargeFourthIncoming.json","imported-type-audit-FourNineFifteenLargeFourthIncoming.log","imported-type-audit-FourNineFifteenLargeFourthObstruction.json","imported-type-audit-FourNineFifteenLargeFourthObstruction.log","imported-type-audit-NineNineElevenEarlierFiveFourth.json","imported-type-audit-NineNineElevenEarlierFiveFourth.log","imported-type-audit-NineNineElevenFourStepFourthRefinement.json","imported-type-audit-NineNineElevenFourStepFourthRefinement.log","imported-type-audit-NineNineElevenFourthPorts.json","imported-type-audit-NineNineElevenFourthPorts.log","imported-type-audit-NineNineElevenFourthSeventeenObstruction.json","imported-type-audit-NineNineElevenFourthSeventeenObstruction.log","official-replay-FiveSixTwoOneTenActualHistory.json","official-replay-FiveSixTwoOneTenActualHistory.log","official-replay-FourFourteenFifteenEarlierFourthPorts.json","official-replay-FourFourteenFifteenEarlierFourthPorts.log","official-replay-FourFourteenFifteenFourthPorts.json","official-replay-FourFourteenFifteenFourthPorts.log","official-replay-FourFourteenFifteenTwoStepFourth.json","official-replay-FourFourteenFifteenTwoStepFourth.log","official-replay-FourNineFifteenLargeFourthIncoming.json","official-replay-FourNineFifteenLargeFourthIncoming.log","official-replay-FourNineFifteenLargeFourthObstruction.json","official-replay-FourNineFifteenLargeFourthObstruction.log","official-replay-NineNineElevenEarlierFiveFourth.json","official-replay-NineNineElevenEarlierFiveFourth.log","official-replay-NineNineElevenFourStepFourthRefinement.json","official-replay-NineNineElevenFourStepFourthRefinement.log","official-replay-NineNineElevenFourthPorts.json","official-replay-NineNineElevenFourthPorts.log","official-replay-NineNineElevenFourthSeventeenObstruction.json","official-replay-NineNineElevenFourthSeventeenObstruction.log"])
    priority14_failed_module="P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory"
    priority14_unattempted_modules=["P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine"]
    assert len(priority14_unattempted_modules)==len(set(priority14_unattempted_modules))==3
    assert not set(priority14_unattempted_modules)&set(priority14_names+[priority14_failed_module])
    priority14_failed_pins={"compile-NineNineElevenEarlierFiveActualHistory.json":{"blob_sha":"56486fe7083c9014cc0ba404d75d12d85bff33a5","bytes":1145,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52150348435-1/compile-NineNineElevenEarlierFiveActualHistory.json","sha256":"df2c8cab9d64939de9eb36173bf0caf54d8704ab1256781c73ddf838e65d83ba","storage":"single_blob"},"compile-NineNineElevenEarlierFiveActualHistory.log":{"blob_sha":"1f5e2b1d6894128c869320df7ec7816093b1e620","bytes":349,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52150348435-1/compile-NineNineElevenEarlierFiveActualHistory.log","sha256":"4c4c1ea843e95055d3747d12a77613a3414c7c62f268d807332e256525835b79","storage":"single_blob"}}
    assert all(priority14["readable_files"][name]==pin for name,pin in priority14_failed_pins.items())
    priority14_archive=next(row for row in DEPS["archives"] if row["id"]=="priority14-original-partial-ten")
    assert priority14_archive["bytes"]==priority14["archive"]["bytes"]==45214599
    assert priority14_archive["sha256"]==priority14["archive"]["sha256"]=="4df18e54252b4d0cbf8b8455832affc04061111d904cf49becc162cc9b87cdcc"
    assert len(priority14_archive["parts"])==len(priority14["archive"]["parts"])==11
    for declared,published in zip(priority14_archive["parts"],priority14["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in priority14_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==priority14_pin["id"]
        assert raw["source_commit"]==priority14["source_commit"] and str(raw["run_id"])=="52150348435" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="9e923393d0882be1597d602d299431812229d371" and str(raw["original_origin"]["job_id"])=="161259576206"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52150348435-1/PUBLICATION.json","blob":"52f1b729573acf6b58c88f74dd991fdd344e29a8","bytes":49667,"sha256":"638c0c3fbce2844221d725aad1499c590f5ee8a48f8f6dbcc160d0721251fbd2"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==priority14_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=priority14["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    current15_targets=[{"module":"P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory","name":"NineNineElevenEarlierFiveActualHistory","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c212-NineNineElevenEarlierFiveActualHistory-width-rewrite-R1.lean.txt","blob":"b6a8b08b3e75373648bb46f7f480a1932cc9453b","bytes":7791,"sha256":"6921107ffb5975c281197e2839d65adcb5fbf22bdf09d717f68260ad62423c86"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c209-NineNineElevenEarlierFiveActualHistory-full6.lean.txt","blob":"60291fd1962dc49116b7248e4e8692a31a175191","bytes":915,"sha256":"5d30f2ef5af9a30d4b12d4deaee94eccf91c4f111eb7b7d0f783c99821bd0750"},"imports":["P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth"],"verification_scope":"TARGET_ONLY","endpoints":["Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory.actual196_nine_nine_eleven_earlier_five_history"],"object":{"bytes":461288,"sha256":"0c6e0427b33a7b01d69084e51099f62f8c38551e88529a6944eba2d6a7e063b4"}}]
    assert [target["module"] for target in current15_targets]==current15_names
    assert len(current15_targets)==1 and sum(len(target["endpoints"]) for target in current15_targets)==1
    current15_pin=DEPS["raw_intakes"][19]
    assert current15_pin["id"]=="next15-original-partial-one"
    assert {key:current15_pin[key] for key in ["path","blob","bytes","sha256"]}=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52158936186-1/PUBLICATION.json","blob":"a013f703a02e0cf9bcb6bc3b829e0c9d021a65b6","bytes":23548,"sha256":"8aed31c0ede511b9fa3e158e5968bcc012e383cf5eed10fd548bac189ef26de4"}
    assert current15_pin["path"] in files and all(files[current15_pin["path"]][key]==current15_pin[key] for key in ["blob","bytes","sha256"])
    current15_data=(ROOT/relative(current15_pin["path"])).read_bytes();match(current15_data,current15_pin,"original current15 partial1 publication")
    current15=json.loads(current15_data)
    assert current15["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert current15["mathematical_status"]=="incomplete_or_failed" and current15["mathematical_acceptance"] is None
    assert current15["source_commit"]=="56413d13bb2787a06e2a3660401c7eda9453677e" and str(current15["run_id"])=="52158936186" and str(current15["attempt"])=="1"
    assert current15["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"],next74r1["source_commit"],next72["source_commit"],next67["source_commit"],priority14["source_commit"]}
    assert "acceptance.json" not in current15["readable_files"]
    current15_acceptances={name for name in current15["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert current15_acceptances=={"acceptance-"+target["name"]+".json" for target in current15_targets}
    current15_stage_files={name for name in current15["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert current15_stage_files==set(["compile-FiveTwelveTenAndSeventeenZeroIncoming.json","compile-FiveTwelveTenAndSeventeenZeroIncoming.log","compile-NineNineElevenEarlierFiveActualHistory.json","compile-NineNineElevenEarlierFiveActualHistory.log","imported-type-audit-NineNineElevenEarlierFiveActualHistory.json","imported-type-audit-NineNineElevenEarlierFiveActualHistory.log","official-replay-NineNineElevenEarlierFiveActualHistory.json","official-replay-NineNineElevenEarlierFiveActualHistory.log"])
    current15_failed_module="P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming"
    current15_unattempted_modules=["P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","P196.Direct196Nongrowth.FiveLargeFourthIncoming","P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"]
    assert len(current15_unattempted_modules)==len(set(current15_unattempted_modules))==13
    assert not set(current15_unattempted_modules)&set(current15_names+[current15_failed_module])
    current15_failed_pins={"compile-FiveTwelveTenAndSeventeenZeroIncoming.json":{"blob_sha":"d7fcd24dabbb23e8115d7c5180d2d63b45829cc1","bytes":1144,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52158936186-1/compile-FiveTwelveTenAndSeventeenZeroIncoming.json","sha256":"8d915985285c00a123efeb7db5639904093f7c5afd8f4b73690715a296f21d05","storage":"single_blob"},"compile-FiveTwelveTenAndSeventeenZeroIncoming.log":{"blob_sha":"84681a0a77628d13f906f7a94e551c0aac4b73c5","bytes":1906,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52158936186-1/compile-FiveTwelveTenAndSeventeenZeroIncoming.log","sha256":"4e6ae16051dee29179d42a4fac5d5b1f5269977e0e38321cb733ab5c55e68c2d","storage":"single_blob"}}
    assert all(current15["readable_files"][name]==pin for name,pin in current15_failed_pins.items())
    current15_archive=next(row for row in DEPS["archives"] if row["id"]=="next15-original-partial-one")
    assert current15_archive["bytes"]==current15["archive"]["bytes"]==45564405
    assert current15_archive["sha256"]==current15["archive"]["sha256"]=="4926d0e0aed59d01d3e96a9a3aeb0c0f79877a901274c2e58b9dbcfd56178f68"
    assert len(current15_archive["parts"])==len(current15["archive"]["parts"])==11
    for declared,published in zip(current15_archive["parts"],current15["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in current15_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==current15_pin["id"]
        assert raw["source_commit"]==current15["source_commit"] and str(raw["run_id"])=="52158936186" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="6c7d565fc29986966031a1c13dcfdef01c9e77db" and str(raw["original_origin"]["job_id"])=="161287033956"
        assert raw["original_origin"]["publication"]=={"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52158936186-1/PUBLICATION.json","blob":"a013f703a02e0cf9bcb6bc3b829e0c9d021a65b6","bytes":23548,"sha256":"8aed31c0ede511b9fa3e158e5968bcc012e383cf5eed10fd548bac189ef26de4"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==current15_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=current15["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    statusr3_targets=[{"module":"P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming","name":"FiveTwelveTenAndSeventeenZeroIncoming","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c221-FiveTwelveTenAndSeventeenZeroIncoming-symbolic-carry-R2.lean.txt","blob":"850fccda3916eed1d72c9c48c9dad63318f3423e","bytes":14207,"sha256":"f71087d4e3a9449c5ca259fba91f7c5f08c4a3f16d1af3916dd71f79f14bf72e"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c209-FiveTwelveTenAndSeventeenZeroIncoming-full6-9.lean.txt","blob":"9d428312618028d892fdc309ea89e3b0a4bdc414","bytes":1409,"sha256":"a7c08602dd48f795a49d55a61fabfdc0e2917aaea9cba92544a54af17b461f90"},"imports":["P196.Prefix10171.Branch1279.PhysicalTransport"],"endpoints":["Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming.five_large_incoming_cover","Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming.physical_five_large_incoming"],"verification_scope":"TARGET_ONLY","object":{"bytes":984336,"sha256":"5445cf22c2b33da788736363c91aebdb5f5d56783762d8c8148ee0aebe7d3c08"}},{"module":"P196.Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual","name":"NineNineElevenOldestFiveIncomingActual","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c209-NineNineElevenOldestFiveIncomingActual.lean.txt","blob":"d2514c985042cbc98c6f91bbffbab21c5adb4cbd","bytes":4070,"sha256":"46e317cb9522d78eff03de5c27f42af4ce8a513fb22cadc19be5cdc2db37ef96"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c209-NineNineElevenOldestFiveIncomingActual-full6.lean.txt","blob":"f084729c2e7af6b98b2e2954c014953c86d96df6","bytes":923,"sha256":"8fac5120db582f09917f576647f83ea4fdc69279b9e578ed9b400e21f63ab083"},"imports":["P196.Direct196Nongrowth.NineNineElevenEarlierFiveActualHistory","P196.Direct196Nongrowth.FiveTwelveTenAndSeventeenZeroIncoming"],"endpoints":["Direct196Nongrowth.NineNineElevenOldestFiveIncomingActual.actual196_nine_nine_eleven_oldest_five_incoming"],"verification_scope":"TARGET_ONLY","object":{"bytes":329768,"sha256":"330032487a2b7200a4867e818d69aab2c3e0fef946c481aed2fdae9fa92e9b33"}},{"module":"P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine","name":"NineNineElevenEarlierFiveMiddleNine","source":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c209-NineNineElevenEarlierFiveMiddleNine.lean.txt","blob":"16c173b9e6b813e4961e30e03f306ec6dc37ca30","bytes":6238,"sha256":"e826eea9ef3e5fc301711b30729228620f59d65380099adaedbccfb2089b988a"},"audit":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/audits/c209-NineNineElevenEarlierFiveMiddleNine-full11.lean.txt","blob":"bad08483b0f1b3e8819a95e4ac0d151fb97d74ce","bytes":817,"sha256":"1adcd28a453f84a99f697529fd9c77d3d9a1f47df0246b4bc0203f6238ea7213"},"imports":["P196.Direct196Nongrowth.NineNineElevenEarlierFiveFourth"],"endpoints":["Direct196Nongrowth.NineNineElevenEarlierFiveMiddleNine.nine_nine_eleven_earlier_five_middle_nine"],"verification_scope":"TARGET_ONLY","object":{"bytes":558352,"sha256":"e84b93cfeaed7e261f9c164f369d664b9495a7e2d465149fc0928faf380f1ca8"}}]
    assert [target["module"] for target in statusr3_targets]==statusr3_names
    assert len(statusr3_targets)==3 and sum(len(target["endpoints"]) for target in statusr3_targets)==4
    statusr3_pin=DEPS["raw_intakes"][20]
    assert statusr3_pin["id"]=="repair14-status-r3-original-partial-three"
    assert {key:statusr3_pin[key] for key in ["path","blob","bytes","sha256"]}=={"blob":"594a3ff11f0d2fe788f41f30485747cdc47ebaef","bytes":30257,"sha256":"35d2cf8bb636e25c24543fcf792d15e88af5d9fef30629f202f116ee021f3f8d","path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52180574364-1/PUBLICATION.json"}
    assert statusr3_pin["path"] in files and all(files[statusr3_pin["path"]][key]==statusr3_pin[key] for key in ["blob","bytes","sha256"])
    statusr3_data=(ROOT/relative(statusr3_pin["path"])).read_bytes();match(statusr3_data,statusr3_pin,"original statusr3 partial3 publication")
    statusr3=json.loads(statusr3_data)
    assert statusr3["status"]=="EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH"
    assert statusr3["mathematical_status"]=="incomplete_or_failed" and statusr3["mathematical_acceptance"] is None
    assert statusr3["source_commit"]=="41dba0e6e12c5cdbdab7999d5d45bf565b64f37e" and str(statusr3["run_id"])=="52180574364" and str(statusr3["attempt"])=="1"
    assert statusr3["source_commit"] not in {intake["source_commit"],partial["source_commit"],terminal["source_commit"],continuation["source_commit"],repaired["source_commit"],next14["source_commit"],next18["source_commit"],next27["source_commit"],next34["source_commit"],next49["source_commit"],next63r2["source_commit"],next74r1["source_commit"],next72["source_commit"],next67["source_commit"],priority14["source_commit"],current15["source_commit"]}
    assert "acceptance.json" not in statusr3["readable_files"]
    statusr3_acceptances={name for name in statusr3["readable_files"] if name.startswith("acceptance-") and name.endswith(".json")}
    assert statusr3_acceptances=={"acceptance-"+target["name"]+".json" for target in statusr3_targets}
    statusr3_stage_files={name for name in statusr3["readable_files"] if name.startswith(("compile-","official-replay-","imported-type-audit-")) and name.endswith((".json",".log"))}
    assert statusr3_stage_files==set(["compile-FiveLargeFourthIncoming.json","compile-FiveLargeFourthIncoming.log","compile-FiveTwelveTenAndSeventeenZeroIncoming.json","compile-FiveTwelveTenAndSeventeenZeroIncoming.log","compile-NineNineElevenEarlierFiveMiddleNine.json","compile-NineNineElevenEarlierFiveMiddleNine.log","compile-NineNineElevenOldestFiveIncomingActual.json","compile-NineNineElevenOldestFiveIncomingActual.log","imported-type-audit-FiveTwelveTenAndSeventeenZeroIncoming.json","imported-type-audit-FiveTwelveTenAndSeventeenZeroIncoming.log","imported-type-audit-NineNineElevenEarlierFiveMiddleNine.json","imported-type-audit-NineNineElevenEarlierFiveMiddleNine.log","imported-type-audit-NineNineElevenOldestFiveIncomingActual.json","imported-type-audit-NineNineElevenOldestFiveIncomingActual.log","official-replay-FiveTwelveTenAndSeventeenZeroIncoming.json","official-replay-FiveTwelveTenAndSeventeenZeroIncoming.log","official-replay-NineNineElevenEarlierFiveMiddleNine.json","official-replay-NineNineElevenEarlierFiveMiddleNine.log","official-replay-NineNineElevenOldestFiveIncomingActual.json","official-replay-NineNineElevenOldestFiveIncomingActual.log"])
    statusr3_failed_module="P196.Direct196Nongrowth.FiveLargeFourthIncoming"
    statusr3_unattempted_modules=["P196.Direct196Nongrowth.FiveLargeFourthThreeStepObstruction","P196.Direct196Nongrowth.NineNineElevenNoMiddleFourActual","P196.Direct196Nongrowth.NineNineElevenEarlierFiveMiddleThree","P196.Direct196Nongrowth.FiveTwelveTenFourthEighteenObstruction","P196.Direct196Nongrowth.NineNineElevenMiddleThreeOlderRefinement","P196.Direct196Nongrowth.FiveLargeThreeStepGrowth","P196.Direct196Nongrowth.NineNineElevenMiddleNineOlderRefinement","P196.Direct196Nongrowth.NineNineElevenActualOlderReducedBranches","P196.Direct196Nongrowth.FiveRemainingFourthIncoming","P196.Direct196Nongrowth.FiveTwelveTenThirteenGrowing"]
    assert len(statusr3_unattempted_modules)==len(set(statusr3_unattempted_modules))==10
    assert not set(statusr3_unattempted_modules)&set(statusr3_names+[statusr3_failed_module])
    statusr3_failed_pins={"compile-FiveLargeFourthIncoming.json":{"blob_sha":"aac3e58755e557ffccd04c16b100812382c695ff","bytes":1117,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52180574364-1/compile-FiveLargeFourthIncoming.json","sha256":"ffe8b69ea431c6164df24c354c538dd818b96c73d9cad3885465415b8eb9344d","storage":"single_blob"},"compile-FiveLargeFourthIncoming.log":{"blob_sha":"b88fd179cf9d65c550a246e69356f6e9e3011732","bytes":1419,"path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52180574364-1/compile-FiveLargeFourthIncoming.log","sha256":"a5624019767cd85fea17118396ba53007fcc2cbdc112f74fb0dec938d08652f9","storage":"single_blob"}}
    assert all(statusr3["readable_files"][name]==pin for name,pin in statusr3_failed_pins.items())
    statusr3_archive=next(row for row in DEPS["archives"] if row["id"]=="repair14-status-r3-original-partial-three")
    assert statusr3_archive["bytes"]==statusr3["archive"]["bytes"]==46392897
    assert statusr3_archive["sha256"]==statusr3["archive"]["sha256"]=="2a7df78215f40b2d8487a02ae89c2a4a10a0cf8a42241872a551feb0e609acc8"
    assert len(statusr3_archive["parts"])==len(statusr3["archive"]["parts"])==12
    for declared,published in zip(statusr3_archive["parts"],statusr3["archive"]["parts"]):
        assert all(declared[key]==published[key] for key in ["path","bytes","sha256","index","offset"]) and declared["blob"]==published["blob_sha"]
    for target in statusr3_targets:
        row=raw_rows[target["module"]];raw=row["raw_provenance"]
        assert row["direct_imports"]==target["imports"] and raw["endpoints"]==target["endpoints"]
        assert raw["kind"]=="partial94" and raw["intake_id"]==statusr3_pin["id"]
        assert raw["source_commit"]==statusr3["source_commit"] and str(raw["run_id"])=="52180574364" and str(raw["attempt"])=="1"
        assert raw["original_origin"]["evidence_commit"]=="1f2ef297ce8ead163df2222607a101f30e6b27c6" and str(raw["original_origin"]["job_id"])=="161356788120"
        assert raw["original_origin"]["publication"]=={"blob":"594a3ff11f0d2fe788f41f30485747cdc47ebaef","bytes":30257,"sha256":"35d2cf8bb636e25c24543fcf792d15e88af5d9fef30629f202f116ee021f3f8d","path":"research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-52180574364-1/PUBLICATION.json"}
        assert all(row["source"][key]==target["source"][key] for key in ["bytes","sha256"])
        assert all(raw["audit_source"][key]==target["audit"][key] for key in ["bytes","sha256"])
        assert all(row["object"][key]==target["object"][key] for key in ["bytes","sha256"])
        assert row["source"]["archive_id"]==row["object"]["archive_id"]==raw["audit_source"]["archive_id"]==raw["summary"]["archive_id"]==statusr3_archive["id"]
        assert raw["summary"]["member"]=="acceptance-"+target["name"]+".json"
        original=statusr3["readable_files"][raw["summary"]["member"]]
        assert all(original[key]==raw["summary"][key] for key in ["bytes","sha256"])
    assert {row["raw_provenance"]["intake_id"] for row in raw_rows.values()}=={intake_pin["id"],partial_pin["id"],terminal_pin["id"],continuation_pin["id"],repaired_pin["id"],next14_pin["id"],next18_pin["id"],next27_pin["id"],next34_pin["id"],next49_pin["id"],next63r2_pin["id"],next74r1_pin["id"],next72_pin["id"],next67_pin["id"],"branch89","r94-direct-after-four-five-twelve-accepted","r94-direct-requests-seven-ten-retry2-accepted","r94-neutral-left-right-four-six-accepted",priority14_pin["id"],current15_pin["id"],statusr3_pin["id"]}
    retry11_original_closure_binding()

    save("legacy-original-view-binding.json",{"status":"EXACT_EXECUTED_LEGACY_VIEW_BOUND_TO_CURRENT_MIXED_SCOPE",
      "view":expected,"historical_base":historical["base_commit"],"current_base":MANIFEST["base_commit"],
      "historical_target_modules":original_names,"original_intake":intake_pin,
      "partial_original_target_modules":partial_names,"partial_original_intake":partial_pin,
      "partial_original_source_commit":partial["source_commit"],"partial_original_global_acceptance":None,
      "terminal_original_target_modules":terminal_names,"terminal_original_intake":terminal_pin,
      "terminal_original_source_commit":terminal["source_commit"],"terminal_original_global_acceptance_present":True,
      "continuation_original_target_modules":continuation_names,"continuation_original_intake":continuation_pin,
      "continuation_original_source_commit":continuation["source_commit"],"continuation_original_global_acceptance":None,
      "repaired_original_target_modules":repaired_names,"repaired_original_intake":repaired_pin,
      "repaired_original_source_commit":repaired["source_commit"],"repaired_original_global_acceptance":None,
      "next14_original_target_modules":next14_names,"next14_original_intake":next14_pin,
      "next14_original_source_commit":next14["source_commit"],"next14_original_global_acceptance":None,
      "next14_original_failed_module":next14_failed_module,"next14_original_failed_stage":"strict_compile",
      "next14_original_failure_heartbeat_limit":200000,"next14_original_unattempted_modules":next14_unattempted_modules,
      "next14_original_completed_modules":1,"next14_original_completed_endpoints":3,"next14_original_completed_explicit_inputs":20,
      "next18_original_target_modules":next18_names,"next18_original_intake":next18_pin,
      "next18_original_source_commit":next18["source_commit"],"next18_original_global_acceptance":None,
      "next18_original_failed_module":next18_failed_module,"next18_original_failed_stage":"strict_compile",
      "next18_original_failure_heartbeat_limit":200000,"next18_original_unattempted_modules":next18_unattempted_modules,
      "next18_original_completed_modules":1,"next18_original_completed_endpoints":2,"next18_original_completed_explicit_inputs":14,
      "next27_original_target_modules":next27_names,"next27_original_intake":next27_pin,
      "next27_original_source_commit":next27["source_commit"],"next27_original_global_acceptance":None,
      "next27_original_failed_module":next27_failed_module,"next27_original_failed_stage":"strict_compile",
      "next27_original_failure_kind":"reserved_keyword_prefix","next27_original_failure_line":239,"next27_original_unattempted_modules":next27_unattempted_modules,
      "next27_original_completed_modules":3,"next27_original_completed_endpoints":3,"next27_original_completed_explicit_inputs":21,
      "next34_original_target_modules":next34_names,"next34_original_intake":next34_pin,
      "next34_original_source_commit":next34["source_commit"],"next34_original_global_acceptance":None,
      "next34_original_failed_module":next34_failed_module,"next34_original_failed_stage":"strict_compile",
      "next34_original_failure_kind":"unused_variable_Q_warning_as_error","next34_original_failure_line":259,"next34_original_unattempted_modules":next34_unattempted_modules,
      "next34_original_completed_modules":2,"next34_original_completed_endpoints":2,"next34_original_completed_explicit_inputs":12,
      "next49_original_target_modules":next49_names,"next49_original_intake":next49_pin,
      "next49_original_source_commit":next49["source_commit"],"next49_original_global_acceptance":None,
      "next49_original_failed_module":next49_failed_module,"next49_original_failed_stage":"strict_compile",
      "next49_original_failure_kind":"default_heartbeat_limit_exceeded","next49_original_failure_lines":[129,52],"next49_original_cascading_identifier_line":144,"next49_original_heartbeat_limit":200000,
      "next49_original_unattempted_modules":next49_unattempted_modules,
      "next49_original_completed_modules":4,"next49_original_completed_endpoints":5,"next49_original_completed_explicit_inputs":12,
      "next63r2_original_target_modules":next63r2_names,"next63r2_original_intake":next63r2_pin,
      "next63r2_original_source_commit":next63r2["source_commit"],"next63r2_original_global_acceptance":None,
      "next63r2_original_failed_module":next63r2_failed_module,"next63r2_original_failed_stage":"strict_compile",
      "next63r2_original_failure_kind":"default_heartbeat_limit_exceeded","next63r2_original_failure_lines":[178,178,180],"next63r2_original_failure_columns":[40,8,4],"next63r2_original_heartbeat_limit":200000,
      "next63r2_original_unattempted_modules":next63r2_unattempted_modules,
      "next63r2_original_completed_modules":2,"next63r2_original_completed_endpoints":6,"next63r2_original_completed_explicit_inputs":46,
      "next74r1_original_target_modules":next74r1_names,"next74r1_original_intake":next74r1_pin,
      "next74r1_original_source_commit":next74r1["source_commit"],"next74r1_original_global_acceptance":None,
      "next74r1_original_failed_module":next74r1_failed_module,"next74r1_original_failed_stage":"strict_compile",
      "next74r1_original_failure_kind":"unused_private_variable","next74r1_original_failure_binder":"hM","next74r1_original_failure_lines":[77],"next74r1_original_failure_columns":[26],"next74r1_original_heartbeat_limit":200000,
      "next74r1_original_unattempted_modules":next74r1_unattempted_modules,
      "next74r1_original_completed_modules":2,"next74r1_original_completed_endpoints":2,"next74r1_original_completed_explicit_inputs":16,
      "next72_original_target_modules":next72_names,"next72_original_intake":next72_pin,
      "next72_original_source_commit":next72["source_commit"],"next72_original_global_acceptance":None,
      "next72_original_failed_module":next72_failed_module,"next72_original_failed_stage":"strict_compile",
      "next72_original_failure_kind":"deterministic_heartbeat_timeout","next72_original_failure_declaration":"finite_one_eight_cases","next72_original_failure_lines":[57],"next72_original_failure_columns":[38],"next72_original_heartbeat_limit":200000,"next72_original_downstream_unknown_identifier":{"line":81,"column":4},
      "next72_original_unattempted_modules":next72_unattempted_modules,
      "next72_original_completed_modules":5,"next72_original_completed_endpoints":14,"next72_original_completed_explicit_inputs":105,
      "next67_original_target_modules":next67_names,"next67_original_intake":next67_pin,
      "next67_original_source_commit":next67["source_commit"],"next67_original_global_acceptance":None,
      "next67_original_failed_module":next67_failed_module,"next67_original_failed_stage":"strict_compile",
      "next67_original_failure_kind":"deterministic_heartbeat_timeout","next67_original_failure_declaration":"finite_one_ten_cases","next67_original_failure_lines":[61],"next67_original_failure_columns":[36],"next67_original_heartbeat_limit":200000,"next67_original_downstream_unknown_identifier":{"line":90,"column":4},
      "next67_original_unattempted_modules":next67_unattempted_modules,
      "next67_original_completed_modules":1,"next67_original_completed_endpoints":2,"next67_original_completed_explicit_inputs":13,
      "priority14_original_target_modules":priority14_names,"priority14_original_intake":priority14_pin,
      "priority14_original_source_commit":priority14["source_commit"],"priority14_original_global_acceptance":None,
      "priority14_original_failed_module":priority14_failed_module,"priority14_original_failed_stage":"strict_compile",
      "priority14_original_failure_kind":"application_type_mismatch","priority14_original_failure_lines":[83],"priority14_original_failure_columns":[9],
      "priority14_original_unattempted_modules":priority14_unattempted_modules,
      "priority14_original_completed_modules":10,"priority14_original_completed_endpoints":15,"priority14_original_completed_explicit_inputs":162,
      "historical_original_context_binding225":"next15-original-ten-context-binding.json",
      "current15_original_target_modules":current15_names,"current15_original_intake":current15_pin,
      "current15_original_source_commit":current15["source_commit"],"current15_original_global_acceptance":None,
      "current15_original_failed_module":current15_failed_module,"current15_original_failed_stage":"strict_compile",
      "current15_original_failure_kind":"deterministic_heartbeat_timeout","current15_original_failure_lines":[106,108,44],"current15_original_failure_columns":[72,6,34],
      "current15_original_unattempted_modules":current15_unattempted_modules,
      "current15_original_completed_modules":1,"current15_original_completed_endpoints":1,"current15_original_completed_explicit_inputs":6,
      "historical_original_context_binding226":"repair14-original-one-context-binding.json",
      "statusr3_original_target_modules":statusr3_names,"statusr3_original_intake":statusr3_pin,
      "statusr3_original_source_commit":statusr3["source_commit"],"statusr3_original_global_acceptance":None,
      "statusr3_original_failed_module":statusr3_failed_module,"statusr3_original_failed_stage":"strict_compile",
      "statusr3_original_failure_kind":"omega_arithmetic_goal","statusr3_original_failure_lines":[116,119],"statusr3_original_failure_columns":[8,8],
      "statusr3_original_unattempted_modules":statusr3_unattempted_modules,
      "statusr3_original_completed_modules":3,"statusr3_original_completed_endpoints":4,"statusr3_original_completed_explicit_inputs":32,
      "current_original_context_binding":"retry11-original-three-context-binding.json",
      "current_legacy_modules":166,"current_raw_modules":62,"current_canonical_modules":1,"legacy_manifest_files_are_not_current_controls":True,
      "historical_original_context_binding":"priority14-original-ten-context-binding.json","conserved_original_restore_roots":DEPS["conserved_original_restore_roots"],
      "adapter_code_changed":False,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    return legacy,historical

def legacy_r1_exact_git_blob_transport(schema_context):
    expected=json.loads(r'''{"schema":"P196_LEGACY_R1_EXACT_GIT_BLOB_TRANSPORT_V1","helper":{"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c269-legacy-r1-git-blob-transport.py","blob":"48fa4523c2c20abe8299740be86ea09acf4527fe","bytes":6762,"sha256":"21be1315faa2b29e1f6b9ad4f63dfa35ce3fc82793ab1aedf65f2c74a4ef00df"},"original_adapter":{"blob":"5b479ea4404dc18c8cf85983165771367229cc67","bytes":31190,"sha256":"cc0834f8784e4705152bf22020e096c66e5ccffa0de4e0434228a13b9265b9b6","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c162-head5-legacy166-original-schema-adapter.py"},"provider":{"bytes":653531,"commit":"47acf2bdf443d84f8ba7bb4960ad210441a4765a","download_limit_bytes":16777216,"format":"zip","kind":"repository_file","path":"research/checkpoints/serotine1-nongrowth/verified_objects.zip","sha256":"81fe9067383b18dcffa311dce281210944d08285cd65a0f31d6f34fa522814bb"},"immutable_git_blob":"c4de87bb6d8bc4468ed3a8269aa5b21b8b56acf8","old_suffix":"contents/research/checkpoints/serotine1-nongrowth/verified_objects.zip?ref=47acf2bdf443d84f8ba7bb4960ad210441a4765a","old_accept":"application/vnd.github.raw+json","new_suffix":"git/blobs/c4de87bb6d8bc4468ed3a8269aa5b21b8b56acf8","new_accept":"application/vnd.github+json","json_response_limit_bytes":1315254,"original_transfer_and_member_checks_retained":true,"all_other_api_requests_delegate_to_original":true,"original_adapter_changed":false,"READY_changed":false,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"new_acceptance_claimed":false}''')
    assert MANIFEST["provenance"]["legacy_r1_git_blob_transport"]==expected, "Exact R1 transport selection is required"
    adapter_pin=DEPS["original_schema_adapter"]["pin"]
    assert all(adapter_pin[k]==expected["original_adapter"][k] for k in ["path","bytes","sha256"]), "Original adapter envelope changed"
    canonical239_exact_bytes(expected["original_adapter"], "unchanged original schema adapter")
    pin=expected["helper"]
    raw=canonical239_exact_bytes(pin, "exact R1 Git blob transport helper")
    path=ROOT/relative(pin["path"])
    spec=importlib.util.spec_from_file_location("r94_legacy_r1_exact_git_blob_transport",path)
    assert spec is not None and spec.loader is not None, "Transport helper loader unavailable"
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    module.install(schema_context.inputs,save)
    destination=OUT/"actual-controls"/relative(pin["path"])
    destination.parent.mkdir(parents=True,exist_ok=True);destination.write_bytes(raw)
    save("legacy-r1-git-blob-transport-selection.json",{"status":"EXACT_PINNED_TRANSPORT_INSTALLED","selection":expected,
      "original_adapter_bytes_changed":False,"original_provider_descriptors_changed":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"new_acceptance_claimed":False})

def restore():
    reports={r["id"]:accepted_report(r) for r in DEPS["reports"]}
    for pin in DEPS["raw_intakes"]:
        raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"original raw intake "+pin["id"])
        dest=OUT/"original-raw-intakes"/(pin["id"]+".json");dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    adapter_pin=DEPS["original_schema_adapter"]["pin"];adapter_path=ROOT/relative(adapter_pin["path"])
    match(adapter_path.read_bytes(),adapter_pin,"original provider schema adapter")
    adapter_spec=importlib.util.spec_from_file_location("r94_original_provider_schema_adapter",adapter_path)
    adapter=importlib.util.module_from_spec(adapter_spec);adapter_spec.loader.exec_module(adapter)
    schema_context=direct8_runtime10_original_context(adapter,reports)
    parser=source_parser();bindings={r["module"]:r for r in DEPS["modules"]}
    cache_rows={m:r for m,r in bindings.items() if r["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE"}
    if cache_rows:
        assert DEPS["original_cache_provenance"] is not None
        compiled_context=original_cache_context(reports,bindings)
    else:
        assert DEPS["original_cache_provenance"] is None
        compiled_context={}
        save("cache-validation-scope.json",{"status":"NOT_APPLICABLE","selected_compiled_cache_modules":[],
          "reason":"The exact selected dependency closure contains no compiled-cache rows."})
    requested=set(DEPS["requested_roots"]);selected={};pending=sorted(requested)
    payloads={};provenance={};external=set()
    while pending:
        module=pending.pop()
        if module in selected: continue
        assert module in bindings,"LAUNCH_BLOCKED: no accepted binding for "+module
        row=bindings[module]
        if row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            source,source_pin=schema_context.read(row,"source")
            object_data,object_pin=schema_context.read(row,"object")
            match(source,row["source"],module+" legacy original source")
            match(object_data,row["object"],module+" legacy original object")
            match(source,source_pin,module+" resolved legacy original source")
            match(object_data,object_pin,module+" resolved legacy original object")
        else:
            source,source_pin=read_member(row["source"])
            object_data,object_pin=read_member(row["object"])
        trace=None;trace_pin=None;digest=None;raw_receipt=None;compiled_receipt=None;schema_receipt=None
        if row["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT":
            trace,trace_pin=read_member(row["trace"])
            report=reports[row["report_id"]]
            assert report["source_modules_sha256"][module]==sha(source)
            assert report["phases"]["kernel_replay"]["accepted_module_keys"][module]==row["replay_key"]
            digest=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            assert digest==row["replay_key"],module+" original accepted key mismatch"
        elif row["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE":
            assert row["replay_key"] is None and module in compiled_context
            trace,trace_pin=read_member(row["trace"])
            computed=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            assert computed==row["computed_object_trace_key"]==compiled_context[module]["computed_object_trace_key"]
            compiled_receipt=compiled_context[module]
        elif row["acceptance_kind"]=="original_history_native_ledger":
            trace,trace_pin=read_member(row["trace"])
            digest=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            schema_receipt=schema_context.bind(row,source,object_data,trace,digest)
        elif row["acceptance_kind"]=="ISOLATED_ACCEPTANCE":
            schema_receipt=schema_context.bind(row,source,object_data,None,None)
            raw_receipt=schema_receipt
        elif row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            schema_receipt=schema_context.bind(row,source,object_data,None,None)
            assert schema_receipt["status"]=="passed" and schema_receipt["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"
            assert schema_receipt["module"]==module and schema_receipt["original_record_matched"] is True
            assert schema_receipt["original_trace_key_retained"] is True and schema_receipt["trace_restored"] is False
            assert schema_receipt["source_recompiled"] is False and schema_receipt["object_replayed"] is False
        else:
            assert row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            assert row["trace"] is None and row["replay_key"] is None
            raw_receipt=original_raw_binding(row,source,object_data)
        imports=parser.imports(source.decode("utf-8"))
        assert imports==row["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):
                assert dep not in TARGETS,"An accepted import cannot depend on a new target"
                assert dep in bindings,"LAUNCH_BLOCKED: unbound transitive import "+dep
                pending.append(dep)
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"},dep
                external.add(dep)
        selected[module]=row;payloads[module]=(source,object_data,trace)
        provenance[module]={"source":source_pin,"object":object_pin,"original_trace":trace_pin,
          "direct_imports":imports,"original_report_id":row.get("report_id"),"original_accepted_key":digest,
          "acceptance_kind":row["acceptance_kind"],"original_raw_receipt":raw_receipt,
          "original_compiled_cache_provenance":compiled_receipt,"original_schema_binding":schema_receipt,
          "source_recompiled":False,"object_replayed":False}
    assert set(selected)==set(bindings),"Only the exact reachable accepted closure may be supplied"
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE","requested_roots":sorted(requested),
      "selected_modules":sorted(selected),"module_bindings":provenance,"toolchain_imports":sorted(external),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False})
    for module,(source,object_data,trace) in payloads.items():
        paths=[(module_path(SOURCES,module,".lean"),source),(module_path(OBJECTS,module,".olean"),object_data)]
        if trace is not None: paths.append((module_path(OUT/"original-trace-evidence",module,".trace"),trace))
        for path,data in paths:
            assert not path.exists(),str(path);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    for row in DEPS["reports"]:
        dest=OUT/"original-reports"/(row["id"]+".json");dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/relative(row["path"]),dest)
    for row in MANIFEST["targets"]:
        dest=module_path(SOURCES,row["module"],".lean");assert not dest.exists()
        dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/relative(row["source"]["path"]),dest)
    check_dependencies()
    save("import-intake.json",{"status":"passed","verification_scope":"TARGET_ONLY","selected_modules":sorted(selected),
      "selected_bindings_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"lake_companions_created":False,"replay_ledger_written":False})
def check_dependencies():
    intake=json.loads((OUT/"selected-dependency-intake.json").read_text())
    assert intake["status"]=="EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE"
    for module,row in intake["module_bindings"].items():
        if row["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE":
            assert row["original_accepted_key"] is None and row["original_trace"] is not None
            assert row["original_compiled_cache_provenance"]["individual_official_replay_claim"] is False
        paths=[(SOURCES,".lean","source"),(OBJECTS,".olean","object")]
        if row["original_trace"] is not None: paths.append((OUT/"original-trace-evidence",".trace","original_trace"))
        else:
            assert row["original_accepted_key"] is None
            if row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
                assert row["original_raw_receipt"] is None
                binding=row["original_schema_binding"]
                assert binding["status"]=="passed" and binding["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"
                assert binding["module"]==module and binding["original_record_matched"] is True
                assert binding["original_trace_key_retained"] is True and binding["trace_restored"] is False
                assert binding["source_recompiled"] is False and binding["object_replayed"] is False
            else:
                assert row["original_raw_receipt"] is not None
            assert not module_path(OUT/"original-trace-evidence",module,".trace").exists()
        for root,suffix,label in paths:
            path=module_path(root,module,suffix);assert path.is_file() and not path.is_symlink()
            match(path.read_bytes(),row[label],module+" "+label)
    for target in MANIFEST["targets"]:
        path=OUT/("acceptance-"+target["name"]+".json")
        if path.exists():
            accepted=json.loads(path.read_text())
            assert accepted["status"]=="passed" and accepted["source_commit"]==os.environ["GITHUB_SHA"]
            assert accepted["module"]==target["module"] and accepted["same_object_preserved"] is True
            match(module_path(SOURCES,target["module"],".lean").read_bytes(),accepted["source"],target["module"]+" prior target source")
            match(module_path(OBJECTS,target["module"],".olean").read_bytes(),accepted["object"],target["module"]+" prior target object")
    assert not any(OBJECTS.rglob("*.trace")),"No Lake trace may be synthesized in the isolated object overlay"
    return intake
def run(name,cmd,cwd=ROOT,timeout=1200,environment=None):
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,)*2)
        resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_CPU,(1200,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    rec={"command":cmd,"cwd":str(cwd),"status":"running","started_at":time.time(),
         "cpu_affinity":[min(os.sched_getaffinity(0))],"wall_seconds_limit":timeout,
         "address_space_bytes":8*1024**3,"stack_bytes":64*1024**2}
    if environment is not None: rec["lean_path"]=environment.get("LEAN_PATH")
    save(name+".json",rec);t=time.monotonic();log=OUT/(name+".log")
    try:
        with log.open("wb") as stream:
            p=subprocess.Popen(cmd,cwd=cwd,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits,env=environment)
            rec["pid"]=p.pid;save(name+".json",rec)
            try: rec["returncode"]=p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid,signal.SIGKILL);p.wait();rec.update(returncode=124,timeout=True)
    except Exception as exc:
        rec["launch_error"]=type(exc).__name__;raise
    finally:
        rec["elapsed_seconds"]=time.monotonic()-t
        rec["status"]="passed" if rec.get("returncode")==0 else "failed"
        if log.exists(): rec.update(log_sha256=sha(log.read_bytes()),log_bytes=log.stat().st_size)
        save(name+".json",rec);print(json.dumps({"stage":name,**rec}),flush=True)
        if log.exists(): print(log.read_text(errors="replace"),flush=True)
    assert rec["returncode"]==0,name+" failed; actual output preserved"
    return log.read_text(errors="replace")
def runtime():
    root=pathlib.Path(os.environ["LEAN_SYSROOT"]).resolve()
    pins=MANIFEST["runtime"]
    assert sha((root/"bin/lean").read_bytes())==pins["compiler_sha256"]
    assert sha((root/"lib/lean/libleanshared.so").read_bytes())==pins["libleanshared_sha256"]
    assert os.environ["LEAN_NUM_THREADS"]=="1"
    intake=check_dependencies()
    for name in intake["toolchain_imports"]:
        assert (root/"lib/lean"/(name.replace(".","/")+".olean")).is_file(),name
    return root
def official_checker():
    runtime()
    directory=ROOT/"lean/.lake/lean4checker";assert not directory.exists()
    run("official-checker-init",["git","init",str(directory)])
    run("official-checker-remote",["git","remote","add","origin","https://github.com/leanprover/lean4checker"],cwd=directory)
    run("official-checker-fetch",["git","fetch","--depth","1","origin",CHECKER_COMMIT],cwd=directory)
    run("official-checker-checkout",["git","checkout","--detach","FETCH_HEAD"],cwd=directory)
    actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=directory,text=True).strip()
    assert actual==CHECKER_COMMIT and (directory/"lean-toolchain").read_text().strip()==TOOLCHAIN
    run("official-checker-build",["lake","build","Lean4Checker","lean4checker"],cwd=directory)
    run("official-checker-source-unchanged",["git","diff","--exit-code","HEAD","--"],cwd=directory)
    executable=directory/".lake/build/bin/lean4checker";assert executable.is_file()
    save("official-checker-identity.json",{"source_commit":actual,"toolchain":TOOLCHAIN,
      "executable_sha256":sha(executable.read_bytes()),"executable_bytes":executable.stat().st_size})
def proof_environment():
    environment=os.environ.copy()
    checker_lib=ROOT/"lean/.lake/lean4checker/.lake/build/lib/lean"
    environment["LEAN_PATH"]=str(OBJECTS)+os.pathsep+str(checker_lib)
    environment["LEAN_NUM_THREADS"]="1"
    return environment
def audit_axioms(log,expected):
    text=log.replace("\n "," ");observed={}
    for endpoint in expected:
        pattern=re.escape("'"+endpoint+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches=list(re.finditer(pattern,text));assert len(matches)==1,endpoint
        axioms=[x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()]
        assert set(axioms)<=ALLOWED,(endpoint,axioms);observed[endpoint]=axioms
    names=re.findall(r"^'(.+)' (?:depends on axioms:|does not depend on any axioms)",text,re.M)
    assert len(names)==len(expected) and set(names)==set(expected)
    return observed
def verify():
    sysroot=runtime();active_tree_unchanged();environment=proof_environment()
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    identity=json.loads((OUT/"official-checker-identity.json").read_text())
    assert identity["source_commit"]==CHECKER_COMMIT and identity["toolchain"]==TOOLCHAIN
    assert sha(executable.read_bytes())==identity["executable_sha256"]
    lean=str(sysroot/"bin/lean")
    accepted=[]
    for row in MANIFEST["targets"]:
        module=row["module"];name=row["name"]
        source=module_path(SOURCES,module,".lean");object_path=module_path(OBJECTS,module,".olean")
        match(source.read_bytes(),row["source"],module+" new source")
        assert not object_path.exists(),"Target object must be newly compiled in this attempt"
        object_path.parent.mkdir(parents=True,exist_ok=True)
        check_dependencies()
        run("compile-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(SOURCES),"-o",str(object_path),str(source)],cwd=SOURCES,environment=environment)
        match(source.read_bytes(),row["source"],module+" source after compilation")
        assert object_path.is_file() and not object_path.is_symlink()
        object_pin={"bytes":object_path.stat().st_size,"sha256":sha(object_path.read_bytes())}
        check_dependencies()
        run("official-replay-"+name,[str(executable),module],cwd=SOURCES,environment=environment)
        match(object_path.read_bytes(),object_pin,module+" same-object official replay")
        check_dependencies()
        AUDITS.mkdir(parents=True,exist_ok=True)
        audit_source=AUDITS/("Audit_"+name+".lean")
        shutil.copyfile(ROOT/relative(row["audit"]["path"]),audit_source)
        match(audit_source.read_bytes(),row["audit"],module+" exact imported audit")
        audit_object=AUDITS/("Audit_"+name+".olean")
        log=run("imported-type-audit-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(AUDITS),"-o",str(audit_object),str(audit_source)],cwd=SOURCES,environment=environment)
        observed=audit_axioms(log,row["endpoints"])
        match(source.read_bytes(),row["source"],module+" source after imported audit")
        match(object_path.read_bytes(),object_pin,module+" same object after imported audit")
        check_dependencies()
        assert sha(executable.read_bytes())==identity["executable_sha256"]
        receipt_files={}
        for stage in ["compile-","official-replay-","imported-type-audit-"]:
            for suffix in [".json",".log"]:
                path=OUT/(stage+name+suffix)
                receipt_files[path.name]={"bytes":path.stat().st_size,"sha256":sha(path.read_bytes())}
        result={"status":"passed","verification_scope":"TARGET_ONLY","module":module,
          "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
          "source":row["source"],"object":object_pin,"endpoints":row["endpoints"],"observed_axioms":observed,
          "official_checker":identity,"actual_stage_receipts":receipt_files,"same_object_preserved":True,
          "imported_audit_source":row["audit"],"audit_object":{"bytes":audit_object.stat().st_size,"sha256":sha(audit_object.read_bytes())},
          "original_dependency_intake_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
          "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED","target_lake_trace":None,
          "canonical_accepted_module_key":None,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0}
        save("acceptance-"+name+".json",result);accepted.append(result)
    active_tree_unchanged();check_dependencies()
    assert [r["module"] for r in accepted]==TARGETS and sum(len(r["endpoints"]) for r in accepted)==21
    save("acceptance.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"modules":accepted,"endpoint_count":21,
      "fresh_target_compilations":8,"fresh_target_official_replays":8,"explicit_imported_type_audits":21,
      "fresh_target_imported_audit_processes":8,"explicit_imported_type_examples":21,
      "canonical_verifier_invoked":False,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})
def collect():
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"dependency-carriers.json",HERE/"target-registry.json",
      ROOT/"AGENTS.md",ROOT/"tools/lean_source.py",ROOT/"tools/verify.py",
      ROOT/".github/workflows/serotine94-ten-seventeen-one.yml"]
    controls.extend(ROOT/relative(row["path"]) for row in DEPS["raw_intakes"])
    controls.append(ROOT/relative(DEPS["original_schema_adapter"]["pin"]["path"]))
    controls.extend(ROOT/relative(row["path"]) for row in DEPS["original_schema_adapter"]["metadata_files"])
    controls.extend(ROOT/relative(DEPS["legacy_original_view"][role]["path"]) for role in ["descriptor","manifest"])
    if DEPS["original_cache_provenance"] is not None:
        controls.extend(ROOT/relative(row["path"]) for row in DEPS["original_cache_provenance"]["files"])
    controls.extend(ROOT/relative(row[label]["path"]) for row in MANIFEST["targets"] for label in ["source","audit"])
    for path in controls:
        if path.is_file() and not path.is_symlink():
            destination=OUT/"actual-controls"/path.relative_to(ROOT)
            destination.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,destination)
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    omission={"status":"DUPLICATE_TOOLING_EXECUTABLE_NOT_COPIED","expected_source_commit":CHECKER_COMMIT,
      "identity_receipt":"official-checker-identity.json","build_log":"official-checker-build.log",
      "mathematical_files_omitted":[],"scope":"Only duplicate official checker executable bytes are omitted."}
    if executable.is_file(): omission.update(binary_bytes=executable.stat().st_size,binary_sha256=sha(executable.read_bytes()))
    else: omission["status"]="TOOLING_EXECUTABLE_NOT_AVAILABLE"
    save("tooling-byte-omission.json",omission)
    if (OUT/"selected-dependency-intake.json").exists():
        try:
            intake=check_dependencies();active_tree_unchanged()
            save("import-postcheck.json",{"status":"passed","selected_modules":intake["selected_modules"],
              "verification_scope":"TARGET_ONLY","canonical_active_tree_changed":False})
        except Exception as exc:
            save("import-postcheck.json",{"status":"failed","error":str(exc)})
            for path in list(OUT.glob("acceptance*.json")):
                path.rename(path.with_name(path.stem+"-invalidated.json"))
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
      for p in sorted(OUT.rglob("*")) if p.is_file() and not p.is_symlink() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"verification_scope":"TARGET_ONLY",
      "mathematical_acceptance_present":(OUT/"acceptance.json").exists(),"p196":"UNRESOLVED"}),flush=True)
# Exact reviewed next16 runtime122 layer; historical functions remain literal.
NEXT16_SELECTION_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c316-next16-runtime122-locator-contract-R2-selection-PREPARATION_ONLY.json","blob":"81f91c69b7c93bfaced79a70a69d6a27da125391","bytes":154144,"sha256":"9339e2ae0902318ed423d11b5691d030a549f0f47041d13b799bad7763dbcef7"}
NEXT16_READY_PIN = {"path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c316-next16-runtime122-locator-contract-R2-READY-PREPARATION_ONLY.json","blob":"b87bcb5b64db5c9dec8eb1c3991442c00b6cf858","bytes":1173499,"sha256":"72c1611814503b4d129471ade7f0453b29cac5946b34886630b03cec4f4b1c8e"}

def next16_pin_identity(a,b):
    return all(a[k] == b[k] for k in ("blob","bytes","sha256"))

def next16_assertions(record,checks):
    for check in checks:
        value=record
        for part in check["path"]:
            value=value[int(part)] if isinstance(value,list) else value[part]
        if "identity" in check:
            assert next16_pin_identity(value,check["identity"])
        if "equals" in check:
            assert value == check["equals"]
        if "length" in check:
            assert isinstance(value,list) and len(value)==check["length"]
            assert all(row[check["all_field"]]==check["equals_each"] for row in value)

def next16_original_context(adapter,reports):
    global MANIFEST, DEPS, TARGETS
    selection,historical_ready,historical_manifest = direct8_runtime10_historical_views()
    current_manifest,current_deps,current_targets = MANIFEST,DEPS,TARGETS
    try:
        MANIFEST,DEPS,TARGETS = historical_manifest,historical_ready,[r["module"] for r in historical_manifest["targets"]]
        whole_reports = {r["id"]:accepted_report(r) for r in DEPS["reports"]}
        assert set(whole_reports) == {"original-full","incoming-original-full"}
        legacy,historical = canonical284_historical283_original_view()
        legacy_reports = canonical239_report_legacy_view(DEPS,legacy,whole_reports,MANIFEST)
        schema_context = adapter.prepare(legacy,historical,legacy_reports,original_bytes,audit_axioms,ROOT,relative,match,save)
        legacy_r1_exact_git_blob_transport(schema_context)
    finally:
        MANIFEST,DEPS,TARGETS = current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    assert reports == whole_reports
    save("next16-original-context.json",{
        "status":"FULL_HISTORICAL_METADATA_VALIDATED_WITH_LAZY_SELECTED_PAYLOADS",
        "historical_READY":selection["historical"]["READY"],"historical_originals":284,
        "legacy_metadata_rows":166,"runtime_legacy_modules":sorted(r["module"] for r in DEPS["modules"] if r["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"),
        "runtime_originals":122,"runtime_reports":sorted(reports),
        "historical_report_ids":sorted(whole_reports),"native_proof_execution":False,
        "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0})
    return schema_context

def next16_cached_pairs(parser):
    assert DEPS["schema"]=="P196_C316_NEXT16_RUNTIME122_DEPENDENCIES_V1"
    adapters=DEPS["cached_original_adapters"]
    payloads={};receipts={}
    def load_adapter(name,spec):
        source=canonical239_exact_bytes(spec["source"],name+" immutable adapter source")
        current=canonical239_exact_bytes(spec["runtime_source"],name+" mounted adapter source")
        assert source==current and spec["runtime_source"]["path"].endswith(".py")
        path=ROOT/relative(spec["runtime_source"]["path"])
        module_spec=importlib.util.spec_from_file_location("r94_next16_"+name,path)
        assert module_spec is not None and module_spec.loader is not None
        module=importlib.util.module_from_spec(module_spec);module_spec.loader.exec_module(module)
        return module
    legacy=adapters["legacy12"];module=load_adapter("legacy12",legacy)
    plan_raw=canonical239_exact_bytes(legacy["plan"],"exact legacy12 plan")
    plan=json.loads(plan_raw)
    cache={pin["blob"]:canonical239_exact_bytes(pin,"cached legacy12 original transport") for pin in legacy["mounts"]}
    assert len(cache)==12 and sum(map(len,cache.values()))==9245452
    destination=OUT/"next16-legacy12-original-cache"
    result=module.restore_legacy12_from_cached_blobs(plan_raw,legacy["plan"],cache,destination)
    assert result["status"]=="EXACT12_ORIGINAL_PAIRS_MATERIALIZED_NO_NEW_ACCEPTANCE"
    assert result["modules"]==12 and result["member_count"]==24 and result["raw_member_bytes"]==12107719
    assert result["proof_invocations"]==result["accepted_source_rebuilds"]==result["same_object_replays"]==0
    assert result["new_native_acceptance"] is False
    assert [r["module"] for r in plan["modules"]]==legacy["modules"]
    for row in plan["modules"]:
        name=row["module"];bodies=[]
        for kind in ("source","object"):
            pin=row["members"][kind]["raw"]
            path=destination/relative(row["members"][kind]["destination"])
            body,_=module.read_regular(path,pin["bytes"]);module.check_pin(body,pin)
            bodies.append(body)
        assert parser.imports(bodies[0].decode("utf-8"))==row["imports"]
        assert name not in payloads
        payloads[name]=tuple(bodies)
        receipts[name]={"status":"passed","module":name,"acceptance_kind":"LEGACY12_CACHED_ORIGINAL",
            "plan":legacy["plan"],"independent_adapter_review":legacy["independent_review"],
            "source":row["members"]["source"]["raw"],"object":row["members"]["object"]["raw"],
            "original_authority":row["original_authority"],"source_recompiled":False,
            "object_replayed":False,"new_native_acceptance":False,"trace_restored":False}
    save("next16-legacy12-original-materialization.json",result)
    hist=adapters["historical533"];module=load_adapter("historical533",hist)
    plan_raw=canonical239_exact_bytes(hist["plan"],"exact historical533 plan")
    metadata=canonical239_exact_bytes(hist["metadata"],"complete historical533 ordinary metadata")
    cache={pin["blob"]:canonical239_exact_bytes(pin,"cached historical533 original object") for pin in hist["mounts"]}
    assert len(cache)==3
    bound,result=module.bind_historical533_cached_pairs(plan_raw,hist["plan"],metadata,cache,parser.imports)
    assert result["status"]=="EXACT_EXISTING_SOURCE_OBJECT_BYTES_BOUND_NO_NEW_PROOF"
    assert result["source_recompiles"]==result["object_replays"]==result["original_endpoint_calls"]==0
    assert result["new_native_acceptance"] is False and set(bound)==set(hist["modules"])
    for row in result["ordered_originals"]:
        name=row["module"];assert name in bound and name not in payloads
        payloads[name]=bound[name]
        receipts[name]={"status":"passed","module":name,"acceptance_kind":"HISTORICAL533_CACHED_ORIGINAL",
            "plan":hist["plan"],"independent_adapter_review":hist["independent_review"],
            "source":row["source"],"object":row["object"],"historical_authority":row["historical_authority"],
            "source_recompiled":False,"object_replayed":False,"new_native_acceptance":False,"trace_restored":False}
    save("next16-historical533-original-binding.json",result)
    assert set(payloads)==set(receipts)==set(legacy["modules"])|set(hist["modules"])
    assert len(payloads)==15
    return payloads,receipts

def next16_runtime122_binding():
    global MANIFEST, DEPS, TARGETS
    selection=canonical239_exact_json(NEXT16_SELECTION_PIN,"exact next16 positive selection")
    assert selection["schema"]=="P196_C316_NEXT16_RUNTIME122_SELECTION_V1"
    assert canonical239_exact_json(NEXT16_READY_PIN,"exact runtime122 READY")==DEPS
    assert DEPS["schema"]=="P196_C316_NEXT16_RUNTIME122_DEPENDENCIES_V1"
    assert DEPS["binding_contract"]=="Runtime restores exactly122 existing original source/object pairs:107 through the standard archive/RAW/report routes,12 through the reviewed legacy12 cached adapter,and3 through the reviewed historical533 cached adapter. The exact native8 acceptance is bound externally; one required native6 original uses its explicit pair94 overlay. Full284/known290 and separate known296 authorities remain immutable historical metadata. All historical validators run on their original full views. No original source is recompiled or original object replayed. The16 selected modules remain pending until this new native run."
    scope=selection["scope"]
    assert scope["fresh_modules"]==16 and scope["endpoints"]==25 and scope["explicit_inputs"]==248
    assert scope["runtime_originals"]==122 and scope["project_nodes"]==138 and scope["project_edges"]==234
    assert scope["theorem_endpoints"]==18 and scope["definition_endpoints"]==7
    assert scope["theorem_inputs"]==146 and scope["definition_inputs"]==102
    assert scope["global_managed_count"] is None
    assert DEPS["selection"]==NEXT16_SELECTION_PIN
    assert MANIFEST["targets"]==selection["targets"] and [r["module"] for r in MANIFEST["targets"]]==TARGETS==DEPS["selected_target_order"]
    assert len(TARGETS)==len(set(TARGETS))==16
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==25
    assert sum(r["full_explicit_inputs"] for r in MANIFEST["targets"])==248
    assert MANIFEST["execution"]==selection["execution"]==DEPS["resource_limits"]
    assert MANIFEST["execution"]["per_stage_wall_seconds"]==1200
    assert MANIFEST["execution"]["maximum_address_space_bytes"]==8589934592
    assert DEPS["selected_module_count"]==len(DEPS["modules"])==122 and DEPS["required_pending_modules"]==[]
    assert [r["module"] for r in DEPS["modules"]]==selection["original_module_order"]
    assert len(DEPS["archives"])==11 and len(DEPS["raw_intakes"])==9 and len(DEPS["reports"])==2
    assert [r["id"] for r in DEPS["archives"]]==selection["archive_ids"]
    assert [r["id"] for r in DEPS["raw_intakes"]]==selection["raw_intake_ids"]
    assert [r["id"] for r in DEPS["reports"]]==selection["report_ids"]
    assert DEPS["requested_roots"]==selection["requested_roots"] and len(DEPS["requested_roots"])==10
    frozen=canonical239_exact_json(selection["frozen_conditional_plan"],"literal prior conditional16 plan")
    restoration=canonical239_exact_json(selection["frozen_restoration_plan"],"literal prior114 restoration plan")
    expected_targets=json.loads(json.dumps(frozen["targets"]))
    locators=selection["source_locator_overlays"];assert len(locators)==1
    locator=locators[0];idx=locator["target_index"]
    assert idx==1 and locator["field"]=="source"
    assert locator["module"]=="P196.Direct196Nongrowth.ActualSuppliedTwentySixWidthClock"
    assert locator["authority_pointer"]==["source"]
    assert expected_targets[idx]["module"]==locator["module"]
    assert expected_targets[idx]["source"]==locator["before"]
    assert set(locator["before"])=={"blob","bytes","sha256"}
    assert next16_pin_identity(locator["before"],locator["after"])
    assert locator["source_identity_unchanged"] is True
    assert locator["source_bytes_changed"] is False and locator["audit_changed"] is False
    clock_peer=canonical239_exact_json(locator["authority"],"existing exact clock source locator authority")
    assert clock_peer["source"]==locator["after"]
    assert clock_peer["all_checks_pass"] is True and clock_peer["check_count"]==40
    assert locator["after"]["path"]=="research/checkpoints/serotine94-ten-seventeen-six-20261224/sources/c259-ActualSuppliedTwentySixWidthClock.lean.txt"
    expected_targets[idx]["source"]=locator["after"]
    assert expected_targets==selection["targets"] and frozen["current8_accepted"] is False
    assert frozen["current8_outcome"] is None and frozen["no_success_assumed"] is True
    assert selection["source_revision_overlays"]==frozen["source_overlays"]
    assert len(restoration["existing_standard_originals"])==99
    assert len(restoration["existing_legacy_originals"])==12 and len(restoration["historical533_originals"])==3
    new8=canonical239_exact_json(selection["actual_native8_RAW"],"actual accepted8 pair94 RAW")
    provider=canonical239_exact_json(selection["actual_native8_provider"],"actual accepted8 original provider")
    native_peer=canonical239_exact_json(selection["actual_native8_independent_intake"],"genuine native8 intake")
    assert native_peer["all_checks_pass"] is True and native_peer["check_count"]==1293
    assert new8["independent_intake"]==selection["actual_native8_independent_intake"]
    assert new8["provider"]==selection["actual_native8_provider"] and len(new8["restoration_descriptors"])==8
    assert len(provider["modules"])==8
    n6=canonical239_exact_json(selection["actual_native6_pair94_overlay"],"single native6 complete-acceptance overlay")
    assert n6["whole_descriptor_inverse_exact"] is True and n6["historical_runner_changed"] is False
    assert n6["source_object_audit_and_stage_pins_changed"] is False
    old_desc={r["module"]:r["descriptor"] for r in restoration["existing_standard_originals"]}
    assert old_desc[n6["required_module"]]==n6["old_descriptor"]
    expected=dict(old_desc);expected[n6["required_module"]]=n6["selected_descriptor"]
    slots={r["module"]:r for r in restoration["conditional_current8_slots"]}
    for row in new8["restoration_descriptors"]:
        module=row["module"];slot=slots[module]
        assert module not in expected and row["raw_provenance"]["kind"]=="pair94"
        assert next16_pin_identity(row["selected_source"],slot["expected_source"])
        assert next16_pin_identity(row["selected_audit"],slot["expected_audit"])
        assert row["direct_imports"]==slot["expected_imports"]
        assert row["raw_provenance"]["endpoints"]==slot["expected_endpoints"]
        assert row["independent_intake"]==selection["actual_native8_independent_intake"]
        expected[module]=row
    current={r["module"]:r for r in DEPS["modules"]}
    assert len(expected)==107
    assert all(current[module]==row for module,row in expected.items())
    assert DEPS["archives"]==restoration["standard_transport_catalog"]["archives"]+[new8["archive"]]
    raw_rows=list(restoration["standard_transport_catalog"]["raw_intakes"])
    indices=[i for i,r in enumerate(raw_rows) if r["id"]==n6["old_descriptor"]["raw_provenance"]["intake_id"]]
    assert len(indices)==1
    raw_rows[indices[0]]=n6["selected_raw_intake"];raw_rows.append(new8["raw_intake"])
    assert DEPS["raw_intakes"]==raw_rows and DEPS["reports"]==restoration["standard_transport_catalog"]["reports"]

    legacy=DEPS["cached_original_adapters"]["legacy12"]
    legacy_plan=canonical239_exact_json(legacy["plan"],"reviewed legacy12 plan")
    legacy_peer=canonical239_exact_json(legacy["independent_review"],"genuine legacy12 source and metadata review")
    assert legacy_peer["genuine_independent_review"] is True and legacy_peer["all_checks_pass"] is True
    assert legacy_peer["check_count"]==349 and legacy_peer["blocking_findings"]==legacy_peer["subject_corrections"]==[]
    assert next16_pin_identity(legacy_peer["subjects"]["source"],legacy["source"])
    assert next16_pin_identity(legacy_peer["subjects"]["plan"],legacy["plan"])
    assert legacy["mounts"]==legacy_plan["runtime_mounts"] and len(legacy["mounts"])==12
    assert legacy_plan["counts"]["raw_member_bytes"]==12107719
    for i,row in enumerate(legacy_plan["modules"]):
        name=row["module"];assert name not in expected
        expected[name]={"module":name,"acceptance_kind":"LEGACY12_CACHED_ORIGINAL",
            "source":row["members"]["source"]["raw"],"object":row["members"]["object"]["raw"],
            "trace":None,"replay_key":None,"report_id":None,"direct_imports":row["imports"],
            "cached_original":{"family":"legacy12","plan":legacy["plan"],"original_row_index":i,"independent_adapter_review":legacy["independent_review"]},
            "new_native_acceptance":False}
    hist=DEPS["cached_original_adapters"]["historical533"]
    hist_plan=canonical239_exact_json(hist["plan"],"reviewed historical533 plan")
    hist_peer=canonical239_exact_json(hist["independent_review"],"genuine historical533 source and metadata review")
    assert hist_peer["genuine_independent_review"] is True and hist_peer["all_checks_pass"] is True
    assert hist_peer["check_count"]==339 and hist_peer["blocking_findings"]==hist_peer["subject_corrections"]==[]
    assert next16_pin_identity(hist_peer["subjects"]["source"],hist["source"])
    assert next16_pin_identity(hist_peer["subjects"]["plan"],hist["plan"])
    assert len(hist["mounts"])==3
    assert {p["blob"] for p in hist["mounts"]}=={r["object"]["original_pin"]["blob"] for r in hist_plan["modules"]}
    for i,row in enumerate(hist_plan["modules"]):
        name=row["module"];assert name not in expected
        expected[name]={"module":name,"acceptance_kind":"HISTORICAL533_CACHED_ORIGINAL",
            "source":row["source"]["original_pin"],"object":row["object"]["original_pin"],
            "trace":None,"replay_key":None,"report_id":None,"direct_imports":row["imports"],
            "cached_original":{"family":"historical533","plan":hist["plan"],"metadata":hist["metadata"],
                "original_row_index":i,"independent_adapter_review":hist["independent_review"]},
            "historical_record_preserved":True,"new_native_acceptance":False}
    assert expected==current and len(expected)==122
    assert [current[m] for m in restoration["conditional_full_restore_order"]]==DEPS["modules"]
    seen=set();edges=[]
    for row in DEPS["modules"]:
        for dep in row["direct_imports"]:
            if dep.startswith("P196."):
                assert dep in seen and dep not in TARGETS
                edges.append({"from":row["module"],"to":dep})
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"}
        seen.add(row["module"])
    for row in MANIFEST["targets"]:
        assert row["module"] not in seen
        for dep in row["imports"]:
            if dep.startswith("P196."):
                assert dep in seen
                edges.append({"from":row["module"],"to":dep})
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"}
        seen.add(row["module"])
    assert len(seen)==138 and len(edges)==234 and edges==DEPS["dependency_graph"]["edges"]
    reached=set();pending=list(DEPS["requested_roots"])
    while pending:
        name=pending.pop()
        if name in reached:continue
        assert name in current;reached.add(name)
        pending.extend(m for m in current[name]["direct_imports"] if m.startswith("P196."))
    assert reached==set(current)
    assert len(selection["source_authorities"])==16
    for target,authority in zip(MANIFEST["targets"],selection["source_authorities"]):
        assert authority["module"]==target["module"]
        assert authority["source"]==target["source"] and authority["audit"]==target["audit"]
        peer=canonical239_exact_json(authority["runtime_pin"],"exact whole source authority "+target["module"])
        next16_assertions(peer,authority["assertions"])
        assert authority["new_native_acceptance"] is False and authority["external_overlay_only"] is True

    old_manifest=canonical239_exact_json(selection["baseline"]["manifest"],"whole previously successful native8 manifest")
    old_ready=canonical239_exact_json(selection["baseline"]["READY"],"literal historical runtime10 READY")
    assert len(old_ready["modules"])==10 and old_manifest["targets"]==canonical239_exact_json(selection["baseline"]["selection"],"old exact eight selection")["targets"]
    key="next16_runtime122";assert key not in old_manifest["provenance"]
    layer=MANIFEST["provenance"][key]
    assert layer["schema"]=="P196_C316_NEXT16_RUNTIME122_ACTUAL_LAYER_V1"
    assert layer["selection"]==NEXT16_SELECTION_PIN and layer["READY"]==NEXT16_READY_PIN
    assert layer["baseline_manifest"]==selection["baseline"]["manifest"] and layer["baseline_READY"]==selection["baseline"]["READY"]
    assert layer["scope"]==scope
    controls_pin=layer["controls"]
    controls=canonical239_exact_json(controls_pin,"exact next16 controls")
    assert controls["schema"]=="P196_C316_NEXT16_RUNTIME122_CONTROLS_V1"
    assert controls["selection"]==NEXT16_SELECTION_PIN and controls["READY"]==NEXT16_READY_PIN
    assert controls["scope"]==scope and controls["targets"]==MANIFEST["targets"]
    assert controls["execution"]==MANIFEST["execution"] and controls["source_authorities"]==selection["source_authorities"]
    for name,pin in controls["selected"].items():
        raw=canonical239_exact_bytes(pin,"exact next16 "+name)
        if name in controls["complete_sources"]:assert raw.decode("utf-8")==controls["complete_sources"][name]
    for pin in controls["required_input_pins"]:
        canonical239_exact_bytes(pin,"next16 required exact input")
    conservation=canonical239_exact_json(controls["code_conservation"],"next16 complete code conservation")
    assert conservation["protected_old_function_count"]==70
    assert conservation["all70_old_function_bodies_literal"] is True
    assert conservation["proof_loop"]["bytes"]==3310
    assert conservation["proof_loop"]["sha256"]=="57eb567646f59dfd1fabed3f99ae82c394cfb71ffc4a162b9bd2e1d6e4724e10"
    assert controls["complete_sources"]["runner"].count(conservation["proof_loop"]["source"])==2
    data=canonical239_exact_json(layer["independent_DATA"],"genuine whole next16 controller DATA")
    assert data["all_checks_pass"] is True and type(data["check_count"]) is int and data["check_count"]>0
    assert data["whole_DATA"] is True
    assert data.get("genuine_independent_DATA") is True or (data.get("genuine_independent_review") is True and data.get("whole_DATA") is True)
    assert data["blocking_findings"]==[] and data["subject_corrections"]==[]
    reviewed=data.get("reviewed_output_pins") or data.get("output_pins")
    assert reviewed["selection"]==NEXT16_SELECTION_PIN and reviewed["READY"]==NEXT16_READY_PIN
    assert reviewed["controls"]==controls_pin and reviewed["code_conservation"]==controls["code_conservation"]
    for name,pin in controls["selected"].items():assert reviewed[name]==pin
    assert layer["selected_workflow_template"]==controls["selected"]["workflow_template"]
    assert MANIFEST["provenance"]["READY"]==NEXT16_READY_PIN
    assert MANIFEST["provenance"]["current_controls"]==controls_pin
    assert MANIFEST["provenance"]["source_inventory"]==NEXT16_SELECTION_PIN
    assert MANIFEST["provenance"]["scope"]==scope
    assert MANIFEST["provenance"]["selected_source_reviews"]==selection["source_authorities"]
    changed=["READY","current_controls","source_inventory","scope","selected_source_reviews"]
    assert set(layer["old_provenance_preimages"])==set(changed)
    recovered=dict(MANIFEST);recovered["provenance"]=dict(MANIFEST["provenance"])
    del recovered["provenance"][key]
    for name in changed:
        assert layer["old_provenance_preimages"][name]==old_manifest["provenance"][name]
        recovered["provenance"][name]=layer["old_provenance_preimages"][name]
    recovered["targets"]=old_manifest["targets"]
    recovered["execution"]=old_manifest["execution"]
    recovered["files"]=old_manifest["files"]
    assert recovered==old_manifest
    files={r["path"]:r for r in MANIFEST["files"]};assert len(files)==len(MANIFEST["files"])
    gate=selection["gate_directory"]
    assert next16_pin_identity(files[gate+"run_gate.py"],controls["selected"]["runner"])
    assert next16_pin_identity(files[gate+"target-registry.json"],controls["selected"]["registry"])
    assert next16_pin_identity(files[gate+"dependency-carriers.json"],NEXT16_READY_PIN)
    assert gate+"gate_manifest.json" not in files and selection["workflow_alias"] not in files
    aliases={gate+"run_gate.py",gate+"target-registry.json",gate+"dependency-carriers.json"}
    for row in old_manifest["files"]:
        if row["path"] not in aliases:assert files[row["path"]]==row
    for pin in [NEXT16_SELECTION_PIN,NEXT16_READY_PIN,controls_pin,controls["code_conservation"],layer["independent_DATA"],
                selection["baseline"]["manifest"],selection["baseline"]["READY"]]:
        assert next16_pin_identity(files[pin["path"]],pin)
    old_manifest_text=json.dumps(old_manifest,sort_keys=True)
    old_ready_text=json.dumps(old_ready,sort_keys=True)
    current_manifest,current_deps,current_targets=MANIFEST,DEPS,TARGETS
    try:
        MANIFEST,DEPS,TARGETS=old_manifest,old_ready,[r["module"] for r in old_manifest["targets"]]
        direct8_runtime10_source_repair_R1_binding()
    finally:
        MANIFEST,DEPS,TARGETS=current_manifest,current_deps,current_targets
    assert MANIFEST is current_manifest and DEPS is current_deps and TARGETS is current_targets
    assert json.dumps(old_manifest,sort_keys=True)==old_manifest_text
    assert json.dumps(old_ready,sort_keys=True)==old_ready_text
    save("next16-runtime122-binding.json",{"status":"EXACT122_ORIGINAL_SELECTION_AFTER_FULL_HISTORICAL_VALIDATION",
        "selection":NEXT16_SELECTION_PIN,"READY":NEXT16_READY_PIN,"controls":controls_pin,"independent_DATA":layer["independent_DATA"],
        "scope":scope,"actual_native8_independent_intake":selection["actual_native8_independent_intake"],
        "source_authorities":selection["source_authorities"],"accepted_source_rebuilds":0,"accepted_object_replays":0,
        "new_mathematical_acceptance_created":False,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED","p196":"UNRESOLVED"})


def next16_preflight():
    match((HERE/"gate_manifest.json").read_bytes(),
      {"bytes":(HERE/"gate_manifest.json").stat().st_size,"sha256":os.environ["P196_EXPECTED_MANIFEST_SHA256"]},"manifest")
    assert MANIFEST["base_commit"] is not None,"LAUNCH_BLOCKED: actual post-retry evidence base is missing"
    assert not DEPS["required_pending_modules"],"LAUNCH_BLOCKED: actual current-gate receipts missing for "+", ".join(DEPS["required_pending_modules"])
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    assert MANIFEST["verification_scope"]=="TARGET_ONLY"
    assert [r["module"] for r in MANIFEST["targets"]]==TARGETS
    assert sum(len(r["endpoints"]) for r in MANIFEST["targets"])==25
    registry=json.loads((HERE/"target-registry.json").read_text())
    assert registry["verification_scope"]=="TARGET_ONLY" and registry["active_registry_modified"] is False
    assert registry["modules"]==TARGETS and registry["roots"]==TARGETS
    assert registry["endpoints"]==[n for row in MANIFEST["targets"] for n in row["endpoints"]]
    assert registry["endpoint_modules"]=={n:row["module"] for row in MANIFEST["targets"] for n in row["endpoints"]}
    assert MANIFEST["canonical_active_integration"]=="BLOCKED_SEPARATE_GATE_REQUIRED"
    for pin in MANIFEST["files"]:
        path=ROOT/relative(pin["path"]);assert path.is_file() and not path.is_symlink(),pin["path"]
        match(path.read_bytes(),pin,pin["path"])
    match((ROOT/"AGENTS.md").read_bytes(),MANIFEST["policy"],"live policy snapshot")
    active_tree_unchanged()
    assert DEPS["status"]=="READY_EXACT_ORIGINAL_INPUTS" and DEPS["modules"] and DEPS["archives"],"LAUNCH_BLOCKED: accepted import bindings are incomplete"
    assert len(DEPS["reports"])==2 and {r["id"] for r in DEPS["reports"]}=={"original-full","incoming-original-full"} and len(DEPS["raw_intakes"])==9,"Exact runtime122 report and RAW projection required"
    assert DEPS["original_schema_adapter"]["native_proof_execution"] is False
    assert DEPS["original_schema_adapter"]["metadata_files"],"LAUNCH_BLOCKED: original legacy receipt metadata is missing"
    modules={r["module"]:r for r in DEPS["modules"]}
    assert len(modules)==len(DEPS["modules"])==DEPS["selected_module_count"]==122 and not set(TARGETS)&set(modules)
    target_toolchain_imports=sorted({m for r in MANIFEST["targets"] for m in r["imports"] if not m.startswith("P196.")})
    assert target_toolchain_imports==DEPS["target_source_toolchain_imports"]==[]
    fresh_roots=sorted({m for r in MANIFEST["targets"] for m in r["imports"] if m not in TARGETS and m not in {"Std","Lean"}})
    assert DEPS["fresh_import_roots"]==fresh_roots==DEPS["requested_roots"]
    assert len(DEPS["requested_roots"])==10
    assert DEPS["retained_original_restore_roots"]==[] and DEPS["conserved_original_restore_roots"]==[]
    assert sum(r["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT" for r in modules.values())==2
    assert sum(r["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS" for r in modules.values())==22
    assert sum(r["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="original_history_native_ledger" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="ISOLATED_ACCEPTANCE" for r in modules.values())==0
    assert sum(r["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED" for r in modules.values())==83
    assert sum(r["acceptance_kind"]=="LEGACY12_CACHED_ORIGINAL" for r in modules.values())==12
    assert sum(r["acceptance_kind"]=="HISTORICAL533_CACHED_ORIGINAL" for r in modules.values())==3
    direct8_runtime10_legacy_view()
    for row in modules.values():
        assert row["source"] and row["object"],"LAUNCH_BLOCKED: missing accepted source/object"
        if row["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT":
            assert row["trace"] and row["replay_key"] and row["report_id"],"LAUNCH_BLOCKED: missing original canonical binding"
            assert re.fullmatch(r"[0-9a-f]{64}",row["replay_key"])
        elif row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS":
            assert row["trace"] is None and row["replay_key"] is None
            assert row.get("raw_provenance"),"LAUNCH_BLOCKED: missing original raw receipt"
        elif row["acceptance_kind"]=="original_history_native_ledger":
            assert row["trace"] and row["replay_key"] and row["report_id"]
            assert row["original_custody_provider"]["proof_evidence_schema"]==row["acceptance_kind"]
            assert re.fullmatch(r"[0-9a-f]{64}",row["replay_key"])
        elif row["acceptance_kind"]=="ISOLATED_ACCEPTANCE":
            assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
            assert row["original_custody_provider"]["original_receipt_status"]=="ISOLATED_ACCEPTANCE"
        elif row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
            original=row["original_provider_row"]
            assert original["module"]==row["module"] and original["imports"]==row["direct_imports"]
            assert original["original_acceptance"]==row["original_acceptance"]
            for label in ["source","object"]:
                assert row[label]["bytes"]==original[label]["bytes"] and row[label]["sha256"]==original[label]["sha256"]
                assert isinstance(row[label]["bytes"],int) and row[label]["bytes"]>0
                assert re.fullmatch(r"[0-9a-f]{64}",row[label]["sha256"])
        elif row["acceptance_kind"] in {"LEGACY12_CACHED_ORIGINAL","HISTORICAL533_CACHED_ORIGINAL"}:
            assert row["trace"] is None and row["replay_key"] is None and row["report_id"] is None
            family=row["cached_original"]["family"]
            adapter=DEPS["cached_original_adapters"][family]
            assert row["module"] in adapter["modules"] and row["cached_original"]["plan"]==adapter["plan"]
            assert row["cached_original"]["independent_adapter_review"]==adapter["independent_review"]
            assert row["new_native_acceptance"] is False
            for label in ["source","object"]:
                assert type(row[label]["bytes"]) is int and row[label]["bytes"]>0
                assert re.fullmatch(r"[0-9a-f]{40}",row[label]["blob"])
                assert re.fullmatch(r"[0-9a-f]{64}",row[label]["sha256"])
        else:
            assert row["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE"
            assert row["trace"] and row["replay_key"] is None and row["compiled_import_provenance"]["separate_official_replay_claim"] is False
            assert re.fullmatch(r"[0-9a-f]{64}",row["computed_object_trace_key"])
    seen=set(modules)|{"Std","Lean"}
    for row in MANIFEST["targets"]:
        assert set(row["imports"])<=seen,"New target order must be topological"
        seen.add(row["module"])
    parser=source_parser()
    for row in MANIFEST["targets"]:
        assert not (ROOT/"lean"/(row["module"].replace(".","/")+".lean")).exists(),"Target must remain excluded checkpoint source"
        for label in ["source","audit"]:
            raw=(ROOT/relative(row[label]["path"])).read_bytes();match(raw,row[label],row["module"]+" "+label)
            text=raw.decode("utf-8");clean=parser.strip(text)
            assert not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),row["module"]+" "+label
        text=(ROOT/relative(row["source"]["path"])).read_text()
        assert parser.imports(text)==row["imports"]
        audit=(ROOT/relative(row["audit"]["path"])).read_text()
        assert parser.imports(audit)==[row["module"]]
        assert re.findall(r"(?m)^#print axioms\s+([\w.]+)\s*$",audit)==row["endpoints"]
        assert len(re.findall(r"(?m)^example\b",audit))==len(row["endpoints"])
    assert not WORK.exists(),"Fresh isolated object overlay required"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"endpoint_count":25,"canonical_active_tree_changed":False,
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})

def next16_restore():
    reports={r["id"]:accepted_report(r) for r in DEPS["reports"]}
    for pin in DEPS["raw_intakes"]:
        raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"original raw intake "+pin["id"])
        dest=OUT/"original-raw-intakes"/(pin["id"]+".json");dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
    adapter_pin=DEPS["original_schema_adapter"]["pin"];adapter_path=ROOT/relative(adapter_pin["path"])
    match(adapter_path.read_bytes(),adapter_pin,"original provider schema adapter")
    adapter_spec=importlib.util.spec_from_file_location("r94_original_provider_schema_adapter",adapter_path)
    adapter=importlib.util.module_from_spec(adapter_spec);adapter_spec.loader.exec_module(adapter)
    schema_context=next16_original_context(adapter,reports)
    parser=source_parser();bindings={r["module"]:r for r in DEPS["modules"]}
    cached_payloads,cached_receipts=next16_cached_pairs(parser)
    cache_rows={m:r for m,r in bindings.items() if r["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE"}
    if cache_rows:
        assert DEPS["original_cache_provenance"] is not None
        compiled_context=original_cache_context(reports,bindings)
    else:
        assert DEPS["original_cache_provenance"] is None
        compiled_context={}
        save("cache-validation-scope.json",{"status":"NOT_APPLICABLE","selected_compiled_cache_modules":[],
          "reason":"The exact selected dependency closure contains no compiled-cache rows."})
    requested=set(DEPS["requested_roots"]);selected={};pending=sorted(requested)
    payloads={};provenance={};external=set()
    while pending:
        module=pending.pop()
        if module in selected: continue
        assert module in bindings,"LAUNCH_BLOCKED: no accepted binding for "+module
        row=bindings[module]
        if row["acceptance_kind"] in {"LEGACY12_CACHED_ORIGINAL","HISTORICAL533_CACHED_ORIGINAL"}:
            assert module in cached_payloads and module in cached_receipts
            source,object_data=cached_payloads[module]
            source_pin,object_pin=row["source"],row["object"]
            match(source,source_pin,module+" cached original source")
            match(object_data,object_pin,module+" cached original object")
            assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()==source_pin["blob"]
            assert hashlib.sha1(b"blob "+str(len(object_data)).encode()+b"\0"+object_data).hexdigest()==object_pin["blob"]
        elif row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            source,source_pin=schema_context.read(row,"source")
            object_data,object_pin=schema_context.read(row,"object")
            match(source,row["source"],module+" legacy original source")
            match(object_data,row["object"],module+" legacy original object")
            match(source,source_pin,module+" resolved legacy original source")
            match(object_data,object_pin,module+" resolved legacy original object")
        else:
            source,source_pin=read_member(row["source"])
            object_data,object_pin=read_member(row["object"])
        trace=None;trace_pin=None;digest=None;raw_receipt=None;compiled_receipt=None;schema_receipt=None
        if row["acceptance_kind"]=="ORIGINAL_CANONICAL_REPORT":
            trace,trace_pin=read_member(row["trace"])
            report=reports[row["report_id"]]
            assert report["source_modules_sha256"][module]==sha(source)
            assert report["phases"]["kernel_replay"]["accepted_module_keys"][module]==row["replay_key"]
            digest=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            assert digest==row["replay_key"],module+" original accepted key mismatch"
        elif row["acceptance_kind"]=="ORIGINAL_COMPILED_IMPORT_CACHE":
            assert row["replay_key"] is None and module in compiled_context
            trace,trace_pin=read_member(row["trace"])
            computed=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            assert computed==row["computed_object_trace_key"]==compiled_context[module]["computed_object_trace_key"]
            compiled_receipt=compiled_context[module]
        elif row["acceptance_kind"]=="original_history_native_ledger":
            trace,trace_pin=read_member(row["trace"])
            digest=hashlib.sha256(TOOLCHAIN.encode()+object_data+trace).hexdigest()
            schema_receipt=schema_context.bind(row,source,object_data,trace,digest)
        elif row["acceptance_kind"]=="ISOLATED_ACCEPTANCE":
            schema_receipt=schema_context.bind(row,source,object_data,None,None)
            raw_receipt=schema_receipt
        elif row["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED":
            schema_receipt=schema_context.bind(row,source,object_data,None,None)
            assert schema_receipt["status"]=="passed" and schema_receipt["acceptance_kind"]=="LEGACY_ORIGINAL_ACCEPTED"
            assert schema_receipt["module"]==module and schema_receipt["original_record_matched"] is True
            assert schema_receipt["original_trace_key_retained"] is True and schema_receipt["trace_restored"] is False
            assert schema_receipt["source_recompiled"] is False and schema_receipt["object_replayed"] is False
        elif row["acceptance_kind"] in {"LEGACY12_CACHED_ORIGINAL","HISTORICAL533_CACHED_ORIGINAL"}:
            raw_receipt=cached_receipts[module];schema_receipt=raw_receipt
            assert raw_receipt["status"]=="passed" and raw_receipt["module"]==module
            assert raw_receipt["acceptance_kind"]==row["acceptance_kind"]
            assert raw_receipt["source_recompiled"] is False and raw_receipt["object_replayed"] is False
            assert raw_receipt["new_native_acceptance"] is False and raw_receipt["trace_restored"] is False
        else:
            assert row["acceptance_kind"]=="RAW_OFFICIAL_CHECKER_RECEIPTS"
            assert row["trace"] is None and row["replay_key"] is None
            raw_receipt=original_raw_binding(row,source,object_data)
        imports=parser.imports(source.decode("utf-8"))
        assert imports==row["direct_imports"],module
        for dep in imports:
            if dep.startswith("P196."):
                assert dep not in TARGETS,"An accepted import cannot depend on a new target"
                assert dep in bindings,"LAUNCH_BLOCKED: unbound transitive import "+dep
                pending.append(dep)
            else:
                assert dep.split(".")[0] in {"Init","Lean","Std"},dep
                external.add(dep)
        selected[module]=row;payloads[module]=(source,object_data,trace)
        provenance[module]={"source":source_pin,"object":object_pin,"original_trace":trace_pin,
          "direct_imports":imports,"original_report_id":row.get("report_id"),"original_accepted_key":digest,
          "acceptance_kind":row["acceptance_kind"],"original_raw_receipt":raw_receipt,
          "original_compiled_cache_provenance":compiled_receipt,"original_schema_binding":schema_receipt,
          "source_recompiled":False,"object_replayed":False}
    assert set(selected)==set(bindings),"Only the exact reachable accepted closure may be supplied"
    save("selected-dependency-intake.json",{"status":"EXACT_ORIGINAL_BYTES_VALIDATED_BEFORE_RESTORE","requested_roots":sorted(requested),
      "selected_modules":sorted(selected),"module_bindings":provenance,"toolchain_imports":sorted(external),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"replay_ledger_written":False})
    for module,(source,object_data,trace) in payloads.items():
        paths=[(module_path(SOURCES,module,".lean"),source),(module_path(OBJECTS,module,".olean"),object_data)]
        if trace is not None: paths.append((module_path(OUT/"original-trace-evidence",module,".trace"),trace))
        for path,data in paths:
            assert not path.exists(),str(path);path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    for row in DEPS["reports"]:
        dest=OUT/"original-reports"/(row["id"]+".json");dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/relative(row["path"]),dest)
    for row in MANIFEST["targets"]:
        dest=module_path(SOURCES,row["module"],".lean");assert not dest.exists()
        dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/relative(row["source"]["path"]),dest)
    check_dependencies()
    save("import-intake.json",{"status":"passed","verification_scope":"TARGET_ONLY","selected_modules":sorted(selected),
      "selected_bindings_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"lake_companions_created":False,"replay_ledger_written":False})

def next16_verify():
    sysroot=runtime();active_tree_unchanged();environment=proof_environment()
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    identity=json.loads((OUT/"official-checker-identity.json").read_text())
    assert identity["source_commit"]==CHECKER_COMMIT and identity["toolchain"]==TOOLCHAIN
    assert sha(executable.read_bytes())==identity["executable_sha256"]
    lean=str(sysroot/"bin/lean")
    accepted=[]
    for row in MANIFEST["targets"]:
        module=row["module"];name=row["name"]
        source=module_path(SOURCES,module,".lean");object_path=module_path(OBJECTS,module,".olean")
        match(source.read_bytes(),row["source"],module+" new source")
        assert not object_path.exists(),"Target object must be newly compiled in this attempt"
        object_path.parent.mkdir(parents=True,exist_ok=True)
        check_dependencies()
        run("compile-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(SOURCES),"-o",str(object_path),str(source)],cwd=SOURCES,environment=environment)
        match(source.read_bytes(),row["source"],module+" source after compilation")
        assert object_path.is_file() and not object_path.is_symlink()
        object_pin={"bytes":object_path.stat().st_size,"sha256":sha(object_path.read_bytes())}
        check_dependencies()
        run("official-replay-"+name,[str(executable),module],cwd=SOURCES,environment=environment)
        match(object_path.read_bytes(),object_pin,module+" same-object official replay")
        check_dependencies()
        AUDITS.mkdir(parents=True,exist_ok=True)
        audit_source=AUDITS/("Audit_"+name+".lean")
        shutil.copyfile(ROOT/relative(row["audit"]["path"]),audit_source)
        match(audit_source.read_bytes(),row["audit"],module+" exact imported audit")
        audit_object=AUDITS/("Audit_"+name+".olean")
        log=run("imported-type-audit-"+name,[lean,"-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false",
          "--root="+str(AUDITS),"-o",str(audit_object),str(audit_source)],cwd=SOURCES,environment=environment)
        observed=audit_axioms(log,row["endpoints"])
        match(source.read_bytes(),row["source"],module+" source after imported audit")
        match(object_path.read_bytes(),object_pin,module+" same object after imported audit")
        check_dependencies()
        assert sha(executable.read_bytes())==identity["executable_sha256"]
        receipt_files={}
        for stage in ["compile-","official-replay-","imported-type-audit-"]:
            for suffix in [".json",".log"]:
                path=OUT/(stage+name+suffix)
                receipt_files[path.name]={"bytes":path.stat().st_size,"sha256":sha(path.read_bytes())}
        result={"status":"passed","verification_scope":"TARGET_ONLY","module":module,
          "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],
          "source":row["source"],"object":object_pin,"endpoints":row["endpoints"],"observed_axioms":observed,
          "official_checker":identity,"actual_stage_receipts":receipt_files,"same_object_preserved":True,
          "imported_audit_source":row["audit"],"audit_object":{"bytes":audit_object.stat().st_size,"sha256":sha(audit_object.read_bytes())},
          "original_dependency_intake_sha256":sha((OUT/"selected-dependency-intake.json").read_bytes()),
          "canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED","target_lake_trace":None,
          "canonical_accepted_module_key":None,"accepted_dependency_rebuilds":0,"accepted_dependency_replays":0}
        save("acceptance-"+name+".json",result);accepted.append(result)
    active_tree_unchanged();check_dependencies()
    assert [r["module"] for r in accepted]==TARGETS and sum(len(r["endpoints"]) for r in accepted)==25
    save("acceptance.json",{"status":"passed","verification_scope":"TARGET_ONLY","source_commit":os.environ["GITHUB_SHA"],
      "base":MANIFEST["base_commit"],"targets":TARGETS,"modules":accepted,"endpoint_count":25,
      "fresh_target_compilations":16,"fresh_target_official_replays":16,"explicit_imported_type_audits":25,
      "fresh_target_imported_audit_processes":16,"explicit_imported_type_examples":25,
      "theorem_endpoints":18,"relocated_definition_endpoints":7,"relocated_definition_new_theorem_credit":0,
      "full_explicit_audit_arguments":248,
      "canonical_verifier_invoked":False,"canonical_active_integration":"BLOCKED_SEPARATE_GATE_REQUIRED",
      "accepted_dependency_rebuilds":0,"accepted_dependency_replays":0,"p196":"UNRESOLVED"})

def next16_collect():
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"dependency-carriers.json",HERE/"target-registry.json",
      ROOT/"AGENTS.md",ROOT/"tools/lean_source.py",ROOT/"tools/verify.py",
      ROOT/".github/workflows/serotine94-ten-seventeen-one.yml"]
    controls.extend(ROOT/relative(row["path"]) for row in DEPS["raw_intakes"])
    for spec in DEPS["cached_original_adapters"].values():
        controls.extend(ROOT/relative(spec[label]["path"]) for label in ["source","runtime_source","plan","independent_review","metadata"] if label in spec)
    controls.append(ROOT/relative(DEPS["original_schema_adapter"]["pin"]["path"]))
    controls.extend(ROOT/relative(row["path"]) for row in DEPS["original_schema_adapter"]["metadata_files"])
    controls.extend(ROOT/relative(DEPS["legacy_original_view"][role]["path"]) for role in ["descriptor","manifest"])
    if DEPS["original_cache_provenance"] is not None:
        controls.extend(ROOT/relative(row["path"]) for row in DEPS["original_cache_provenance"]["files"])
    controls.extend(ROOT/relative(row[label]["path"]) for row in MANIFEST["targets"] for label in ["source","audit"])
    for path in controls:
        if path.is_file() and not path.is_symlink():
            destination=OUT/"actual-controls"/path.relative_to(ROOT)
            destination.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,destination)
    executable=ROOT/"lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    omission={"status":"DUPLICATE_TOOLING_EXECUTABLE_NOT_COPIED","expected_source_commit":CHECKER_COMMIT,
      "identity_receipt":"official-checker-identity.json","build_log":"official-checker-build.log",
      "mathematical_files_omitted":[],"scope":"Only duplicate official checker executable bytes are omitted."}
    if executable.is_file(): omission.update(binary_bytes=executable.stat().st_size,binary_sha256=sha(executable.read_bytes()))
    else: omission["status"]="TOOLING_EXECUTABLE_NOT_AVAILABLE"
    save("tooling-byte-omission.json",omission)
    if (OUT/"selected-dependency-intake.json").exists():
        try:
            intake=check_dependencies();active_tree_unchanged()
            save("import-postcheck.json",{"status":"passed","selected_modules":intake["selected_modules"],
              "verification_scope":"TARGET_ONLY","canonical_active_tree_changed":False})
        except Exception as exc:
            save("import-postcheck.json",{"status":"failed","error":str(exc)})
            for path in list(OUT.glob("acceptance*.json")):
                path.rename(path.with_name(path.stem+"-invalidated.json"))
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
      for p in sorted(OUT.rglob("*")) if p.is_file() and not p.is_symlink() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"verification_scope":"TARGET_ONLY",
      "mathematical_acceptance_present":(OUT/"acceptance.json").exists(),"p196":"UNRESOLVED"}),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("stage",choices=["preflight","restore","official_checker","verify","collect"])
    args=parser.parse_args()
    try:
        next16_runtime122_binding()
        {"preflight":next16_preflight,"restore":next16_restore,"official_checker":official_checker,
         "verify":next16_verify,"collect":next16_collect}[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc),"verification_scope":"TARGET_ONLY"})
        raise
