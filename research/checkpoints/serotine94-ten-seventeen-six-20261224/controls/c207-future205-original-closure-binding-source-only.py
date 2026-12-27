def future_original_closure_binding():
    expected = {
        "basis_ready": {
            "path": "research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c205-next72-selected-READY.json",
            "blob": "ce359cfe2785c4ba238dfa4a1dde827025432174",
            "bytes": 5767260,
            "sha256": "2427f86aa53a1af0ae1ecac4c0f017bb1c34c75d60d2412a8fa1dc2e857f28ff"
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
    basis = original_json(expected["basis_ready"], "literal current200 original basis")
    prior = original_json(expected["historical_five_provider"], "whole reviewed historical five provider")
    custody = original_json(expected["original_custody_review"], "independent original custody54")
    rebase = original_json(expected["rebase_review"], "independent current200 rebase37")
    assert custody["all_checks_pass"] is True and rebase["all_checks_pass"] is True
    assert len(basis["modules"]) == 200 and len(basis["archives"]) == 22 and len(basis["raw_intakes"]) == 12
    assert basis["reports"] == []
    assert DEPS["modules"] == basis["modules"] + prior["missing_original_rows"]
    assert DEPS["archives"] == basis["archives"] + prior["missing_archives"]
    assert DEPS["raw_intakes"] == basis["raw_intakes"] + prior["missing_raw_intakes"]
    assert DEPS["reports"] == prior["missing_canonical_reports"]
    assert DEPS["original_schema_adapter"] == basis["original_schema_adapter"]
    assert len(prior["missing_original_rows"]) == 5
    assert len(prior["missing_archives"]) == 4 and len(prior["missing_raw_intakes"]) == 3
    assert len(prior["missing_canonical_reports"]) == 1
    assert DEPS["conserved_original_restore_roots"] == basis["requested_roots"]
    assert len(DEPS["conserved_original_restore_roots"]) == 20
    assert DEPS["retained_original_restore_roots"] == basis["retained_original_restore_roots"]
    assert DEPS["requested_roots"] == ["P196.Agent104P620Witness.PalindromeBridge","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Nongrowth.FiveFourteenIncoming","P196.Direct196Nongrowth.FiveGrowingTerminalProduct","P196.Direct196Nongrowth.FiveSixTwoElevenActualHistory","P196.Direct196Nongrowth.OneEightTenElevenIncoming","P196.Direct196Nongrowth.OneThreeSevenTerminalCounterexample","P196.Direct196Nongrowth.OneThreeTenTerminalCounterexamples","P196.Direct196Nongrowth.OneZeroElevenTwoIncoming","P196.Direct196Nongrowth.StrongFourNineTerminalProduct","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineSmallIncomingObstructions","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound","P196.Direct196Nongrowth.ThirdElevenTerminalCarry","P196.Direct196Nongrowth.ThirdFourteenTerminalObstruction","P196.Direct196Nongrowth.ThirdThirteenTerminalCarry","P196.Direct196Nongrowth.ThirdTwelveTerminalCarry","P196.Direct196Nongrowth.TwoOneTwoSixIncoming","P196.Direct196Nongrowth.TwoSeventeenSmallIncoming","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.ZeroGapASecondActual","P196.Foundations.LychrelDigitSums"]
    assert DEPS["requested_roots"] == sorted(set(DEPS["conserved_original_restore_roots"]) | set(DEPS["fresh_import_roots"]) | set(DEPS["retained_original_restore_roots"]))
    additions = {row["module"]: row for row in prior["missing_original_rows"]}
    raw_names = ["P196.Prefix10171.Branch1279.PhysicalTransport","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineNineNineElevenIncoming","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineSmallIncomingObstructions","P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound"]
    assert [row["module"] for row in prior["missing_original_rows"] if row["acceptance_kind"] == "RAW_OFFICIAL_CHECKER_RECEIPTS"] == raw_names
    canonical_rows = [row for row in prior["missing_original_rows"] if row["acceptance_kind"] == "ORIGINAL_CANONICAL_REPORT"]
    assert len(canonical_rows) == 1 and canonical_rows[0]["module"] == "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
    assert canonical_rows[0]["report_id"] == "original-full"
    intake_pins = {row["id"]: row for row in DEPS["raw_intakes"]}
    assert len(intake_pins) == len(DEPS["raw_intakes"]) == 15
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
         ["P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoSevenSevenFourthBound"])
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
        assert cohort["selected_members_in_this_proposal"] == chosen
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
    assert prior["c70_complete_cohort"]["historical_root_independent_review_field"] is None
    binding = {
        "status": "EXACT_CURRENT200_AND_FIVE_HISTORICAL_ORIGINALS_BOUND",
        "input_pins": expected,
        "selected_new_RAW_modules": raw_names,
        "canonical_original_module": canonical_rows[0]["module"],
        "complete_canonical_report_pin": DEPS["reports"][0],
        "whole_branch89_intake": branch,
        "whole_original_pair_globals": whole_globals,
        "historical_c70_root_review_remains_null": True,
        "requested_roots": DEPS["requested_roots"],
        "conserved_current200_roots": DEPS["conserved_original_restore_roots"],
        "fresh_import_roots": DEPS["fresh_import_roots"],
        "selected_original_modules": 205,
        "accepted_dependency_rebuilds": 0,
        "accepted_dependency_replays": 0,
        "new_acceptance_credit": 0
    }
    save("future-original-five-context-binding.json", binding)
    return binding

