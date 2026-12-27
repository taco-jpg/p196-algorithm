def future_original_closure_binding():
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

