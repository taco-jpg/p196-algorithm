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
