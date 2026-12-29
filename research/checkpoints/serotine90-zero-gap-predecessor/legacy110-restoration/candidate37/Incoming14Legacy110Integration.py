"""NOT_EXECUTED integration adapter for the pinned current native controller.

Call after all existing modern37 donor/custody gates and before target setup.
The caller retains its unchanged runtime, checker, command and acceptance gates.
"""
import json
from Incoming14Legacy110Restore import exact, restore_authenticated_legacy

EXPECTED_MERGE = {"git_blob":"bc71a464f6811943667226767b0a666f42dd0192","sha256":"abf56518e001cdd86521918dd5605a4de7aac317974b4cdcb281e790971616fb","bytes":299281}

def integrate_legacy_restore(plan_path, merge_path, legacy_donor, modern_donor,
                             lib, out, manifest, restored_rows, protected, result, write_json):
    merge_raw = merge_path.read_bytes()
    exact(merge_raw, EXPECTED_MERGE, "frozen exact146 provider merge")
    merge = json.loads(merge_raw)
    if manifest["providers"] != merge["providers"]:
        raise RuntimeError("Native provider scope does not equal the exact146 merge")
    modern = merge["providers"][:37]
    if [x["module"] for x in restored_rows] != [x["module"] for x in modern]:
        raise RuntimeError("The original37 restoration gates have not completed exactly")
    admission = restore_authenticated_legacy(plan_path, legacy_donor, modern_donor,
                                              lib, out / "accepted-sources",
                                              out / "LEGACY110_RAW_RESTORATION.json")
    restored_rows.extend(admission["restored_rows"])
    protected.extend(admission["protected"])
    if len(restored_rows) != 146 or len({x["module"] for x in restored_rows}) != 146:
        raise RuntimeError("Merged native custody is incomplete or duplicated")
    result["legacy110_raw_restoration"] = {
        "report": admission["report"], "legacy_pairs_authenticated": 110,
        "additional_pairs_restored": 109, "exact_overlap": admission["overlaps"],
        "accepted_provider_compilations": 0, "accepted_provider_replays": 0}
    result["accepted_providers"] = restored_rows
    write_json(out / "RESTORED_PROVIDERS.json", restored_rows)
    return admission
