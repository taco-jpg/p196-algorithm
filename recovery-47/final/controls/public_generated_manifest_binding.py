"""Exact public generated-output bindings after initial map reconciliation.

The caller captures every source/output body and invokes unchanged generators.
This module invokes no command. It handles one explicitly selected output
family at a time, preserving all prior map records and their complete inverse.
Catalog CSV length uses the unchanged public three-correction size solver.
"""
import copy

CATALOG = (
    "docs/catalog/files.csv", "docs/catalog/sources.json",
    "docs/catalog/projects.json", "docs/catalog/archives.csv.gz",
    "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/catalog/audits.json", "docs/catalog/endpoints.csv",
    "docs/RESEARCH_INDEX.md", "docs/DRAFT_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
    "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
)
REFERENCES = (
    "docs/audit/reference_audit.json",
    "docs/audit/external_links.tsv",
    "docs/audit/checkpoint_inventory.tsv",
)
CHECKPOINTS = (
    "docs/audit/checkpoint_audit.json",
    "docs/audit/frozen_source_map.tsv",
)
FAMILIES = {"catalog": CATALOG, "references": REFERENCES, "checkpoints": CHECKPOINTS}
COMPRESSED = "docs/catalog/archives.csv.gz"
CSV_PATH = "docs/catalog/files.csv"


def capture(raw_map, baseline, family, priors, context, read_original_blob,
            core, B, L, migration, A):
    """Bind exact beforeimages from the actual caller's bounded output capture."""
    core.need(family in FAMILIES and set(priors) == set(FAMILIES[family]),
              "Exact generated family domain")
    core.need(migration._GENERATED_COMPRESSED == {COMPRESSED},
              "Original compressed-output restoration exception changed")
    paths = FAMILIES[family]
    v = core.view(raw_map, B, L, baseline, [], paths)
    owners, reverse = core.original_owners(v, baseline, [])
    sources = []
    for path in paths:
        item = priors[path]
        core.need(set(item) == {"body", "mode"} and type(item["body"]) is bytes
                  and item["mode"] == "100644"
                  and len(item["body"]) <= core.MAX_MANIFEST_BYTES,
                  "Exact generated prior body/mode")
        prior = item["body"]
        if path in reverse:
            original_path = reverse[path]
            expected = baseline[original_path]
            core.need(expected["mode"] == "100644", "Generated baseline mode")
            m, e = v["moves"].get(original_path), v["edits"].get(path)
            old_move = v["picked"][m["key"]] if m else None
            old_edit = v["picked"][e["key"]] if e else None
            for row in (old_move, old_edit):
                if row is not None:
                    core.need(row.get("old_blob") == expected["git_blob"]
                              and row.get("new_blob") == L.ident(prior)["git_blob"],
                              "Generated beforeimage differs from existing owner")
                    core.need(row.get("immutable", False) is False
                              and row.get("reference_policy") != "historical",
                              "Frozen generated owner cannot be rewritten")
            if m is None and e is None:
                core.need(L.ident(prior)["git_blob"] == expected["git_blob"],
                          "Undeclared generated beforeimage edit")
            original = read_original_blob(expected["git_blob"])
            core.need(type(original) is bytes and len(original) == expected["bytes"]
                      and L.ident(original)["git_blob"] == expected["git_blob"],
                      "Complete original generated payload")
            if path == COMPRESSED:
                old_hunks = None
            elif original == prior:
                core.need(old_edit is None, "Stale generated baseline edit")
                old_hunks = []
            else:
                core.need(old_edit is not None, "Generated baseline edit owner missing")
                old_hunks = copy.deepcopy(old_edit.get("content_edits"))
                if old_hunks is None:
                    old_hunks = A.exact_text_hunks(original, prior)
                core.need(L.forward(original, old_hunks) == prior
                          and migration.restore_edits(prior, old_hunks) == original,
                          "Complete existing generated text inverse")
            sources.append({
                "path": path, "original_path": original_path,
                "original": original, "prior": prior, "mode": "100644",
                "move": old_move, "move_key": m["key"] if m else None,
                "edit": old_edit, "edit_key": e["key"] if e else None,
                "new_file": None, "new_file_key": None,
                "old_hunks": old_hunks,
            })
        else:
            core.need(path in v["additions"], "Generated output has no current owner")
            a = v["additions"][path]
            core.need(a["mode"] == "100644" and a["blob"] == L.ident(prior)["git_blob"],
                      "Existing generated addition beforeimage")
            sources.append({
                "path": path, "original_path": None, "original": None,
                "prior": prior, "mode": "100644", "move": None,
                "move_key": None, "edit": None, "edit_key": None,
                "new_file": v["picked"][a["key"]], "new_file_key": a["key"],
                "old_hunks": None,
            })
    current_context = copy.deepcopy(context)
    current_context["map_before"] = L.ident(raw_map)
    return {"family": family, "paths": paths, "map": raw_map,
            "context": current_context, "sources": sources,
            "counts": v["counts"], "prior_output_pins": {
                s["path"]: {"identity": L.ident(s["prior"]), "mode": s["mode"]}
                for s in sources}}


def compose(state, finals, core, B, L, migration, A):
    core.need(set(finals) == set(state["paths"])
              and all(type(x) is bytes and len(x) <= core.MAX_MANIFEST_BYTES
                      for x in finals.values()),
              "Exact complete generated afterimage domain")
    replacements, appends, patches = {}, {c: [] for c in core.COLLECTIONS}, []
    for source in state["sources"]:
        path, original, prior = source["path"], source["original"], source["prior"]
        final = finals[path]
        if final == prior:
            continue
        if original is None:
            if path == COMPRESSED:
                patch = {"path": path, "prior_to_current": A.binary_delta(prior, final, L),
                         "whole_forward_inverse": True}
            else:
                changes = A.exact_text_hunks(prior, final)
                core.need(L.forward(prior, changes) == final
                          and migration.restore_edits(final, changes) == prior,
                          "Generated addition whole text inverse")
                patch = {"path": path, "prior": L.ident(prior), "current": L.ident(final),
                         "prior_to_current": changes, "whole_forward_inverse": True}
            after = copy.deepcopy(source["new_file"])
            after["blob"] = L.ident(final)["git_blob"]
            if "sha256" in after:
                after["sha256"] = L.ident(final)["sha256"]
            if "bytes" in after:
                after["bytes"] = len(final)
            after = core.followup(after, state["context"], prior, final, patch, L,
                                  kind="generated-existing-addition")
            replacements[source["new_file_key"]] = after
        else:
            core.need(final != original,
                      "Generated baseline reversion requires explicit edit-row removal")
            if path == COMPRESSED:
                patch = {
                    "path": path, "original_path": source["original_path"],
                    "original_to_current": A.binary_delta(original, final, L),
                    "prior_to_current": A.binary_delta(prior, final, L),
                    "restoration_contract": (
                        "The unchanged public consumer restores the exact original Git blob "
                        "for its sole named generated compressed output."),
                    "whole_forward_inverse": True,
                }
                hunks = None
            else:
                hunks, patch = core.forward_inverse(
                    original, prior, final, source["old_hunks"], L, migration, A)
                patch.update(path=path, original_path=source["original_path"])
            if source["move"] is not None:
                after = core.updated_baseline_row(
                    source["move"], final, path, path, hunks, L)
                if hunks is None:
                    after.pop("content_edits", None)
                after = core.followup(after, state["context"], prior, final, patch, L,
                                      kind="generated-baseline-move")
                replacements[source["move_key"]] = after
            before = source["edit"]
            after = copy.deepcopy(before) if before is not None else {
                "path": path, "old_blob": L.ident(original)["git_blob"],
                "old_sha256": L.ident(original)["sha256"], "old_bytes": len(original),
                "old_mode": "100644", "new_mode": "100644",
                "reason": "Bind the exact public generated output with its original baseline inverse.",
            }
            after = core.updated_baseline_row(after, final, path, path, hunks, L)
            after["new_sha256"], after["new_bytes"] = L.ident(final)["sha256"], len(final)
            if hunks is None:
                after.pop("content_edits", None)
            else:
                after["content_edits"] = hunks
            after = core.followup(after, state["context"], prior, final, patch, L,
                                  kind="generated-baseline-edit")
            if before is None:
                appends["edits"].append(after)
            else:
                replacements[source["edit_key"]] = after
        patches.append(patch)
    after, evidence = core.splice_records(state["map"], replacements, appends, B, L)
    return {"map": after, "map_evidence": evidence, "finals": dict(finals),
            "payload_patches": patches, "family": state["family"],
            "before_output_pins": state["prior_output_pins"],
            "after_output_pins": {p: {"identity": L.ident(b), "mode": "100644"}
                                  for p, b in finals.items()},
            "map_written": False, "native_acceptance": False,
            "public_validator_result": None}


def close_family(state, actual_finals, generator_source, core, B, L, migration, A):
    """Pure family binding; no additional render or process is invoked here."""
    first = compose(state, actual_finals, core, B, L, migration, A)
    if state["family"] != "catalog":
        first["size_corrections"] = []
        first["post_render_output_changes"] = []
        return first
    fields = A.fields_from_generator(generator_source)
    core.need(A.MAX_CORRECTIONS == 3, "Existing public CSV correction bound changed")

    def compose_csv(csv):
        finals = dict(actual_finals)
        finals[CSV_PATH] = csv
        return compose(state, finals, core, B, L, migration, A)

    csv, solved, attempts, delta = A.solve_size(
        actual_finals[CSV_PATH], fields, core.MAP_PATH, first["map"], compose_csv)
    result = solved if solved is not None else first
    core.need(result["finals"][CSV_PATH] == csv
              and all(result["finals"][p] == actual_finals[p]
                      for p in CATALOG if p != CSV_PATH),
              "Catalog correction escaped its sole map-size cell")
    actual_size, _, _, _ = A.csv_size_cell(csv, fields, core.MAP_PATH)
    core.need(actual_size == len(result["map"]), "Exact final CSV/map-length fixed point")
    result["size_corrections"] = attempts
    result["post_render_output_changes"] = delta
    result["catalog_render_called_by_binder"] = False
    result["all_other_generated_bytes_literal"] = True
    return result
