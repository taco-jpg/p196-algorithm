"""Public, exact physical-manifest reconciliation primitives.

This module changes correspondence metadata only. Callers supply authenticated
public Git trees, exact diagnostic rows and byte readers. It has no network,
subprocess, native, private-controller, ref or publication entry point.
The original physical_migration validator and the three public preservation
libraries are supplied unchanged by the reviewed caller.
"""
import copy
import itertools

MAX_MANIFEST_BYTES = 100663296
BASE_COMMIT = "517b895d18591aaa1fb7730d1e016de89cc23153"
MAP_PATH = "docs/history/physical_migration.json"
COLLECTIONS = ("moves", "edits", "new_files")
MODES = frozenset(("100644", "100755"))


def need(ok, message):
    if not ok:
        raise ValueError(message)


def safe_name(name):
    need(isinstance(name, str) and name and not name.startswith("/")
         and "\\" not in name and "\0" not in name
         and all(part not in ("", ".", "..") for part in name.split("/")),
         "Unsafe repository path")
    return name


def same_tuple(left, right):
    return all(left.get(k) == right.get(k)
               for k in ("mode", "type", "git_blob", "bytes"))


def typed_tree(tree):
    need(isinstance(tree, dict) and tree, "Complete typed tree required")
    for path, entry in tree.items():
        safe_name(path)
        need(isinstance(entry, dict) and entry.get("type") == "blob"
             and entry.get("mode") in MODES
             and isinstance(entry.get("git_blob"), str)
             and len(entry["git_blob"]) == 40
             and all(c in "0123456789abcdef" for c in entry["git_blob"])
             and type(entry.get("bytes")) is int and entry["bytes"] >= 0,
             "Unsupported tree tuple: " + path)


def verify_extensions(inspected, current, stages):
    """Replay exact public additions, modifications and literal relocations."""
    typed_tree(inspected)
    typed_tree(current)
    replay = dict(inspected)
    versions = []
    for number, stage in enumerate(stages):
        need(isinstance(stage, dict) and isinstance(stage.get("operations"), list)
             and stage["operations"], "Empty or malformed public extension")
        need(isinstance(stage.get("source_commit"), str)
             and isinstance(stage.get("target_commit"), str)
             and len(stage["source_commit"]) == len(stage["target_commit"]) == 40,
             "Extension requires exact commit selectors")
        if number:
            need(stages[number - 1]["target_commit"] == stage["source_commit"],
                 "Public extension commit chain")
        seen = set()
        for op in stage["operations"]:
            path = safe_name(op.get("path"))
            need(path not in seen and path != MAP_PATH, "Duplicate/self-map extension")
            seen.add(path)
            need(op.get("operation") in ("A", "M", "R"), "No implicit public deletion")
            before, after = op.get("before"), op.get("after")
            typed_tree({path: after})
            if op["operation"] == "R":
                destination = safe_name(op.get("destination"))
                need(destination not in seen and destination != MAP_PATH
                     and destination not in replay, "Extension relocation destination")
                need(path in replay and isinstance(before, dict)
                     and same_tuple(replay[path], before), "Extension relocation preimage")
                need(same_tuple(before, after), "Extension relocation must preserve the complete tuple")
                seen.add(destination)
                del replay[path]
                replay[destination] = copy.deepcopy(after)
                versions.append({"operation": "R", "path": path, "destination": destination,
                                 "before": copy.deepcopy(before), "after": copy.deepcopy(after),
                                 "source_commit": stage["source_commit"],
                                 "target_commit": stage["target_commit"]})
                continue
            if op["operation"] == "A":
                need(before is None and path not in replay, "Extension addition collision")
            else:
                need(path in replay and isinstance(before, dict)
                     and same_tuple(replay[path], before)
                     and not same_tuple(before, after), "Extension modification preimage")
                versions.append({"path": path, "before": copy.deepcopy(before),
                                 "after": copy.deepcopy(after),
                                 "source_commit": stage["source_commit"],
                                 "target_commit": stage["target_commit"]})
            replay[path] = copy.deepcopy(after)
    need(replay == current, "Complete public extension tree mismatch")
    return versions


def render_compact_row(row, L):
    """Remove only JSON whitespace inside the unchanged streaming row envelope."""
    original = L.render_row(row)
    need(original.startswith(b"    {\n") and original.endswith(b"\n    }"),
         "Nonempty canonical record envelope")
    compact = bytearray()
    quoted = escaped = False
    for byte in original[6:-6]:
        if quoted:
            compact.append(byte)
            if escaped:
                escaped = False
            elif byte == 92:
                escaped = True
            elif byte == 34:
                quoted = False
        elif byte == 34:
            compact.append(byte)
            quoted = True
        elif byte not in (9, 10, 13, 32):
            compact.append(byte)
    need(not quoted and not escaped, "Complete compact record string")
    result = b"    {\n      " + bytes(compact) + b"\n    }"
    need(len(result) <= len(original), "Compact record does not grow")
    return result


def exact_row_preimage(raw, row, L):
    """Admit only the literal legacy rendering or its framed compact counterpart."""
    return raw == L.render_row(row) or raw == render_compact_row(row, L)


def view(raw, B, L, baseline, diagnostic_rows, extra_paths=()):
    """Read every row, preserving full selected rows and compact owner indexes."""
    need(type(raw) is bytes and len(raw) <= MAX_MANIFEST_BYTES,
         "Original map exceeds unchanged bound")
    typed_tree(baseline)
    selected = {(r["collection"], r["index"]): r for r in diagnostic_rows}
    need(len(selected) == len(diagnostic_rows), "Duplicate diagnostic row")
    moves, reverse, edits, additions, picked = {}, {}, {}, {}, {}
    counts = dict.fromkeys(COLLECTIONS, 0)
    values, spans = {}, {}
    extra = set(extra_paths) | {r["current_path"] for r in diagnostic_rows}
    for event in B.events(raw):
        if event[0] == "value":
            values[event[1]] = event[2]
            continue
        if event[0] != "row":
            continue
        _, collection, index, row, start, end = event
        need(collection in COLLECTIONS and index == counts[collection],
             "Ordered complete record domain")
        counts[collection] += 1
        key = (collection, index)
        if collection == "moves":
            old, destination = safe_name(row.get("old_path")), safe_name(row.get("new_path"))
            need(old in baseline and old not in moves and destination not in reverse,
                 "Move ownership/baseline collision")
            need(row.get("old_blob") == baseline[old]["git_blob"]
                 and row.get("old_mode") == row.get("new_mode") == baseline[old]["mode"],
                 "Move baseline identity or mode")
            moves[old] = {"key": key, "path": destination,
                          "old_blob": row["old_blob"], "new_blob": row["new_blob"],
                          "old_mode": row["old_mode"], "new_mode": row["new_mode"]}
            reverse[destination] = old
        elif collection == "edits":
            name = safe_name(row.get("path"))
            destination = moves.get(name, {}).get("path", name)
            old = reverse.get(destination, name)
            need(old in baseline and destination not in edits,
                 "Edit ownership/baseline collision")
            need(row.get("old_blob") == baseline[old]["git_blob"]
                 and row.get("new_blob") != row.get("old_blob"),
                 "Edit baseline identity or ineffective record")
            if old in moves:
                need(moves[old]["new_blob"] == row.get("new_blob"),
                     "Existing move/edit disagreement")
            edits[destination] = {"key": key, "original_path": old,
                                  "old_blob": row["old_blob"], "new_blob": row["new_blob"]}
        else:
            destination = safe_name(row.get("path"))
            old = None
            need(destination not in additions and destination not in baseline
                 and destination not in reverse and destination not in edits,
                 "New-file ownership collision")
            need(row.get("mode") in MODES and isinstance(row.get("reason"), str)
                 and row["reason"].strip(), "New-file record mode/reason")
            additions[destination] = {"key": key, "blob": row.get("blob"),
                                      "mode": row["mode"]}
        if key in selected:
            need(L.ident(raw[start:end]) == selected[key]["row_identity"],
                 "Exact selected diagnostic row preimage")
            need(destination == selected[key]["current_path"]
                 and old == selected[key]["original_path"],
                 "Diagnostic row ownership")
        if key in selected or destination in extra or old in extra:
            need(exact_row_preimage(raw[start:end], row, L), "Selected canonical row bytes")
            picked[key] = copy.deepcopy(row)
            spans[key] = (start, end)
    need(values.get("schema_version") == 1 and values.get("base_commit") == BASE_COMMIT,
         "Original baseline/schema changed")
    need(set(selected) <= set(picked), "Diagnostic selection incomplete")
    return {"moves": moves, "reverse": reverse, "edits": edits,
            "additions": additions, "picked": picked, "spans": spans,
            "counts": counts, "values": values}


def original_owners(v, baseline, relocations):
    change = {r["old_path"]: r for r in relocations}
    need(len(change) == len(relocations), "Duplicate relocation source")
    owners, inverse = {}, {}
    for old, entry in baseline.items():
        previous = v["moves"].get(old, {}).get("path", old)
        destination = change.get(old, {}).get("new_path", previous)
        safe_name(destination)
        if old in change:
            need(change[old]["previous_path"] == previous
                 and same_tuple(change[old]["baseline"], entry),
                 "Explicit relocation predecessor")
        need(destination not in inverse, "Multiple original owners")
        owners[old] = destination
        inverse[destination] = old
    need(set(change) <= set(owners), "Relocation source absent from baseline")
    need(not (set(inverse) & set(v["additions"])), "Relocation/new-file collision")
    return owners, inverse


def payload(reader, path, expected, L):
    body = reader(path)
    need(type(body) is bytes and len(body) == expected["bytes"]
         and L.ident(body)["git_blob"] == expected["git_blob"],
         "Whole payload identity: " + path)
    return body


def forward_inverse(original, prior, final, old_hunks, L, migration, A):
    """Use unchanged exact line-hunk and monotone-origin composition primitives."""
    need(L.forward(original, old_hunks) == prior, "Original-to-prior reconstruction")
    changes = A.exact_text_hunks(prior, final)
    need(L.forward(prior, changes) == final, "Prior-to-current forward replay")
    if changes:
        need(migration.restore_edits(final, changes) == prior,
             "Prior-to-current inverse")
    else:
        need(prior == final, "Empty current change")
    hunks, composition = L.compose(original, old_hunks, prior, changes, final)
    need(L.forward(original, hunks) == final, "Original-to-current forward replay")
    if hunks:
        need(migration.restore_edits(final, hunks) == original,
             "Original-to-current inverse")
    else:
        need(original == final, "Empty composed change")
    return hunks, {"original": L.ident(original), "prior": L.ident(prior),
                   "current": L.ident(final), "prior_to_current": changes,
                   "original_to_current": hunks, "composition": composition,
                   "whole_forward_inverse": True}


def followup(row, context, prior, final, patch, L, *, kind):
    result = copy.deepcopy(row)
    key = "public_manifest_reconciliation"
    previous = result.get(key, [])
    need(isinstance(previous, list), "Malformed existing reconciliation provenance")
    result[key] = previous + [{
        "kind": kind, "inspected_commit": context["inspected_commit"],
        "target_commit": context["target_commit"],
        "original_map": context["map_before"],
        "prior": L.ident(prior), "current": L.ident(final),
        "exact_patch": L.ident(L.enc(patch)),
        "historical_fields_preserved": True,
        "mathematical_or_native_acceptance": False,
    }]
    return result


def updated_baseline_row(row, final, destination, previous, hunks, L):
    result = copy.deepcopy(row)
    ident = L.ident(final)
    result["new_blob"] = ident["git_blob"]
    for field, value in (("new_sha256", ident["sha256"]), ("new_bytes", len(final))):
        if field in result:
            result[field] = value
    if "new_path" in result and result["new_path"] == previous:
        result["new_path"] = destination
    if "path" in result and result["path"] == previous:
        result["path"] = destination
    if "content_edits" in result:
        result["content_edits"] = copy.deepcopy(hunks)
    return result


HISTORICAL_ORIGIN_VALIDATOR_PIN = {'bytes': 29560, 'git_blob': '87ca81a681d557f0ab377e69f3ebf7faa621f8d8', 'sha256': '3f84416254359e9b9fdba7ec3ae8977805790b69e09ea46b3a6d71651f7a46fd'}


def checked_historical_insertion(raw, insertion, B, L):
    """Bind the already source-validated insertion to these exact map bytes."""
    if insertion is None:
        return None
    need(type(insertion) is dict and set(insertion) == {
        "schema", "map_before", "offset", "table", "inserted", "rows", "scope", "validation"}
         and insertion["schema"] == "p196.public-map.validated-historical-insertion.v1",
         "Exact validated historical insertion envelope")
    need(insertion["map_before"] == L.ident(raw) and type(insertion["offset"]) is int,
         "Original historical insertion map identity")
    table, rows, scope = insertion["table"], insertion["rows"], insertion["scope"]
    need(type(table) is bytes and type(rows) is list and L.enc(rows) == table,
         "Literal measured historical table")
    need(type(scope) is dict and set(scope) == {"selection", "Root_review", "source", "table", "inserted",
        "native_receipt", "native_inverse", "native_plan", "native_journal"}, "Complete measured insertion scope")
    for key in set(scope) - {"source"}:
        value = scope[key]
        need(type(value) is dict and set(value) == {"bytes", "git_blob", "sha256"}
             and type(value["bytes"]) is int and value["bytes"] > 0
             and type(value["git_blob"]) is str and len(value["git_blob"]) == 40
             and type(value["sha256"]) is str and len(value["sha256"]) == 64
             and all(c in "0123456789abcdef" for c in value["git_blob"] + value["sha256"]),
             "Exact positive insertion scope identity")
    need(scope["table"] == L.ident(table), "Selected complete table identity")
    for event in B.events(raw):
        need(event[:2] != ("value", "historical_origins"), "No duplicate historical origin insertion")
    offset = len(raw.rstrip()) - 1
    need(offset >= 0 and raw[offset:offset + 1] == b"}", "Complete original map outer object")
    while offset and raw[offset - 1:offset] in (b" ", b"\t", b"\r", b"\n"):
        offset -= 1
    added = b',\n  "historical_origins": ' + table.rstrip(b"\n")
    need(insertion["offset"] == offset and type(insertion["inserted"]) is bytes
         and insertion["inserted"] == added and L.ident(added) == scope["inserted"],
         "Exact final top-level insertion bytes and offset")
    return {"offset": offset, "before": b"", "after": added,
            "collection": "historical_origins", "operation": "insert-top-level"}



def row_format_scope(context, current, L, *, historical_origins=None):
    """Bind inspection/formatting to the actual selected derivation inputs."""
    commits = {}
    for name in ("inspected_commit", "target_commit"):
        value = context.get(name)
        need(type(value) is str and len(value) == 40
             and all(c in "0123456789abcdef" for c in value),
             "Exact row-format derivation commit")
        commits[name] = value
    typed_tree(current)
    commits["current_inventory"] = L.ident(L.canonical(current))
    if historical_origins is not None:
        selected = historical_origins["scope"]["source"]
        need(selected["commit"] == context["target_commit"] and selected["files"] == len(current),
             "Insertion and formatting share the same current source")
        commits["historical_origins"] = copy.deepcopy(historical_origins["scope"])
    return commits


def inspect_row_formatting(raw, replacements, appends, B, L, scope, *, historical_origins=None):
    """Measure exact eligible rows; emit no candidate map and grant no acceptance."""
    need(type(raw) is bytes and len(raw) <= MAX_MANIFEST_BYTES,
         "Bounded row-format source map")
    insertion_splice = checked_historical_insertion(raw, historical_origins, B, L)
    scope_keys = {"inspected_commit", "target_commit", "current_inventory"}
    if historical_origins is not None:
        scope_keys.add("historical_origins")
        need(type(scope) is dict and scope.get("historical_origins") == historical_origins["scope"],
             "Exact insertion-aware formatting scope")
    need(type(scope) is dict and set(scope) == scope_keys,
         "Exact row-format derivation scope")
    need(set(appends) <= set(COLLECTIONS), "Unknown append collection")
    need(all(isinstance(k, tuple) and len(k) == 2 and k[0] in COLLECTIONS
             and type(k[1]) is int and k[1] >= 0 for k in replacements),
         "Invalid replacement selectors")
    counts, ends, observed = dict.fromkeys(COLLECTIONS, 0), {}, set()
    eligible, semantic = [], {"replacements": [], "appends": []}
    projected = len(raw)
    skipped = {"semantic_replacement": 0, "already_compact": 0,
               "unrecognized_legacy_preimage": 0, "no_saving": 0}
    for event in B.events(raw):
        if event[0] == "end":
            ends[event[1]] = (event[2], event[3])
        elif event[0] == "row":
            _, collection, index, row, start, end = event
            need(collection in COLLECTIONS and index == counts[collection],
                 "Complete ordered format-inspection rows")
            counts[collection] += 1
            prior, key = raw[start:end], (collection, index)
            if key in replacements:
                need(exact_row_preimage(prior, row, L),
                     "Exact row formatting preimage")
                after = replacements[key]
                need(isinstance(after, dict) and after != row,
                     "Ineffective row replacement")
                rendered = render_compact_row(after, L)
                semantic["replacements"].append({
                    "collection": collection, "index": index,
                    "before": L.ident(prior), "after": L.ident(rendered)})
                projected += len(rendered) - len(prior)
                observed.add(key)
                skipped["semantic_replacement"] += 1
                continue
            legacy = L.render_row(row)
            if prior != legacy:
                if exact_row_preimage(prior, row, L):
                    skipped["already_compact"] += 1
                else:
                    skipped["unrecognized_legacy_preimage"] += 1
                continue
            compact = render_compact_row(row, L)
            if len(compact) == len(prior):
                skipped["no_saving"] += 1
                continue
            need(len(compact) < len(prior), "Strict row-format saving")
            eligible.append({"collection": collection, "index": index,
                             "offset": start, "before": L.ident(prior),
                             "after": L.ident(compact),
                             "saving": len(prior) - len(compact)})
    need(observed == set(replacements), "Complete replacement selector domain")
    for collection in COLLECTIONS:
        rows = appends.get(collection, [])
        need(isinstance(rows, list) and all(isinstance(r, dict) for r in rows),
             "Typed append rows")
        if not rows:
            continue
        need(collection in ends and ends[collection][0] > 0,
             "This exact map has nonempty record arrays")
        identities = []
        for row in rows:
            body = render_compact_row(row, L)
            projected += 2 + len(body)
            identities.append(L.ident(body))
        semantic["appends"].append({"collection": collection,
                                   "first_index": counts[collection],
                                   "rows": identities})
    if historical_origins is not None:
        projected += len(insertion_splice["after"])
        semantic["historical_origins"] = copy.deepcopy(historical_origins["scope"])
    projection = L.canonical(semantic)
    need(len(projection) <= MAX_MANIFEST_BYTES,
         "Bounded semantic row projection")
    result = {
        "schema": "p196.public-map.row-format-inspection.v1",
        "status": "MEASURED_UPSTREAM_DERIVATION_ONLY",
        "source_map": L.ident(raw), "scope": copy.deepcopy(scope),
        "semantic_projection": L.ident(projection),
        "original_row_counts": counts,
        "semantic_replacements": len(replacements),
        "appended_rows": {c: len(appends.get(c, [])) for c in COLLECTIONS},
        "unformatted_result_bytes": projected,
        "maximum_manifest_bytes": MAX_MANIFEST_BYTES,
        "unformatted_result_within_cap": projected <= MAX_MANIFEST_BYTES,
        "eligible_rows": eligible, "eligible_count": len(eligible),
        "eligible_identity": L.ident(L.canonical(eligible)),
        "eligible_total_saving": sum(r["saving"] for r in eligible),
        "skipped_rows": skipped,
        "candidate_map_emitted": False, "map_written": False,
        "production_derivation_complete": False,
        "public_validator_result": None, "native_acceptance": False,
        "selection_status": "UNSELECTED",
    }
    if historical_origins is not None:
        result["historical_origin_insertion"] = {"bytes": len(insertion_splice["after"]),
            "scope": copy.deepcopy(historical_origins["scope"]),
            "validation": copy.deepcopy(historical_origins["validation"])}
    need(len(L.enc(result)) <= MAX_MANIFEST_BYTES,
         "Bounded complete row-format inspection")
    return result


def propose_row_format_selection(inspection, chosen, L):
    """Create only an unselected finite proposal; the caller cannot grant authority."""
    need(type(inspection) is dict
         and inspection.get("schema") == "p196.public-map.row-format-inspection.v1"
         and inspection.get("status") == "MEASURED_UPSTREAM_DERIVATION_ONLY"
         and inspection.get("candidate_map_emitted") is False
         and inspection.get("selection_status") == "UNSELECTED"
         and inspection.get("maximum_manifest_bytes") == MAX_MANIFEST_BYTES,
         "Exact unselected row-format inspection")
    eligible = inspection.get("eligible_rows")
    need(type(eligible) is list
         and inspection.get("eligible_count") == len(eligible)
         and inspection.get("eligible_identity") == L.ident(L.canonical(eligible)),
         "Complete eligible-row identity")
    need(type(chosen) is list and chosen
         and all(type(r) is dict and set(r) == {"collection", "index"}
                 and r["collection"] in COLLECTIONS and type(r["index"]) is int
                 and r["index"] >= 0 for r in chosen),
         "Explicit nonempty format selector domain")
    keys = [(r["collection"], r["index"]) for r in chosen]
    key_set = set(keys)
    need(len(key_set) == len(keys), "Duplicate format selector")
    need(all(type(r) is dict and set(r) == {
        "collection", "index", "offset", "before", "after", "saving"}
        and r["collection"] in COLLECTIONS and type(r["index"]) is int
        and r["index"] >= 0 and type(r["offset"]) is int and r["offset"] >= 0
        and type(r["saving"]) is int and r["saving"] > 0 for r in eligible),
        "Typed complete eligible format rows")
    selected = [r for r in eligible if (r["collection"], r["index"]) in key_set]
    need([(r["collection"], r["index"]) for r in selected] == keys,
         "Exact physically ordered eligible selection")
    result = {
        "schema": "p196.public-map.exact-row-format-selection.v1",
        "selection_status": "UNSELECTED_EXACT_FORMAT_PROPOSAL",
        "Root_review": None,
        "inspection_identity": L.ident(L.enc(inspection)),
        "source_map": copy.deepcopy(inspection["source_map"]),
        "scope": copy.deepcopy(inspection["scope"]),
        "semantic_projection": copy.deepcopy(inspection["semantic_projection"]),
        "rows": copy.deepcopy(selected), "row_count": len(selected),
        "rows_identity": L.ident(L.canonical(selected)),
        "saving": sum(r["saving"] for r in selected),
        "projected_result_bytes": inspection["unformatted_result_bytes"]
                                  - sum(r["saving"] for r in selected),
        "maximum_manifest_bytes": MAX_MANIFEST_BYTES,
    }
    need(len(L.enc(result)) <= MAX_MANIFEST_BYTES,
         "Bounded exact format-selection proposal")
    return result


def selected_row_format_splices(raw, replacements, appends, B, L, scope, selection, *, historical_origins=None):
    """Validate the exact reviewed proposal against a fresh actual measurement."""
    need(type(selection) is dict and set(selection) == {
        "schema", "selection_status", "Root_review", "inspection_identity",
        "source_map", "scope", "semantic_projection", "rows", "row_count",
        "rows_identity", "saving", "projected_result_bytes", "maximum_manifest_bytes"},
        "Exact selected row-format profile fields")
    need(selection.get("selection_status") == "ROOT_SELECTED_EXACT_ROW_FORMATTING",
         "Explicit Root row-format selection required")
    review = selection.get("Root_review")
    need(type(review) is dict and set(review) == {"bytes", "git_blob", "sha256"}
         and type(review["bytes"]) is int and review["bytes"] > 0
         and type(review["git_blob"]) is str and len(review["git_blob"]) == 40
         and type(review["sha256"]) is str and len(review["sha256"]) == 64
         and all(c in "0123456789abcdef" for c in review["git_blob"] + review["sha256"]),
         "Exact separately supplied Root review identity")
    rows = selection.get("rows")
    need(type(rows) is list and rows and all(type(r) is dict for r in rows),
         "Typed exact selected formatting rows")
    inspection = inspect_row_formatting(raw, replacements, appends, B, L, scope,
                                        historical_origins=historical_origins)
    proposed = propose_row_format_selection(
        inspection, [{"collection": r.get("collection"), "index": r.get("index")}
                     for r in rows], L)
    expected = copy.deepcopy(proposed)
    expected["selection_status"] = "ROOT_SELECTED_EXACT_ROW_FORMATTING"
    expected["Root_review"] = copy.deepcopy(review)
    need(L.canonical(selection) == L.canonical(expected),
         "Exact measured unchanged-row selection")
    selected = {(r["collection"], r["index"]): r for r in rows}
    need(not (set(selected) & set(replacements)),
         "Semantic and formatting selectors must be disjoint")
    splices = []
    for event in B.events(raw):
        if event[0] != "row":
            continue
        _, collection, index, before, start, end = event
        if (collection, index) not in selected:
            continue
        row = selected[collection, index]
        prior = raw[start:end]
        need(prior == L.render_row(before) and L.ident(prior) == row["before"]
             and start == row["offset"], "Exact selected legacy row bytes")
        after = render_compact_row(before, L)
        need(L.ident(after) == row["after"] and len(prior) - len(after) == row["saving"]
             and row["saving"] > 0, "Exact selected format-only afterimage")
        splices.append({"offset": start, "before": prior, "after": after,
                        "collection": collection, "index": index, "operation": "format"})
    need(len(splices) == len(selected), "Complete format-only splice domain")
    return splices, proposed


def splice_records(raw, replacements, appends, B, L, *, formatting=None, format_scope=None, historical_origins=None):
    """Whole-map forward/inverse, with every decoded value independently compared."""
    need(set(appends) <= set(COLLECTIONS), "Unknown append collection")
    need(all(isinstance(k, tuple) and len(k) == 2 and k[0] in COLLECTIONS
             and type(k[1]) is int and k[1] >= 0 for k in replacements),
         "Invalid replacement selectors")
    splices, ends, observed = [], {}, set()
    insertion_splice = checked_historical_insertion(raw, historical_origins, B, L)
    for event in B.events(raw):
        if event[0] == "end":
            ends[event[1]] = (event[2], event[3])
        elif event[0] == "row":
            _, collection, index, before, start, end = event
            key = (collection, index)
            if key in replacements:
                need(exact_row_preimage(raw[start:end], before, L), "Exact row formatting preimage")
                after = replacements[key]
                need(isinstance(after, dict) and after != before, "Ineffective row replacement")
                splices.append({"offset": start, "before": raw[start:end],
                                "after": render_compact_row(after, L), "collection": collection,
                                "index": index, "operation": "replace"})
                observed.add(key)
    need(observed == set(replacements), "Complete replacement selector domain")
    format_proposal = None
    if formatting is not None:
        format_splices, format_proposal = selected_row_format_splices(
            raw, replacements, appends, B, L, format_scope, formatting,
            historical_origins=historical_origins)
        splices.extend(format_splices)
    for collection, rows in appends.items():
        need(isinstance(rows, list) and all(isinstance(r, dict) for r in rows),
             "Typed append rows")
        if not rows:
            continue
        count, offset = ends[collection]
        need(count > 0, "This exact map has nonempty record arrays")
        splices.append({"offset": offset, "before": b"",
                        "after": b",\n" + b",\n".join(render_compact_row(r, L) for r in rows),
                        "collection": collection, "operation": "append",
                        "first_index": count, "count": len(rows)})
    if insertion_splice is not None:
        splices.append(insertion_splice)
    splices.sort(key=lambda x: (x["offset"], 0 if x["operation"] == "replace" else 1))
    pieces, inverse, cursor, delta = [], [], 0, 0
    for s in splices:
        at, before, after = s["offset"], s["before"], s["after"]
        need(at >= cursor and raw[at:at + len(before)] == before,
             "Map splice overlap or preimage")
        pieces.extend((raw[cursor:at], after))
        inverse.append({"offset": at + delta, "before": after, "after": before})
        cursor = at + len(before)
        delta += len(after) - len(before)
    result = b"".join(pieces + [raw[cursor:]])
    need(len(result) <= MAX_MANIFEST_BYTES, "Unchanged 96 MiB manifest limit")
    del pieces

    def expected():
        for event in B.events(raw):
            if event[0] == "row" and (event[1], event[2]) in replacements:
                yield event[:3] + (replacements[event[1], event[2]],)
            elif event[0] == "end":
                for index, row in enumerate(appends.get(event[1], []), event[2]):
                    yield ("row", event[1], index, row)
                yield ("end", event[1], event[2] + len(appends.get(event[1], [])))
            else:
                yield B.decoded(event)
        if historical_origins is not None:
            yield ("value", "historical_origins", historical_origins["rows"])

    sentinel, compared = object(), 0
    for left, right in itertools.zip_longest(
            expected(), (B.decoded(e) for e in B.events(result)), fillvalue=sentinel):
        need(left == right, "Independent complete decoded map comparison")
        compared += 1
    old_cursor = cursor = 0
    for s in inverse:
        at, before, after = s["offset"], s["before"], s["after"]
        need(result[at:at + len(before)] == before, "Whole-map inverse selected bytes")
        unchanged = result[cursor:at]
        need(raw[old_cursor:old_cursor + len(unchanged)] == unchanged,
             "Whole-map inverse untouched segment")
        old_cursor += len(unchanged)
        need(raw[old_cursor:old_cursor + len(after)] == after, "Restored original row segment")
        old_cursor += len(after)
        cursor = at + len(before)
    need(result[cursor:] == raw[old_cursor:], "Whole-map inverse suffix")
    return result, {
        "before": L.ident(raw), "after": L.ident(result),
        "maximum_manifest_bytes": MAX_MANIFEST_BYTES,
        "forward": [{**s, "before": s["before"].decode(), "after": s["after"].decode()}
                    for s in splices],
        "inverse": [{**s, "before": s["before"].decode(), "after": s["after"].decode()}
                    for s in inverse],
        "replacement_rows": len(replacements),
        "appended_rows": {k: len(appends.get(k, [])) for k in COLLECTIONS},
        "all_other_bytes_literal": True, "whole_inverse_exact": True,
        "decoded_events_compared": compared,
        **({"historical_origin_insertion": {"scope": copy.deepcopy(historical_origins["scope"]),
              "validation": copy.deepcopy(historical_origins["validation"]),
              "inserted_bytes": len(insertion_splice["after"])}}
           if historical_origins is not None else {}),
        **({"formatting_rows": format_proposal["row_count"],
            "formatting_saving": format_proposal["saving"],
            "formatting_selection": L.ident(L.enc(formatting))}
           if format_proposal is not None else {}),
    }


def selected_origin_metadata(raw, context, unowned, current, read_current, B, L):
    """Validate a bounded optional origin selection without reassigning any owner."""
    requests = context.get("post_baseline_origins", [])
    profile = context.get("post_baseline_origin_profile")
    if profile is None:
        need(type(requests) is list and len(requests) <= 20,
             "At most twenty exact optional origin bindings")
    elif type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact54-origins.v1":
        need(type(profile) is dict and set(profile) == {
            "schema", "request_count", "request_identity"}
             and profile["schema"] == "p196.public-manifest.exact54-origins.v1"
             and type(profile["request_count"]) is int
             and profile["request_count"] == 54,
             "Exact54 optional origin profile")
        need(type(requests) is list and len(requests) == 54,
             "Exact54 complete optional origin request domain")
        identity = profile["request_identity"]
        need(type(identity) is dict and set(identity) == {"bytes", "git_blob", "sha256"}
             and type(identity["bytes"]) is int
             and 0 < identity["bytes"] <= MAX_MANIFEST_BYTES,
             "Exact54 bounded canonical request identity")
        for field, length in (("git_blob", 40), ("sha256", 64)):
            digest = identity[field]
            need(type(digest) is str and len(digest) == length
                 and all(c in "0123456789abcdef" for c in digest),
                 "Exact54 canonical request digest")
        need(L.canonical(L.ident(L.canonical(requests))) == L.canonical(identity),
             "Exact54 whole canonical request identity")
    elif type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact75-origins.v1":
        need(type(profile) is dict and set(profile) == {
            "schema", "request_count", "request_identity"}
             and profile["schema"] == "p196.public-manifest.exact75-origins.v1"
             and type(profile["request_count"]) is int
             and profile["request_count"] == 75,
             "Exact75 optional origin profile")
        need(type(requests) is list and len(requests) == 75,
             "Exact75 complete optional origin request domain")
        identity = profile["request_identity"]
        need(type(identity) is dict and set(identity) == {"bytes", "git_blob", "sha256"}
             and type(identity["bytes"]) is int
             and 0 < identity["bytes"] <= MAX_MANIFEST_BYTES,
             "Exact75 bounded canonical request identity")
        for field, length in (("git_blob", 40), ("sha256", 64)):
            digest = identity[field]
            need(type(digest) is str and len(digest) == length
                 and all(c in "0123456789abcdef" for c in digest),
                 "Exact75 canonical request digest")
        need(L.canonical(L.ident(L.canonical(requests))) == L.canonical(identity),
             "Exact75 whole canonical request identity")
    elif type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact200-origins.v1":
        need(type(profile) is dict and set(profile) == {
            "schema", "request_count", "request_identity"}
             and profile["schema"] == "p196.public-manifest.exact200-origins.v1"
             and type(profile["request_count"]) is int
             and profile["request_count"] == 200,
             "Exact200 optional origin profile")
        need(type(requests) is list and len(requests) == 200,
             "Exact200 complete optional origin request domain")
        identity = profile["request_identity"]
        need(type(identity) is dict and set(identity) == {"bytes", "git_blob", "sha256"}
             and type(identity["bytes"]) is int
             and 0 < identity["bytes"] <= MAX_MANIFEST_BYTES,
             "Exact200 bounded canonical request identity")
        for field, length in (("git_blob", 40), ("sha256", 64)):
            digest = identity[field]
            need(type(digest) is str and len(digest) == length
                 and all(c in "0123456789abcdef" for c in digest),
                 "Exact200 canonical request digest")
        need(L.canonical(L.ident(L.canonical(requests))) == L.canonical(identity),
             "Exact200 whole canonical request identity")
    else:
        need(type(profile) is dict and set(profile) == {
            "schema", "request_count", "request_identity"}
             and profile["schema"] == "p196.public-manifest.exact24-origins.v1"
             and type(profile["request_count"]) is int
             and profile["request_count"] == 24,
             "Exact24 optional origin profile")
        need(type(requests) is list and len(requests) == 24,
             "Exact24 complete optional origin request domain")
        identity = profile["request_identity"]
        need(type(identity) is dict and set(identity) == {"bytes", "git_blob", "sha256"}
             and type(identity["bytes"]) is int
             and 0 < identity["bytes"] <= MAX_MANIFEST_BYTES,
             "Exact24 bounded canonical request identity")
        for field, length in (("git_blob", 40), ("sha256", 64)):
            digest = identity[field]
            need(type(digest) is str and len(digest) == length
                 and all(c in "0123456789abcdef" for c in digest),
                 "Exact24 canonical request digest")
        need(L.canonical(L.ident(L.canonical(requests))) == L.canonical(identity),
             "Exact24 whole canonical request identity")
    if not requests:
        return {}
    selected, sources = {}, set()
    for request in requests:
        need(type(request) is dict and set(request) == {
            "path", "identity", "mode", "post_baseline_origin"},
            "Exact optional origin request shape")
        path = safe_name(request["path"])
        identity, origin = request["identity"], request["post_baseline_origin"]
        need(path in unowned and path not in selected,
             "Origin destination must be a unique fresh unowned addition")
        need(type(identity) is dict and set(identity) == {"bytes", "sha256", "git_blob"}
             and type(identity["bytes"]) is int
             and 0 <= identity["bytes"] <= MAX_MANIFEST_BYTES,
             "Exact bounded origin payload identity")
        for field, length in (("git_blob", 40), ("sha256", 64)):
            value = identity[field]
            need(type(value) is str and len(value) == length
                 and all(c in "0123456789abcdef" for c in value),
                 "Exact origin payload digest")
        need(type(request["mode"]) is str and request["mode"] in MODES
             and type(origin) is dict and set(origin) == {
            "source_commit", "source_path", "source_blob", "source_mode", "reference_policy"},
            "Exact frozen original context shape")
        commit = origin["source_commit"]
        need(type(commit) is str and len(commit) == 40
             and all(c in "0123456789abcdef" for c in commit),
             "Exact original source commit")
        source_path = safe_name(origin["source_path"])
        need(origin["source_blob"] == identity["git_blob"]
             and origin["source_mode"] == request["mode"]
             and origin["reference_policy"] == "historical",
             "Original context must preserve the selected payload and mode")
        source = (commit, source_path)
        need(source not in sources, "Duplicate original source owner")
        entry = current.get(path)
        need(type(entry) is dict and entry.get("type") == "blob"
             and entry.get("mode") == request["mode"]
             and entry.get("git_blob") == identity["git_blob"]
             and type(entry.get("bytes")) is int and entry["bytes"] == identity["bytes"],
             "Exact current origin destination tuple")
        selected[path] = request
        sources.add(source)
    for event in B.events(raw):
        if event[0] != "row" or event[1] != "new_files":
            continue
        row = event[3]
        if "post_baseline_origin" not in row:
            continue
        origin = row["post_baseline_origin"]
        need(type(origin) is dict and type(origin.get("source_commit")) is str
             and type(origin.get("source_path")) is str,
             "Existing original owner context is typed")
        need((origin["source_commit"], origin["source_path"]) not in sources,
             "Original source already has an existing owner")
    result = {}
    for path, request in selected.items():
        body = payload(read_current, path, current[path], L)
        need(L.ident(body) == request["identity"], "Whole origin bytes and SHA256")
        origin = request["post_baseline_origin"]
        if type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact54-origins.v1":
            origin = {field: origin[field] for field in sorted(origin)}
        elif type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact75-origins.v1":
            origin = {field: origin[field] for field in sorted(origin)}
        elif type(profile) is dict and profile.get("schema") == "p196.public-manifest.exact200-origins.v1":
            origin = {field: origin[field] for field in sorted(origin)}
        result[path] = {
            "bytes": request["identity"]["bytes"], "sha256": request["identity"]["sha256"],
            "reference_policy": "historical", "immutable_evidence": True,
            "post_baseline_origin": copy.deepcopy(origin),
        }
    return result


def add_origin_metadata(row, path, metadata, L):
    """Preserve every existing row field and refuse any conflicting selected value."""
    need(type(row) is dict and type(metadata) is dict and set(metadata) == {
        "bytes", "sha256", "reference_policy", "immutable_evidence", "post_baseline_origin"},
        "Exact origin row metadata fields")
    origin = metadata["post_baseline_origin"]
    need(row.get("path") == safe_name(path) and row.get("blob") == origin["source_blob"]
         and row.get("mode") == origin["source_mode"],
         "Origin row path, payload and mode match")
    for field, value in metadata.items():
        need(field not in row or L.canonical(row[field]) == L.canonical(value),
             "Conflicting existing origin row field: " + field)
    result = copy.deepcopy(row)
    result.update(copy.deepcopy(metadata))
    return result


def derive(raw, baseline, inspected, current, context, diagnostic_rows,
           baseline_anomalies, relocations, extension_stages,
           read_original_blob, read_current, read_prior_addition,
           B, L, migration, A, emit, *, inspect_formatting=False, historical_origin_inputs=None):
    """Derive one current map without modifying a repository or invoking a gate."""
    need(type(inspect_formatting) is bool, "Explicit row-format inspection mode")
    need(L.ident(raw) == context["map_before"], "Fixed original manifest identity")
    typed_tree(baseline)
    verify_extensions(inspected, current, extension_stages)
    historical_origins = None
    origin_selection = context.get("historical_origin_selection")
    if origin_selection is None:
        need(historical_origin_inputs is None, "No unselected historical insertion inputs")
    else:
        need(type(historical_origin_inputs) is dict and set(historical_origin_inputs) == {"validator", "reader", "bodies"},
             "Complete source-bound native origin inputs")
        I = historical_origin_inputs["validator"]
        need(I.SCHEMA == "p196.public-map.measured-historical-origin-selection.v1", "Exact insertion validator interface")
        historical_origins = I.prepare(raw, current, context, origin_selection, historical_origin_inputs["bodies"],
                                       B, L, historical_origin_inputs["reader"])
        checked_historical_insertion(raw, historical_origins, B, L)
    need(context["inspected_commit"] == "869a38e8edb46b7d79802296fa0acb639d7a11a6",
         "Exact observed public inspection")
    if extension_stages:
        need(extension_stages[0]["source_commit"] == context["inspected_commit"]
             and extension_stages[-1]["target_commit"] == context["target_commit"],
             "Selected public extension endpoint chain")
    else:
        need(context["target_commit"] == context["inspected_commit"],
             "A different target requires explicit extension operations")
    requests = context.get("baseline_extension_relocations", [])
    need(isinstance(requests, list), "Explicit baseline relocation requests must be a list")
    reviewed = {}
    for request in requests:
        need(isinstance(request, dict) and set(request) == {
            "original_path", "source_commit", "target_commit", "relocation"},
            "Exact reviewed baseline relocation request shape")
        old = safe_name(request["original_path"])
        need(old in baseline, "Reviewed relocation original owner absent")
        op = request["relocation"]
        need(isinstance(op, dict) and op.get("operation") == "R",
             "Reviewed baseline relocation requires one literal R operation")
        source, destination = safe_name(op.get("path")), safe_name(op.get("destination"))
        typed_tree({source: op.get("before")})
        typed_tree({destination: op.get("after")})
        for field in ("source_commit", "target_commit"):
            value = request[field]
            need(isinstance(value, str) and len(value) == 40
                 and all(c in "0123456789abcdef" for c in value),
                 "Reviewed relocation requires exact commit identities")
        key = (request["source_commit"], request["target_commit"], source, destination)
        need(key not in reviewed, "Duplicate reviewed baseline relocation")
        reviewed[key] = request
    modified = {op["path"] for s in extension_stages for op in s["operations"]
                if op["operation"] == "M"}
    extra = modified | {x["old_path"] for x in baseline_anomalies}
    extra |= {x["current_path"] for x in baseline_anomalies}
    extra |= {x["previous_path"] for x in relocations}
    extra |= {r["relocation"][field] for r in requests
              for field in ("path", "destination")}
    v = view(raw, B, L, baseline, diagnostic_rows, extra)
    need(v["counts"] == context["original_row_counts"], "Original complete row counts")
    owners, reverse = original_owners(v, baseline, relocations)
    extension_relocations = [op for stage in extension_stages for op in stage["operations"]
                             if op["operation"] == "R"]
    relocation_history, baseline_history, consumed = {}, {}, set()
    for stage in extension_stages:
        for op in stage["operations"]:
            if op["operation"] != "R":
                continue
            key = (stage["source_commit"], stage["target_commit"],
                   op["path"], op["destination"])
            record = {"old_path": op["path"], "new_path": op["destination"],
                      "source_commit": stage["source_commit"],
                      "target_commit": stage["target_commit"],
                      "mode": op["before"]["mode"], "bytes": op["before"]["bytes"],
                      "git_blob": op["before"]["git_blob"]}
            need(op["path"] not in v["additions"],
                 "Declared owner relocation requires a separately reviewed ownership transformation")
            old = reverse.get(op["path"])
            if old is not None:
                request = reviewed.get(key)
                need(request is not None,
                     "Declared owner relocation requires a separately reviewed ownership transformation")
                need(request["original_path"] == old and request["relocation"] == op,
                     "Reviewed baseline relocation owner or exact operation mismatch")
                need(op["destination"] not in reverse
                     and op["destination"] not in v["additions"],
                     "Reviewed baseline relocation owner collision")
                del reverse[op["path"]]
                reverse[op["destination"]] = old
                owners[old] = op["destination"]
                baseline_history.setdefault(old, []).append(record)
                consumed.add(key)
            else:
                need(key not in reviewed, "Reviewed relocation does not own a baseline source")
                history = relocation_history.pop(op["path"], [])
                history.append(record)
                need(op["destination"] not in relocation_history,
                     "Unambiguous current relocation history")
                relocation_history[op["destination"]] = history
    need(consumed == set(reviewed), "Unmatched reviewed baseline relocation request")
    baseline_destinations = {owners[old] for old in baseline_history}
    relocation_map = {x["old_path"]: x for x in relocations}
    for old, r in relocation_map.items():
        need(r["previous_path"] not in inspected and r["new_path"] in inspected
             and same_tuple(inspected[r["new_path"]], r["current"]),
             "Existing exact relocated destination")
    diagnostic = {(r["collection"], r["index"]): r for r in diagnostic_rows}
    for key, row in diagnostic.items():
        actual = inspected.get(row["current_path"])
        need(actual == row["actual_current"], "Observed current diagnostic tuple")
        picked = v["picked"][key]
        expected = picked.get("blob") if key[0] == "new_files" else picked.get("new_blob")
        need(expected == row["expected_current"]["git_blob"],
             "Observed declared predecessor digest")
    old_owners = {v["moves"].get(old, {}).get("path", old): old for old in baseline}
    observed_unowned = [
        {"path": p, **inspected[p]} for p in sorted(inspected)
        if p not in old_owners and p not in v["additions"] and p != MAP_PATH]
    need(len(observed_unowned) == context["observed_undeclared_count"]
         and L.ident(L.enc(observed_unowned)) == context["observed_undeclared_identity"],
         "Complete original undeclared census")
    need(set(owners) == set(baseline) and len(reverse) == len(baseline),
         "Every original has one current owner")
    allowed = {r["current_path"] for r in diagnostic_rows} | modified
    allowed |= {r["current_path"] for r in baseline_anomalies}
    allowed |= {r["new_path"] for r in relocations}
    allowed |= baseline_destinations
    replacements, appends, payload_proofs = {}, {c: [] for c in COLLECTIONS}, []
    final_pins = {}
    for old, destination in sorted(owners.items()):
        expected = baseline[old]
        need(destination in current and current[destination]["mode"] == expected["mode"],
             "Current baseline owner or executable mode missing")
        previous = v["moves"].get(old, {}).get("path", old)
        move = v["moves"].get(old)
        edit = v["edits"].get(previous)
        prior_blob = edit["new_blob"] if edit else move["new_blob"] if move else expected["git_blob"]
        path_changed = previous != destination
        payload_changed = prior_blob != current[destination]["git_blob"]
        selected_owner = ((move is not None and move["key"] in diagnostic)
                          or (edit is not None and edit["key"] in diagnostic))
        if not path_changed and not payload_changed and not selected_owner and old not in baseline_history:
            continue
        need(previous in allowed or destination in allowed, "Undeclared baseline update")
        original = read_original_blob(expected["git_blob"])
        need(type(original) is bytes and L.ident(original)["git_blob"] == expected["git_blob"]
             and len(original) == expected["bytes"], "Original baseline whole payload")
        old_move = v["picked"].get(move["key"]) if move else None
        old_edit = v["picked"].get(edit["key"]) if edit else None
        need(move is None or old_move is not None, "Missing selected move body")
        need(edit is None or old_edit is not None, "Missing selected edit body")
        old_hunks = old_edit.get("content_edits", []) if old_edit else []
        need(prior_blob == expected["git_blob"] or old_hunks,
             "Changed prior baseline requires its explicit existing inverse")
        prior = L.forward(original, old_hunks)
        need(L.ident(prior)["git_blob"] == prior_blob, "Reconstructed exact prior identity")
        final = payload(read_current, destination, current[destination], L)
        final_pins[destination] = L.ident(final)
        if final != original:
            for row in (old_move, old_edit):
                if row:
                    need(row.get("immutable", False) is False
                         and row.get("reference_policy") != "historical",
                         "Immutable/historical payload rebinding refused")
            need(not old.lower().endswith(migration._ARCHIVE_ENDINGS),
                 "Initial binding does not rewrite any archived or binary source")
        hunks, patch = forward_inverse(original, prior, final, old_hunks, L, migration, A)
        need(final != original or old_edit is None,
             "Return to baseline requires a separately reviewed edit-row removal")
        patch.update(path=destination, original_path=old, previous_path=previous)
        if old in baseline_history:
            patch["path_relocations"] = copy.deepcopy(baseline_history[old])
        proof = emit("baseline", old, original, prior, final, patch)
        payload_proofs.append(proof)
        if old_move is not None:
            after = updated_baseline_row(old_move, final, destination, previous, hunks, L)
            if old in baseline_history:
                prior_history = after.get("path_relocations", [])
                need(isinstance(prior_history, list)
                     and (not prior_history or prior_history[-1].get("new_path") == previous),
                     "Existing baseline relocation history predecessor")
                after["path_relocations"] = copy.deepcopy(prior_history) + copy.deepcopy(baseline_history[old])
            after = followup(after, context, prior, final, patch, L, kind="baseline-move")
            replacements[move["key"]] = after
        elif path_changed or old in baseline_history:
            appends["moves"].append({
                "old_path": old, "new_path": destination,
                "old_blob": expected["git_blob"], "new_blob": L.ident(final)["git_blob"],
                "old_mode": expected["mode"], "new_mode": expected["mode"],
                "old_sha256": L.ident(original)["sha256"], "new_sha256": L.ident(final)["sha256"],
                "old_bytes": len(original), "new_bytes": len(final),
                "reason": "Record the existing subject relocation with exact original/current inverses.",
                **({"path_relocations": copy.deepcopy(baseline_history[old])}
                   if old in baseline_history else {}),
            })
        if final != original:
            after = copy.deepcopy(old_edit) if old_edit else {
                "path": destination, "old_blob": expected["git_blob"],
                "old_sha256": L.ident(original)["sha256"], "old_bytes": len(original),
                "old_mode": expected["mode"], "new_mode": expected["mode"],
                "reason": "Record the exact existing public payload change while preserving the original baseline.",
            }
            after = updated_baseline_row(after, final, destination, previous, hunks, L)
            after["new_sha256"], after["new_bytes"] = L.ident(final)["sha256"], len(final)
            after["content_edits"] = hunks
            after = followup(after, context, prior, final, patch, L, kind="baseline-edit")
            if old_edit:
                replacements[edit["key"]] = after
            else:
                appends["edits"].append(after)
    for path, item in sorted(v["additions"].items()):
        need(path in current and current[path]["mode"] == item["mode"],
             "Existing addition missing or mode changed")
        if item["blob"] == current[path]["git_blob"] and item["key"] not in diagnostic:
            continue
        need(path in allowed and item["key"] in v["picked"],
             "Unselected addition changed")
        before = v["picked"][item["key"]]
        prior = read_prior_addition(item["blob"])
        need(type(prior) is bytes and L.ident(prior)["git_blob"] == item["blob"],
             "Exact whole predecessor addition")
        final = payload(read_current, path, current[path], L)
        final_pins[path] = L.ident(final)
        changes = A.exact_text_hunks(prior, final)
        need(L.forward(prior, changes) == final
             and (migration.restore_edits(final, changes) == prior if changes else prior == final),
             "Complete new-file predecessor inverse")
        patch = {"path": path, "prior": L.ident(prior), "current": L.ident(final),
                 "prior_to_current": changes, "whole_forward_inverse": True}
        payload_proofs.append(emit("existing-addition", path, None, prior, final, patch))
        after = copy.deepcopy(before)
        after["blob"] = L.ident(final)["git_blob"]
        if "sha256" in after:
            after["sha256"] = L.ident(final)["sha256"]
        if "bytes" in after:
            after["bytes"] = len(final)
        after = followup(after, context, prior, final, patch, L, kind="existing-addition")
        replacements[item["key"]] = after
    unowned = sorted(set(current) - set(reverse) - set(v["additions"]) - {MAP_PATH})
    need(len(set(unowned)) == len(unowned), "New declaration uniqueness")
    need(set(relocation_history) <= set(unowned), "Every relocation retains a current declared destination")
    origin_metadata = selected_origin_metadata(
        raw, context, set(unowned), current, read_current, B, L)
    for path in unowned:
        entry = current[path]
        row = {
            "path": path, "blob": entry["git_blob"], "mode": entry["mode"],
            "reason": "Preserved public addition.",
        }
        if path in relocation_history:
            row["path_relocations"] = copy.deepcopy(relocation_history[path])
        if path in origin_metadata:
            row = add_origin_metadata(row, path, origin_metadata[path], L)
        appends["new_files"].append(row)
    formatting = context.get("row_format_selection")
    if inspect_formatting or formatting is not None:
        scope = row_format_scope(context, current, L, historical_origins=historical_origins)
        if inspect_formatting:
            need(formatting is None, "Inspection cannot select formatting")
            return inspect_row_formatting(raw, replacements, appends, B, L, scope,
                                          historical_origins=historical_origins)
        after, inverse = splice_records(
            raw, replacements, appends, B, L,
            formatting=formatting, format_scope=scope, historical_origins=historical_origins)
    else:
        after, inverse = splice_records(raw, replacements, appends, B, L, historical_origins=historical_origins)
    resolutions = []
    for event in B.events(after):
        if event[0] != "row" or (event[1], event[2]) not in diagnostic:
            continue
        key, row = (event[1], event[2]), event[3]
        observed = diagnostic[key]
        original_path = observed["original_path"]
        destination = owners[original_path] if original_path is not None else observed["current_path"]
        need(destination in final_pins, "Selected discrepancy did not receive whole-payload verification")
        identity, entry = final_pins[destination], current[destination]
        if key[0] == "moves":
            declared_path, declared_blob = row["new_path"], row["new_blob"]
            mode, byte_key, sha_key = row["new_mode"], "new_bytes", "new_sha256"
        elif key[0] == "edits":
            declared_path, declared_blob = owners.get(row["path"], row["path"]), row["new_blob"]
            mode, byte_key, sha_key = row.get("new_mode", baseline[original_path]["mode"]), "new_bytes", "new_sha256"
        else:
            declared_path, declared_blob = row["path"], row["blob"]
            mode, byte_key, sha_key = row["mode"], "bytes", "sha256"
        need(declared_path == destination and declared_blob == identity["git_blob"]
             and mode == entry["mode"]
             and (byte_key not in row or row[byte_key] == identity["bytes"])
             and (sha_key not in row or row[sha_key] == identity["sha256"]),
             "Selected diagnostic discrepancy remains unresolved")
        resolutions.append({"collection": key[0], "index": key[1],
                            "original_path": original_path, "current_path": destination,
                            "before_row": observed["row_identity"],
                            "after_row": L.ident(after[event[4]:event[5]]),
                            "current": identity, "mode": mode, "resolved": True})
    need(len(resolutions) == len(diagnostic), "Complete selected discrepancy closure")
    counts = {c: v["counts"][c] + len(appends[c]) for c in COLLECTIONS}
    need(len(baseline) + counts["new_files"] + 1 == len(current),
         "Exact final original/addition/map path accounting")
    need({r["new_path"] for r in appends["moves"]} <= set(inspected) | baseline_destinations,
         "No invented relocation destination")
    return {
        "map": after, "map_evidence": inverse,
        "counts": counts, "original_file_count": len(baseline),
        "current_file_count": len(current), "new_declarations": len(unowned),
        "payload_proofs": payload_proofs,
        "selected_discrepancy_closure": resolutions,
        "extension_versions": [op for s in extension_stages for op in s["operations"]
                               if op["operation"] == "M"],
        "extension_relocations": copy.deepcopy(extension_relocations),
        "all_original_paths_owned": True, "all_current_paths_accounted": True,
        "mathematical_sources_modified": False, "native_acceptance": False,
        "public_validator_result": None, "map_written": False,
        **({"historical_origin_insertion": copy.deepcopy(inverse["historical_origin_insertion"])}
           if historical_origins is not None else {}),
        **({"post_baseline_origin_bindings": [
            {"path": path, "metadata": copy.deepcopy(origin_metadata[path]),
             "current_payload_verified": True, "original_snapshot_membership": None}
            for path in sorted(origin_metadata)]} if origin_metadata else {}),
    }
