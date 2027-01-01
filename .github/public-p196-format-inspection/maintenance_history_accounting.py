"""Fixed post-migration accounting for live branch-history maintenance.

The handler retains branch/ancestry/publication guards. This module accounts
only its two live records, fourteen generated outputs and existing map rows.
It wraps the existing single catalog render to retain failed/partial output
bytes outside the disposable worktree. It runs no native tool or ref operation.

The library writers retain legacy output and exact inverses, with defined
compact-row preimage compatibility. Hunk construction, CSV-cell
validation, the bounded size solver and snapshot/replay primitives are retained
from the reviewed history800 and catalog controls.
"""
from pathlib import Path
import ast
import base64
import copy
import csv
import difflib
import gzip
import hashlib
import io
import itertools
import json
import os
import re
import stat
import subprocess
import sys
import tempfile

import physical_migration as migration
import maintenance_preservation_edits as L
import maintenance_preservation_map as B
import catalog_source_payload as S

BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
MAP = "docs/history/physical_migration.json"
LIVE = {
    "docs/history/repository/branch-consolidation-2026-12-24.json":
        "docs/history/branch-consolidation-2026-12-24.json",
    "docs/history/repository/branch-consolidation-2026-12-24.md":
        "docs/history/BRANCH_CONSOLIDATION_2026-12-24.md",
}
OUTPUTS = (
    "docs/catalog/files.csv", "docs/catalog/sources.json.gz",
    "docs/catalog/projects.json", "docs/catalog/archives.csv.gz",
    "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/catalog/audits.json", "docs/catalog/endpoints.csv",
    "docs/RESEARCH_INDEX.md", "docs/DRAFT_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
    "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
)
CSV_PATH = OUTPUTS[0]
COMPRESSED = "docs/catalog/archives.csv.gz"
BINARY_OUTPUTS = frozenset({COMPRESSED, S.SOURCE_PATH})
MAX_CORRECTIONS = 3
CONTROL_PINS = {
    "tools/research_catalog.py":
        "c0d19f5645455925cd83218f98fb07322741a3a52563fedfb1d4f534f9e9ecc2",
    "tools/source_coverage.py":
        "a38a9122e7751d96e6244d16a6cb1d50ec4ec4cda5e23c8b76ffe8a34bea5774",
    "tools/catalog_source_payload.py":
        "a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550",
    "tools/physical_migration.py":
        "1c3e318b15868bdd7f7413b7eda8eacb25d0219372fd335abafb66987d88814c",
    "tools/maintenance_preservation_edits.py":
        "e1a118013e376e125211ba67c8e03902dcce1e34ac471bab3b17b4ecd503c139",
    "tools/maintenance_preservation_map.py":
        "7d6a0f1240ab0be21964a226bbe1824615708d9bdfab77cd19f1db70a530b9da",
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def exact_text_hunks(before,after):
    """Align complete lines, then express exact changes at original UTF-8 byte offsets."""
    before.decode('utf-8');after.decode('utf-8')
    left,right=before.splitlines(keepends=True),after.splitlines(keepends=True)
    offsets=[0]
    for line in left:offsets.append(offsets[-1]+len(line))
    hunks=[]
    for tag,a,b,c,d in difflib.SequenceMatcher(None,left,right,autojunk=True).get_opcodes():
        if tag!='equal':
            hunks.append({'offset':offsets[a],'old':b''.join(left[a:b]).decode(),'new':b''.join(right[c:d]).decode()})
    return hunks


def binary_delta(before,after,L):
    prefix=0
    while prefix<min(len(before),len(after)) and before[prefix]==after[prefix]:prefix+=1
    suffix=0
    while suffix<min(len(before),len(after))-prefix and before[len(before)-suffix-1]==after[len(after)-suffix-1]:suffix+=1
    old_end=len(before)-suffix if suffix else len(before)
    new_end=len(after)-suffix if suffix else len(after)
    old,new=before[prefix:old_end],after[prefix:new_end]
    need(before[:prefix]+new+before[old_end:]==after,'Binary forward replay')
    need(after[:prefix]+old+after[new_end:]==before,'Binary inverse replay')
    return {'method':'exact-binary-prefix-middle-suffix','offset':prefix,'unchanged_suffix_bytes':suffix,
            'old_middle_base64':base64.b64encode(old).decode(),'new_middle_base64':base64.b64encode(new).decode(),
            'before':L.ident(before),'after':L.ident(after),'forward_exact':True,'inverse_exact':True}


def fields_from_generator(raw):
    values = [ast.literal_eval(node.value) for node in ast.parse(raw).body
              if isinstance(node, ast.Assign)
              and any(isinstance(target, ast.Name) and target.id == "FILE_FIELDS"
                      for target in node.targets)]
    need(len(values) == 1 and values[0][:5] ==
         ["path", "kind", "entry_type", "bytes", "sha256"],
         "Reviewed CSV field order changed")
    return values[0]


def csv_table(raw, fields):
    csv.field_size_limit(32 * 1024 * 1024)
    rows = list(csv.reader(io.StringIO(raw.decode("utf-8"), newline="")))
    need(rows and rows[0] == fields, "CSV header differs from the reviewed generator")
    need(all(len(row) == len(fields) for row in rows[1:]), "Malformed CSV row width")
    return rows


def csv_size_cell(raw, fields, map_path):
    rows = csv_table(raw, fields)
    selected = [(index, row) for index, row in enumerate(rows[1:], 1)
                if row[0] == map_path]
    need(len(selected) == 1, "Expected exactly one map CSV row")
    index, row = selected[0]
    need(row[1:3] == ["generated-input-binding", "generated-input-binding"],
         "Map CSV classification changed")
    need(row[4] == "", "Map SHA exclusion changed")
    need(re.fullmatch(r"[1-9][0-9]*", row[3]) is not None,
         "Map byte length must be a canonical positive decimal")
    if "evidence_status" in fields:
        need(row[fields.index("evidence_status")] == "migration-input-binding-metadata",
             "Map evidence classification changed")
    prefix = re.escape(map_path.encode()) + rb",generated-input-binding,generated-input-binding,"
    matches = list(re.finditer(rb"(?m)^" + prefix + rb"([1-9][0-9]*),", raw))
    need(len(matches) == 1 and matches[0].group(1).decode() == row[3],
         "Map size does not have one exact canonical byte span")
    return int(row[3]), matches[0].span(1), index, rows


def replace_size(seed, value, fields, map_path):
    need(isinstance(value, int) and not isinstance(value, bool) and value > 0,
         "Invalid prospective map length")
    old, (start, end), row_index, before = csv_size_cell(seed, fields, map_path)
    token = str(value).encode()
    final = seed[:start] + token + seed[end:]
    expected = copy.deepcopy(before)
    expected[row_index][3] = str(value)
    need(csv_table(final, fields) == expected, "A CSV field other than map byte length changed")
    need(final[:start] == seed[:start] and final[start + len(token):] == seed[end:],
         "CSV byte change escaped the selected decimal")
    hunks = [] if old == value else [
        {"offset": start, "old": seed[start:end].decode(), "new": token.decode()}]
    return final, hunks


class OverlayFiles:
    def __init__(self, L, changes):
        self.L = L
        self.changes = changes
        self.ident = L.ident
        self.render_row = L.render_row
        self.exact_row_preimage = L.exact_row_preimage

    def bind(self, root, entry):
        if entry["file"] not in self.changes:
            return self.L.bind(root, entry)
        raw = self.changes[entry["file"]]
        need(entry.get("mode", "100644") == "100644"
             and self.L.ident(raw) == entry["identity"], "Rebuilt entry identity mismatch")
        return raw


def solve_size(seed, fields, map_path, first_map, compose):
    """At most three corrections; always alter the original once-rendered CSV."""
    current = first_map
    attempts = []
    initial, _, _, _ = csv_size_cell(seed, fields, map_path)
    if initial == len(current):
        return seed, None, attempts, []
    for number in range(1, MAX_CORRECTIONS + 1):
        proposed = len(current)
        final, delta = replace_size(seed, proposed, fields, map_path)
        state = compose(final)
        current = state["map"]
        attempts.append({"correction": number, "csv_size": proposed,
                         "prospective_map_bytes": len(current),
                         "decimal_width": len(str(proposed)),
                         "fixed_point": proposed == len(current)})
        if proposed == len(current):
            return final, state, attempts, delta
    raise ValueError("No exact map-size fixed point within three offline corrections: "
                     + json.dumps(attempts, sort_keys=True))


def descriptor(body, L):
    raw, mode = body
    return {'identity': L.ident(raw), 'mode': mode}


def indexed(body, L):
    raw, mode = body
    return {'git_blob': L.ident(raw)['git_blob'], 'mode': mode}


def verify_snapshot(repo, bodies, L, label):
    for name, body in bodies.items():
        need(L.read(L.path(repo, name)) == body, label + ': ' + name)


def replay(raw, splices, L):
    pieces, cursor = [], 0
    for splice in splices:
        offset, before, after = splice['offset'], splice['before'].encode(), splice['after'].encode()
        need(offset >= cursor and raw[offset:offset + len(before)] == before, 'Exact transaction map splice preimage')
        pieces.extend((raw[cursor:offset], after)); cursor = offset + len(before)
    return b''.join(pieces + [raw[cursor:]])


def git(repo, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1",
               GIT_TERMINAL_PROMPT="0")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
        env.pop(key, None)
    return subprocess.check_output(
        ["git", "-C", str(repo), *args], env=env, timeout=60)


def index_snapshot(repo):
    raw = git(repo, "ls-files", "--stage", "-z")
    entries = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, name = record.split(b"\t", 1)
        mode, blob, slot = header.decode("ascii").split()
        name = name.decode("utf-8")
        need(slot == "0" and name not in entries,
             "Unmerged or duplicate index entry")
        entries[name] = {"mode": mode, "git_blob": blob}
    return raw, entries


class Custody:
    """Exact external images required before removing this one worktree."""
    def __init__(self, repo, evidence, base):
        self.repo = Path(repo).absolute()
        self.evidence = Path(evidence).absolute()
        self.base = base
        self.expected = {}
        self.states = {}
        self.entries = {}
        self.failures = []
        self.commands = []

    def require_capture(self, directory):
        directory = Path(directory).absolute()
        need(directory.is_relative_to(self.evidence)
             and not directory.is_relative_to(self.repo),
             "Capture must remain inside the external evidence directory")
        self.expected.setdefault(str(directory), False)

    def complete_capture(self, state):
        key = str(state["out"])
        need(key in self.expected and state["repo"] == self.repo
             and state["base"] == self.base and state.get("custody") is self,
             "Unexpected custody capture")
        self.states[key] = state
        self.expected[key] = True

    def remember(self, out, entry):
        target = Path(out) / entry["file"]
        need(target.is_relative_to(self.evidence)
             and not target.is_relative_to(self.repo),
             "Custody evidence escaped its external directory")
        name = target.relative_to(self.evidence).as_posix()
        need(name not in self.entries, "Duplicate custody evidence member")
        self.entries[name] = {**copy.deepcopy(entry), "file": name}

    def remember_existing(self, target):
        try:
            target = Path(target).absolute()
            name = target.relative_to(self.evidence).as_posix()
            raw, mode = L.read(L.path(self.evidence, name))
            need(mode == "100644", "Evidence log mode changed")
            need(L.read(target) == (raw, mode), "Evidence log changed during capture")
            self.remember(self.evidence, {
                "file": name, "identity": L.ident(raw), "mode": mode})
        except BaseException as error:
            self.failed("existing-evidence:" + str(target), error)
            raise

    def failed(self, phase, error):
        self.failures.append({"phase": phase, "error_type": type(error).__name__,
                              "error": str(error)})


def custody_failure(custody, phase, error):
    if custody is not None:
        custody.failed(phase, error)


def save(out, name, raw, *, custody=None):
    try:
        need(type(raw) is bytes and len(raw) <= S.PHYSICAL_LIMIT,
             "Unchanged physical evidence-file bound")
        target = L.path(out, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        target.chmod(0o644)
        entry = {"file": name, "identity": L.ident(raw), "mode": "100644"}
        need(L.read(target) == (raw, "100644"), "Evidence full readback differs: " + name)
        if custody is not None:
            custody.remember(out, entry)
        return entry
    except BaseException as error:
        custody_failure(custody, "evidence-write-or-readback:" + name, error)
        raise


def save_json(out, name, value, *, custody=None):
    return save(out, name, L.enc(value), custody=custody)


def complete_json_transport(name, value):
    """Use exact bounded parts when a complete inverse exceeds one physical file."""
    raw = L.enc(value)
    need(len(raw) <= 2147483648, "Complete JSON evidence bound")
    whole = L.ident(raw)
    if len(raw) <= S.PHYSICAL_LIMIT:
        return {name: raw}, {"logical_identity": whole,
                            "physical_index": {"file": name, "identity": whole, "mode": "100644"}}
    size = min(4194304, S.PHYSICAL_LIMIT)
    need(type(size) is int and size > 0, "Positive bounded evidence part")
    pieces, parts = {}, []
    for number, offset in enumerate(range(0, len(raw), size)):
        key = name + ".parts/%04d.bin" % number
        body = raw[offset:offset + size]
        pieces[key] = body
        parts.append({"file": key, "offset": offset, "identity": L.ident(body), "mode": "100644"})
    document = {"schema": "p196.maintenance-preservation.multipart-json.v1",
                "original_name": name, "encoding": "utf-8", "whole": whole,
                "parts": parts, "part_byte_limit": size, "complete_byte_inverse": True}
    index = L.enc(document)
    need(len(index) <= S.PHYSICAL_LIMIT and len(raw) + len(index) <= 2147483648,
         "Multipart inverse including index stays bounded")
    pieces[name] = index
    need(b"".join(pieces[p["file"]] for p in parts) == raw,
         "Complete logical inverse bytes retained")
    return pieces, {"logical_identity": whole,
                    "physical_index": {"file": name, "identity": L.ident(index), "mode": "100644"},
                    "multipart": document}


def verify_complete_json_transport(out, transport):
    def exact_identity(value, limit):
        need(type(value) is dict and set(value) == {"bytes","sha256","git_blob"}
             and type(value["bytes"]) is int and 0 <= value["bytes"] <= limit
             and type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
             and type(value["git_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
             "Exact typed bounded evidence identity")
    need(type(transport) is dict and set(transport) in (
         {"logical_identity","physical_index"}, {"logical_identity","physical_index","multipart"}),
         "Exact complete JSON transport domain")
    exact_identity(transport["logical_identity"], 2147483648)
    index = transport["physical_index"]
    need(type(index) is dict and set(index) == {"file","identity","mode"}
         and type(index["file"]) is str and index["mode"] == "100644",
         "Exact physical proof index")
    exact_identity(index["identity"], S.PHYSICAL_LIMIT)
    body = L.bind(out, index)
    if "multipart" not in transport:
        need(L.ident(body) == transport["logical_identity"], "Exact complete small JSON proof")
        return
    document = transport["multipart"]
    need(type(document) is dict and set(document) == {
         "schema","original_name","encoding","whole","parts","part_byte_limit","complete_byte_inverse"}
         and document["schema"] == "p196.maintenance-preservation.multipart-json.v1"
         and document["original_name"] == index["file"] and document["encoding"] == "utf-8"
         and type(document["part_byte_limit"]) is int
         and document["part_byte_limit"] == min(4194304,S.PHYSICAL_LIMIT)
         and document["complete_byte_inverse"] is True
         and body == L.enc(document) and document["whole"] == transport["logical_identity"],
         "Exact complete multipart inverse index")
    exact_identity(document["whole"], 2147483648)
    limit = document["part_byte_limit"]
    need(S.PHYSICAL_LIMIT < document["whole"]["bytes"] <= 2147483648
         and type(document["parts"]) is list
         and len(document["parts"]) == (document["whole"]["bytes"]+limit-1)//limit,
         "Complete bounded multipart domain")
    sha = hashlib.sha256()
    git_sha = hashlib.sha1(b"blob " + str(document["whole"]["bytes"]).encode() + b"\0")
    count = 0
    for number, part in enumerate(document["parts"]):
        need(type(part) is dict and set(part) == {"file","offset","identity","mode"}
             and part["file"] == document["original_name"] + ".parts/%04d.bin" % number
             and type(part["offset"]) is int and part["offset"] == count
             and part["mode"] == "100644", "Exact ordered bounded inverse part")
        exact_identity(part["identity"], limit)
        need(part["identity"]["bytes"] == min(limit,document["whole"]["bytes"]-count),
             "Every complete inverse part length")
        raw = L.bind(out, {key: part[key] for key in ("file", "identity", "mode")})
        count += len(raw); sha.update(raw); git_sha.update(raw)
    need({"bytes": count, "sha256": sha.hexdigest(), "git_blob": git_sha.hexdigest()}
         == document["whole"], "Whole inverse proof readback")
    folder = L.path(out, document["original_name"] + ".parts")
    need({p.name for p in folder.iterdir()} == {Path(p["file"]).name for p in document["parts"]},
         "No omitted or extra inverse part file")


def save_complete_json(out, name, value, *, custody=None):
    files, transport = complete_json_transport(name, value)
    for path, raw in files.items():
        save(out, path, raw, custody=custody)
    verify_complete_json_transport(out, transport)
    return transport


def external_directory(path, repo):
    path = Path(path).absolute()
    need(path.resolve() == path and not path.is_relative_to(repo),
         "Evidence must be an unredirected directory outside the worktree")
    for ancestor in (path, *path.parents):
        need(not ancestor.is_symlink(), "Evidence path contains a symlink")
    path.mkdir(parents=True, exist_ok=False)
    return path


def dependencies(repo):
    bodies = {}
    for name, digest in CONTROL_PINS.items():
        raw, mode = L.read(L.path(repo, name))
        need(mode == "100644" and L.ident(raw)["sha256"] == digest,
             "Reviewed accounting dependency changed: " + name)
        bodies[name] = (raw, mode)
    for module, name in (
            (L, "tools/maintenance_preservation_edits.py"),
            (B, "tools/maintenance_preservation_map.py"),
            (migration, "tools/physical_migration.py"),
            (S, "tools/catalog_source_payload.py")):
        raw, mode = L.read(Path(module.__file__).resolve())
        need((raw, mode) == bodies[name],
             "Loaded dependency differs from the worktree source: " + name)
    name = "tools/maintenance_history_accounting.py"
    own = L.read(Path(__file__).resolve())
    need(own[1] == "100644" and L.read(L.path(repo, name)) == own,
         "Loaded maintenance accounting source differs from the worktree")
    bodies[name] = own
    generator = bodies["tools/research_catalog.py"][0]
    outputs = [ast.literal_eval(node.value) for node in ast.parse(generator).body
               if isinstance(node, ast.Assign)
               and any(isinstance(target, ast.Name) and target.id == "OUTPUTS"
                       for target in node.targets)]
    need(outputs == [OUTPUTS], "The exact fourteen catalog outputs changed")
    need(migration._GENERATED_COMPRESSED == {COMPRESSED},
         "The reviewed compressed-output restoration contract changed")
    return bodies, fields_from_generator(generator)


def selected_rows(raw_map, paths, live):
    selected = {name: {"move": None, "edit": None} for name in paths}
    old_names = {name: LIVE[name] if live else S.LEGACY_PATH if name == S.SOURCE_PATH else name
                 for name in paths}
    by_old = {old: name for name, old in old_names.items()}
    protected = set(paths) | set(by_old)
    baseline = schema = None
    for event in B.events(raw_map):
        if event[:2] == ("value", "base_commit"):
            baseline = event[2]
        if event[:2] == ("value", "schema_version"):
            schema = event[2]
        if event[0] != "row":
            continue
        collection, row = event[1], event[3]
        claims = {row.get(key) for key in ("path", "old_path", "new_path")} & protected
        if not claims:
            continue
        if collection == "moves":
            name = by_old.get(row.get("old_path"))
            need(name is not None and row.get("new_path") == name
                 and (live or name == S.SOURCE_PATH and row.get("old_path") == S.LEGACY_PATH),
                 "Unexpected move owner in the maintenance scope")
            if not live:
                S.selected_transition(row.get("catalog_source_encoding"))
            need(selected[name]["move"] is None, "Duplicate live-history move")
            selected[name]["move"] = row
        elif collection == "edits":
            name = row.get("path")
            need(name in selected and selected[name]["edit"] is None,
                 "Unexpected or duplicate maintenance edit owner")
            selected[name]["edit"] = row
        else:
            raise ValueError("Maintenance source was relabeled as a new file")
    need(type(schema) is int and schema == 1 and baseline == BASE,
         "The original physical-migration baseline changed")
    if live:
        need(all(value["move"] is not None for value in selected.values()),
             "Both live histories require their existing canonical move")
    return selected, old_names


def capture(repo, directory, base, *, live, custody=None):
    if custody is not None:
        custody.require_capture(directory)
    repo = Path(repo).absolute()
    need(repo.resolve() == repo and not repo.is_symlink(),
         "Unredirected maintenance worktree required")
    need(re.fullmatch(r"[0-9a-f]{40}", base) is not None,
         "Exact maintenance base required")
    need(git(repo, "rev-parse", "--show-toplevel").decode().strip() == str(repo)
         and git(repo, "rev-parse", "HEAD").decode().strip() == base
         and git(repo, "rev-parse", "--abbrev-ref", "HEAD").strip() == b"HEAD",
         "The detached maintenance source/base changed")
    paths = tuple(LIVE) if live else OUTPUTS
    controls, fields = dependencies(repo)
    index_raw, index_entries = index_snapshot(repo)
    raw_map, map_mode = L.read(L.path(repo, MAP))
    need(map_mode == "100644" and index_entries.get(MAP, {}).get("mode") == "100644",
         "Migration map worktree/index mode changed")
    if live:
        need(index_entries[MAP]["git_blob"] == L.ident(raw_map)["git_blob"],
             "History preparation requires the unchanged indexed map")
    rows, old_names = selected_rows(raw_map, paths, live)
    tree = {}
    for entry in git(repo, "ls-tree", "-z", BASE, "--", *old_names.values()).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split()
        name = name.decode("utf-8")
        need(name not in tree, "Duplicate original tree entry")
        tree[name] = {"mode": mode, "kind": kind, "git_blob": blob}
    need(set(tree) == set(old_names.values()), "Original maintenance source is absent")
    sources = []
    before = {MAP: (raw_map, map_mode)}
    for name in paths:
        old = old_names[name]
        entry = tree[old]
        need(entry["kind"] == "blob" and entry["mode"] == "100644",
             "Original maintenance source type/mode changed")
        original = git(repo, "cat-file", "blob", entry["git_blob"])
        need(L.ident(original)["git_blob"] == entry["git_blob"],
             "Original maintenance blob differs")
        previous_name = name
        relocating = not live and name == S.SOURCE_PATH and rows[name]["move"] is None
        if relocating:
            need(not L.path(repo, name).exists() and not L.path(repo, name).is_symlink()
                 and rows[name]["edit"] is None, "Source-catalog destination must be absent before encoding")
            previous_name = S.LEGACY_PATH
        prior, mode = L.read(L.path(repo, previous_name))
        need(mode == "100644" and index_entries.get(previous_name) == indexed((prior, mode), L),
             "Maintenance source mode or indexed preimage changed: " + name)
        move, edit = rows[name]["move"], rows[name]["edit"]
        if not live and name == S.SOURCE_PATH:
            need(L.ident(original) == S.TRANSITION["original"],
                 "Exact original source-catalog owner")
            if relocating:
                need(L.ident(prior) == S.TRANSITION["prior"] and prior == original,
                     "Exact unchanged source-catalog preimage before encoding")
            else:
                S.source_catalog_receipt(prior)
        if move:
            need(move["old_mode"] == move["new_mode"] == mode
                 and move.get("reference_policy") == "live"
                 and move.get("immutable", False) is False,
                 "A frozen history or changed mode cannot enter live maintenance")
            need(not L.path(repo, old).exists() and not L.path(repo, old).is_symlink(),
                 "Retired history source path reappeared")
        for row in (move, edit):
            if row is None:
                continue
            need(row.get("old_blob") == entry["git_blob"]
                 and row.get("new_blob") == L.ident(prior)["git_blob"],
                 "Current maintenance bytes differ from their owning row")
            need(isinstance(row.get("reason"), str) and row["reason"].strip(),
                 "Maintenance row lacks its preservation reason")
            for key, value in (
                    ("old_sha256", L.ident(original)["sha256"]),
                    ("new_sha256", L.ident(prior)["sha256"]),
                    ("old_bytes", len(original)), ("new_bytes", len(prior)),
                    ("old_mode", mode), ("new_mode", mode)):
                if key in row:
                    need(type(row[key]) is type(value) and row[key] == value,
                         "Existing maintenance identity field differs: " + key)
            need(row.get("immutable", False) is False
                 and row.get("reference_policy") != "historical",
                 "Historical payload cannot be rewritten by maintenance")
        if live and edit:
            need(edit.get("reference_policy") == "live",
                 "Existing history edit is not explicitly live")
        if original == prior:
            need(edit is None, "Stale maintenance edit row")
            old_hunks = []
        else:
            need(edit is not None, "Changed maintenance source has no edit row")
            if "content_edits" in edit:
                old_hunks = edit["content_edits"]
                need(migration.restore_edits(prior, old_hunks) == original,
                     "Existing original-baseline inverse differs")
            else:
                need(not live, "Live-history inverse hunks are absent")
                old_hunks = [] if name in BINARY_OUTPUTS else exact_text_hunks(original, prior)
        before[previous_name] = (prior, mode)
        sources.append({"path": name, "previous_path": previous_name, "relocating": relocating,
                        "original_path": old, "mode": mode,
                        "tree": entry, "original": original, "prior": prior,
                        "move": copy.deepcopy(move), "edit": copy.deepcopy(edit),
                        "old_hunks": copy.deepcopy(old_hunks)})
    verify_snapshot(repo, before, L, "Validated maintenance preimage changed")
    verify_snapshot(repo, controls, L, "Accounting dependency changed")
    need(index_snapshot(repo)[0] == index_raw, "Index changed during capture")
    out = external_directory(directory, repo)
    source_receipts = []
    for number, source in enumerate(sources):
        prefix = "sources/" + str(number).zfill(2)
        source_receipts.append({
            "path": source["path"], "previous_path": source["previous_path"],
            "relocating": source["relocating"], "original_path": source["original_path"],
            "mode": source["mode"], "original_tree_entry": source["tree"],
            "original": save(out, prefix + ".original", source["original"], custody=custody),
            "prior": save(out, prefix + ".prior", source["prior"], custody=custody),
            "move_before": save_json(out, prefix + ".move.json", source["move"], custody=custody),
            "edit_before": save_json(out, prefix + ".edit.json", source["edit"], custody=custody),
            "original_to_prior_hunks": source["old_hunks"],
        })
    capture_document = {
        "schema": "p196.maintenance-preservation-capture.v1",
        "kind": "live-history" if live else "catalog", "maintenance_base": base,
        "preservation_baseline": BASE, "repo": str(repo), "paths": list(paths),
        "map": L.ident(raw_map),
        "map_image": save(out, "map-before.json.gz", gzip.compress(raw_map, mtime=0), custody=custody),
        "index": save(out, "index-before.bin", index_raw, custody=custody),
        "controls": {name: save(out, "controls/" + name, body[0], custody=custody)
                     for name, body in controls.items()},
        "sources": source_receipts, "native_acceptance_claimed": False,
    }
    capture_entry = save_json(out, "capture.json", capture_document, custody=custody)
    state = {"repo": repo, "out": out, "base": base, "live": live,
            "paths": paths, "map": raw_map, "before": before, "controls": controls,
            "fields": fields, "index": index_raw, "sources": sources,
            "capture_sha256": capture_entry["identity"]["sha256"],
            "catalog_invocations": 0, "custody": custody}
    if custody is not None:
        custody.complete_capture(state)
    return state



def update_catalog_map(raw_map, overlay, packet, reader):
    """Keep the maintained writer literal; admit only the named first gzip move."""
    first_moves = [op for op in overlay["operations"]
                   if op["operation"] == "append" and op["collection"] == "moves"]
    if not first_moves:
        return B.update(raw_map, overlay, packet, reader)
    need(len(first_moves) == 1, "One exact source-catalog first-encoding move")
    operation = first_moves[0]
    need(set(operation) == {"operation","collection","selector","after"}
         and operation["selector"] == {"old_path": S.LEGACY_PATH},
         "Only the fixed source-catalog move append")
    move = json.loads(reader.bind(packet, operation["after"]))
    S.selected_transition(move.get("catalog_source_encoding"))
    need(set(move) == {"old_path","new_path","old_blob","new_blob","old_sha256","new_sha256",
                       "old_bytes","new_bytes","old_mode","new_mode","reference_policy",
                       "immutable","reason","catalog_source_encoding"}
         and move["old_path"] == S.LEGACY_PATH and move["new_path"] == S.SOURCE_PATH
         and move["old_blob"] == S.TRANSITION["original"]["git_blob"]
         and move["old_sha256"] == S.TRANSITION["original"]["sha256"]
         and type(move["old_bytes"]) is int and move["old_bytes"] == S.TRANSITION["original"]["bytes"]
         and type(move["new_bytes"]) is int and 18 <= move["new_bytes"] <= S.PHYSICAL_LIMIT
         and type(move["new_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}",move["new_blob"])
         and type(move["new_sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}",move["new_sha256"])
         and move["old_mode"] == move["new_mode"] == "100644"
         and move["reference_policy"] == "live" and move["immutable"] is False
         and move["reason"] == "Store the complete generated source JSON in lossless deterministic gzip.",
         "Exact original owner and complete gzip move tuple")
    count = position = None
    for event in B.events(raw_map):
        if event[0] == "row" and event[1] == "moves":
            row = event[3]
            need(row.get("old_path") != S.LEGACY_PATH and row.get("new_path") != S.SOURCE_PATH,
                 "No prior or conflicting source-catalog move")
        if event[:2] == ("end","moves"):
            count,position = event[2],event[3]
    need(type(count) is int and count > 0 and type(position) is int,
         "Existing nonempty moves array for the finite first-encoding splice")
    ordinary = copy.deepcopy(overlay)
    ordinary["operations"] = [op for op in overlay["operations"] if op is not operation]
    middle, previous = B.update(raw_map, ordinary, packet, reader)
    appended = b",\n" + L.render_row(move)
    steps = copy.deepcopy(previous["forward"])
    steps.append({"offset":position,"before":"","after":appended.decode("utf-8"),
                  "collection":"moves","selector":{"old_path":S.LEGACY_PATH}})
    steps.sort(key=lambda row:row["offset"])
    pieces, inverse, cursor, delta = [], [], 0, 0
    for row in steps:
        offset = row["offset"]
        before,after = row["before"].encode("utf-8"),row["after"].encode("utf-8")
        need(type(offset) is int and offset >= cursor
             and raw_map[offset:offset+len(before)] == before,
             "Complete named encoding splice preimage")
        pieces.extend((raw_map[cursor:offset],after))
        inverse.append({"offset":offset+delta,"before":row["after"],"after":row["before"]})
        cursor=offset+len(before);delta+=len(after)-len(before)
    final = b"".join(pieces+[raw_map[cursor:]])
    need(len(final) <= S.PHYSICAL_LIMIT, "Unchanged physical manifest cap")
    def expected_events():
        for event in B.events(middle):
            if event[:2] == ("end","moves"):
                need(event[2] == count, "Literal maintained writer did not append moves")
                yield ("row","moves",count,move)
                yield ("end","moves",count+1)
            else:
                yield B.decoded(event)
    missing = object()
    compared = 0
    for wanted,actual in itertools.zip_longest(expected_events(),
                                              (B.decoded(e) for e in B.events(final)),
                                              fillvalue=missing):
        need(wanted == actual, "Complete decoded first-encoding map comparison")
        compared += 1
    need(replay(final,inverse,L) == raw_map, "Whole original map inverse after named move append")
    evidence = copy.deepcopy(previous)
    evidence.update(map_after=L.ident(final),forward=steps,inverse=inverse,
                    applied_operations=previous["applied_operations"]+1,
                    decoded_events_compared=compared)
    evidence["source_catalog_move_append"] = {
        "selection":copy.deepcopy(S.TRANSITION),"move_row":L.ident(L.render_row(move)),
        "unchanged_writer_after":L.ident(middle),
        "unchanged_writer_evidence":L.ident(L.enc(previous)),
        "whole_named_move_and_map_inverse":True}
    return final,evidence


def compose(state, finals):
    need(set(finals) == set(state["paths"])
         and all(type(raw) is bytes for raw in finals.values()),
         "Exact maintenance payload scope required")
    files, operations, patches, transports = {}, [], {}, {}
    def entry(name, raw):
        need(name not in files, "Duplicate prepared evidence member")
        files[name] = raw
        return {"file": name, "identity": L.ident(raw), "mode": "100644"}
    def row_entry(name, row):
        return entry(name, L.enc(row))
    def proof_entry(name, value):
        pieces, transport = complete_json_transport(name, value)
        for path, raw in pieces.items():
            entry(path, raw)
        transports[name] = transport
        return transport
    for number, source in enumerate(state["sources"]):
        name, original, prior = source["path"], source["original"], source["prior"]
        final = finals[name]
        if name == S.SOURCE_PATH and not state["live"]:
            S.source_catalog_receipt(final)
        if final == prior:
            continue
        need(final != original, "A return to the original baseline needs separate edit-row reconciliation")
        prefix = "prepared/" + str(number).zfill(2)
        if name in BINARY_OUTPUTS:
            need(not state["live"], "Binary history rewriting is forbidden")
            patch = {"original_to_final": binary_delta(original, final, L),
                     "prior_to_final": binary_delta(prior, final, L),
                     "restoration_contract": "The unchanged consumer restores the exact original Git blob for this named generated compressed output."}
            hunks = None
        else:
            incremental = exact_text_hunks(prior, final)
            if state["live"]:
                hunks, composition = L.compose(
                    original, source["old_hunks"], prior, incremental, final)
            else:
                hunks = exact_text_hunks(original, final)
                composition = {"method": "accepted-original-to-final-line-hunks"}
            need(L.forward(original, hunks) == final
                 and migration.restore_edits(final, hunks) == original
                 and L.forward(prior, incremental) == final
                 and migration.restore_edits(final, incremental) == prior,
                 "Exact original/prior/final text inverse failed")
            patch = {"original_to_final": hunks, "prior_to_final": incremental,
                     "original": L.ident(original), "prior": L.ident(prior),
                     "final": L.ident(final), "composition": composition,
                     "all_forward_inverse_checks_pass": True}
        if source.get("relocating", False):
            patch["path_transition"] = {
                "old_path": S.LEGACY_PATH, "new_path": S.SOURCE_PATH,
                "before": L.ident(prior), "after": L.ident(final),
                "selection": copy.deepcopy(S.TRANSITION),
                "decoded": S.source_catalog_receipt(final),
                "original_owner_preserved": True,
            }
        patch_entry = proof_entry(prefix + ".patch.json", patch)
        patches[name] = patch
        before = source["edit"]
        after = copy.deepcopy(before) if before is not None else {
            "path": name, "old_blob": L.ident(original)["git_blob"],
            "old_sha256": L.ident(original)["sha256"], "old_bytes": len(original),
            "old_mode": source["mode"], "new_mode": source["mode"],
            "reason": "Maintain this fixed live-history or generated catalog payload while preserving its exact original517 bytes.",
        }
        after.update(new_blob=L.ident(final)["git_blob"],
                     new_sha256=L.ident(final)["sha256"], new_bytes=len(final))
        if hunks:
            after["content_edits"] = hunks
        else:
            after.pop("content_edits", None)
        if state["live"]:
            after["reference_policy"] = "live"
        history_key = "maintenance_history_followups" if state["live"] else "generated_output_followups"
        prior_followups = after.get(history_key, [])
        need(isinstance(prior_followups, list), "Malformed prior maintenance followups")
        after[history_key] = copy.deepcopy(prior_followups) + [{
            "maintenance_base_commit": state["base"],
            "capture_manifest_sha256": state["capture_sha256"],
            "preservation_baseline": BASE,
            "prior": L.ident(prior), "final": L.ident(final),
            "exact_patch_sha256": patch_entry["logical_identity"]["sha256"],
            "control": L.ident(state["controls"]["tools/maintenance_history_accounting.py"][0]),
            "original517_inverse_exact": True,
            "prior_row_and_payload": "Retained in the exact external capture and unchanged parent commit.",
            "earlier_intake_metadata": "Historical observations retained unchanged; no refreshed acceptance is inferred.",
            "native_acceptance_claim": False,
        }]
        if source.get("relocating", False):
            new_move = {
                "old_path": S.LEGACY_PATH, "new_path": S.SOURCE_PATH,
                "old_blob": L.ident(original)["git_blob"], "new_blob": L.ident(final)["git_blob"],
                "old_sha256": L.ident(original)["sha256"], "new_sha256": L.ident(final)["sha256"],
                "old_bytes": len(original), "new_bytes": len(final),
                "old_mode": "100644", "new_mode": "100644",
                "reference_policy": "live", "immutable": False,
                "reason": "Store the complete generated source JSON in lossless deterministic gzip.",
                "catalog_source_encoding": copy.deepcopy(S.TRANSITION),
            }
            operations.append({
                "operation": "append", "collection": "moves",
                "selector": {"old_path": S.LEGACY_PATH},
                "after": row_entry(prefix + ".move.after.json", new_move),
            })
        if source["move"] is not None:
            old_move = source["move"]
            new_move = copy.deepcopy(old_move)
            new_move["new_blob"] = L.ident(final)["git_blob"]
            for key, value in (("new_sha256", L.ident(final)["sha256"]), ("new_bytes", len(final))):
                if key in new_move:
                    new_move[key] = value
            operations.append({
                "operation": "replace", "collection": "moves",
                "selector": {"old_path": source["original_path"]},
                "before": row_entry(prefix + ".move.before.json", old_move),
                "after": row_entry(prefix + ".move.after.json", new_move),
            })
        operation = {
            "operation": "replace" if before is not None else "append",
            "collection": "edits", "selector": {"path": name},
            "after": row_entry(prefix + ".edit.after.json", after),
        }
        if before is not None:
            operation["before"] = row_entry(prefix + ".edit.before.json", before)
        operations.append(operation)
    overlay = {"schema": "p196.maintenance-preservation-overlay.v1",
               "base_commit": BASE, "maintenance_base": state["base"],
               "paths": list(state["paths"]), "operations": operations}
    new_map, evidence = update_catalog_map(
        state["map"], overlay, state["out"], OverlayFiles(L, files))
    need(replay(new_map, evidence["inverse"], L) == state["map"],
         "Complete migration-map inverse failed")
    return {"map": new_map, "evidence": evidence, "overlay": overlay,
            "files": files, "patches": patches, "proof_transports": transports, "finals": dict(finals)}


def preserve_observed(state, label):
    """Retain actual disposable-worktree bytes, including failed partial writes."""
    out = state["out"]
    custody = state.get("custody")
    records, errors = {}, []
    for number, name in enumerate((*state["paths"], MAP)):
        record = {"path": name}
        try:
            safe = L.path(state["repo"], name)
            metadata = safe.lstat()
            record["stat_mode"] = stat.S_IFMT(metadata.st_mode)
            if not stat.S_ISREG(metadata.st_mode):
                record["status"] = "NONREGULAR"
                errors.append(name)
            else:
                raw, mode = L.read(safe)
                encoded = gzip.compress(raw, mtime=0) if name == MAP else raw
                record.update(status="CAPTURED", mode=mode, raw_identity=L.ident(raw),
                              codec="gzip" if name == MAP else "raw",
                              image=save(out, label + "/" + str(number).zfill(2) + ".bin", encoded, custody=custody))
        except (OSError, ValueError) as error:
            record.update(status="UNAVAILABLE", error_type=type(error).__name__,
                          error=str(error))
            errors.append(name)
        records[name] = record
    document = {"schema": "p196.maintenance-observed-bytes.v1",
                "status": "CAPTURED" if not errors else "INCOMPLETE",
                "phase": label, "records": records, "errors": errors}
    if errors:
        custody_failure(custody, label,
                        ValueError("Required observed bytes are incomplete: " + ", ".join(errors)))
    save_json(out, label + ".json", document, custody=custody)
    return document


def apply_result(state, result, observed):
    """Apply only prepared owned payload/map bytes; never stage or update refs."""
    need(set(observed) == set(state["paths"]), "Incomplete immediate source preimages")
    before = {name: (raw, "100644") for name, raw in observed.items()}
    before[MAP] = (state["map"], "100644")
    after = {name: (raw, "100644") for name, raw in result["finals"].items()}
    after[MAP] = (result["map"], "100644")
    out = state["out"]
    custody = state.get("custody")
    changed, pending = [], []
    try:
        for name, raw in result["files"].items():
            save(out, name, raw, custody=custody)
        for transport in result["proof_transports"].values():
            verify_complete_json_transport(out, transport)
        images = {}
        for number, name in enumerate(before):
            images[name] = {}
            for label, body in (("before", before[name]), ("prepared", after[name])):
                raw, mode = body
                encoded = gzip.compress(raw, mtime=0) if name == MAP else raw
                images[name][label] = {
                    "image": save(out, "transaction/" + str(number).zfill(2) + "." + label, encoded, custody=custody),
                    "codec": "gzip" if name == MAP else "raw",
                    "source": descriptor(body, L),
                }
        save_json(out, "prepared-overlay.json", result["overlay"], custody=custody)
        save_complete_json(out, "map-splices-and-inverse.json", result["evidence"], custody=custody)
        transaction = {
            "schema": "p196.maintenance-preservation-transaction.v1",
            "maintenance_base": state["base"], "preservation_baseline": BASE,
            "capture_manifest_sha256": state["capture_sha256"],
            "owned_paths": list(before), "images": images,
            "map_before": L.ident(state["map"]), "map_after": L.ident(result["map"]),
            "index_before": L.ident(state["index"]),
            "source_rows_changed": len(result["overlay"]["operations"]),
            "full_map_inverse_exact": True, "all_unrelated_map_bytes_preserved": True,
            "catalog_invocations": state["catalog_invocations"],
            "native_acceptance_claimed": False, "index_or_ref_updates": 0,
        }
        save_json(out, "transaction.json", transaction, custody=custody)
        verify_snapshot(state["repo"], before, L, "Immediate maintenance preimage changed")
        verify_snapshot(state["repo"], state["controls"], L, "Accounting source changed")
        need(index_snapshot(state["repo"])[0] == state["index"],
             "Index changed before maintenance accounting")
        for name, body in after.items():
            if body == before[name]:
                continue
            target = L.path(state["repo"], name)
            with tempfile.NamedTemporaryFile(
                    prefix=".p196-accounting-", dir=target.parent, delete=False) as stream:
                temporary = Path(stream.name)
                pending.append(temporary)
                stream.write(body[0])
                stream.flush()
                os.fsync(stream.fileno())
            temporary.chmod(0o644)
            need(L.read(target) == before[name], "Immediate owned preimage changed")
            os.replace(temporary, target)
            pending.remove(temporary)
            changed.append(name)
        verify_snapshot(state["repo"], after, L, "Maintenance postimage differs")
        verify_snapshot(state["repo"], state["controls"], L, "Accounting source changed")
        need(index_snapshot(state["repo"])[0] == state["index"],
             "Index changed during maintenance accounting")
        actual = preserve_observed(state, "applied-observed")
        need(not actual["errors"], "Applied source evidence is incomplete")
        save_json(out, "receipt.json", {
            **transaction, "status": "APPLIED_PRESERVATION_ACCOUNTING",
            "changed_paths": changed, "publication_or_native_acceptance": "not-assessed",
        }, custody=custody)
    except BaseException as error:
        try:
            preserve_observed(state, "failed-application-observed")
            save_json(out, "failure.json", {
                "status": "INCOMPLETE_PRESERVATION_ACCOUNTING",
                "error_type": type(error).__name__, "error": str(error),
                "changed_paths": changed,
                "recovery": "Cleanup requires verified complete external custody. An incomplete capture retains the actual worktree; no main/ref recovery is attempted.",
            }, custody=custody)
        except BaseException as capture_error:
            custody_failure(custody, "failed-application-capture", capture_error)
        raise
    finally:
        for temporary in pending:
            try:
                temporary.unlink()
            except OSError:
                pass


def update_history(repo, directory, base, payloads, *, custody=None):
    root = Path(directory).absolute()
    if custody is not None:
        custody.require_capture(root / "accounting")
    state = None
    incoming_preserved = False
    try:
        need(set(payloads) == set(LIVE)
             and all(type(raw) is bytes for raw in payloads.values()),
             "Both exact live-history payloads are required")
        root = external_directory(root, Path(repo).absolute())
        incoming = {
            name: save(root, "incoming/" + str(number).zfill(2) + ".bin", raw,
                       custody=custody)
            for number, (name, raw) in enumerate(payloads.items())}
        save_json(root, "incoming.json", {
            "maintenance_base": base, "paths": incoming,
            "native_acceptance_claimed": False,
        }, custody=custody)
        incoming_preserved = True
        state = capture(repo, root / "accounting", base, live=True, custody=custody)
        result = compose(state, payloads)
        apply_result(state, result, {
            source["path"]: source["prior"] for source in state["sources"]})
    except BaseException as error:
        try:
            if state is not None:
                preserve_observed(state, "history-failure-observed")
            save_json(root, "failure.json", {
                "status": "LIVE_HISTORY_ACCOUNTING_FAILED",
                "error_type": type(error).__name__, "error": str(error),
                "incoming_payloads_preserved": incoming_preserved,
            }, custody=custody)
        except BaseException as capture_error:
            custody_failure(custody, "history-failure-capture", capture_error)
        raise


def capture_catalog(repo, directory, base, *, custody=None):
    return capture(repo, directory, base, live=False, custody=custody)


def run_catalog(state, args, log, *, timeout):
    """Wrap exactly the handler's original one-render command and retain outputs."""
    need(not state["live"] and state["catalog_invocations"] == 0,
         "A maintenance capture permits exactly one catalog invocation")
    need(list(args) == [sys.executable, "-B", "tools/research_catalog.py", "--write"]
         and timeout == 1500, "Unexpected catalog command or bound")
    log = Path(log).absolute()
    need(log.resolve() == log and not log.is_relative_to(state["repo"]),
         "Catalog log must remain outside the maintenance worktree")
    verify_snapshot(state["repo"], state["before"], L, "Catalog preimage changed")
    verify_snapshot(state["repo"], state["controls"], L, "Catalog controls changed")
    need(index_snapshot(state["repo"])[0] == state["index"],
         "Index changed before the catalog render")
    custody = state.get("custody")
    state["catalog_invocations"] = 1
    command = {"argv": list(args), "timeout_seconds": timeout,
               "native_execution": False, "returncode": None}
    try:
        with log.open("xb") as stream:
            completed = subprocess.run(
                list(args), cwd=state["repo"], stdout=stream,
                stderr=subprocess.STDOUT, shell=False, timeout=timeout)
            stream.flush()
            os.fsync(stream.fileno())
    except BaseException as error:
        command.update(error_type=type(error).__name__, error=str(error))
        state["render_failure"] = copy.deepcopy(command)
        if custody is not None:
            custody.commands.append(copy.deepcopy(command))
        try:
            if custody is not None:
                custody.remember_existing(log)
            save_json(state["out"], "catalog-command.json", command, custody=custody)
            preserve_observed(state, "after-failed-render-observed")
        except BaseException as capture_error:
            custody_failure(custody, "failed-render-capture", capture_error)
        raise
    command["returncode"] = completed.returncode
    state["render_returncode"] = completed.returncode
    if custody is not None:
        custody.commands.append(copy.deepcopy(command))
    try:
        if custody is not None:
            custody.remember_existing(log)
        save_json(state["out"], "catalog-command.json", command, custody=custody)
        observed = preserve_observed(state, "after-render-observed")
        need(not observed["errors"], "Catalog output capture is incomplete")
        state["render_observation"] = observed
    except BaseException as capture_error:
        custody_failure(custody, "completed-render-capture", capture_error)
        if completed.returncode:
            return completed
        raise
    return completed


def observed_body(state, name):
    record = state["render_observation"]["records"][name]
    need(record["status"] == "CAPTURED" and record["mode"] == "100644",
         "Catalog produced a missing or changed-mode payload")
    raw = L.bind(state["out"], record["image"])
    need(record["codec"] == ("gzip" if name == MAP else "raw"),
         "Unexpected observed-output encoding")
    if name == MAP:
        raw = gzip.decompress(raw)
    need(L.ident(raw) == record["raw_identity"], "Observed-output bytes changed")
    return raw


def account_catalog(state):
    need(not state["live"] and state["catalog_invocations"] == 1
         and state.get("render_returncode") == 0,
         "Only a completed successful catalog render can be accounted")
    custody = state.get("custody")
    try:
        seed = {name: observed_body(state, name) for name in OUTPUTS}
        need(observed_body(state, MAP) == state["map"],
             "The catalog changed its migration-map input")
        verify_snapshot(state["repo"], {name: (raw, "100644") for name, raw in seed.items()},
                        L, "Captured generated output changed")
        verify_snapshot(state["repo"], state["controls"], L, "Catalog controls changed")
        need(index_snapshot(state["repo"])[0] == state["index"],
             "Index changed during catalog generation")
        if any(source.get("relocating", False) for source in state["sources"]):
            need(not L.path(state["repo"], S.LEGACY_PATH).exists()
                 and not L.path(state["repo"], S.LEGACY_PATH).is_symlink(),
                 "The exact retired source-catalog path must be absent after rendering")
        original_csv = state["sources"][0]["original"]
        need(state["sources"][0]["path"] == CSV_PATH
             and not any(row[0] == MAP for row in csv_table(original_csv, state["fields"])[1:]),
             "The original517 CSV map-row premise changed")
        first = compose(state, seed)
        save(state["out"], "first-catalog-map.json.gz",
             gzip.compress(first["map"], mtime=0), custody=custody)
        def candidate(final):
            proposed = dict(seed)
            proposed[CSV_PATH] = final
            result = compose(state, proposed)
            old_other = [op for op in first["overlay"]["operations"]
                         if op["selector"].get("path") != CSV_PATH]
            new_other = [op for op in result["overlay"]["operations"]
                         if op["selector"].get("path") != CSV_PATH]
            need(old_other == new_other, "A non-CSV catalog operation changed")
            return result
        final_csv, result, attempts, delta = solve_size(
            seed[CSV_PATH], state["fields"], MAP, first["map"], candidate)
        if result is None:
            result = first
        size, _, _, _ = csv_size_cell(final_csv, state["fields"], MAP)
        need(size == len(result["map"]), "Final serialized map/CSV size differs")
        need(L.forward(seed[CSV_PATH], delta) == final_csv
             and (migration.restore_edits(final_csv, delta) == seed[CSV_PATH]
                  if delta else final_csv == seed[CSV_PATH]),
             "The single CSV decimal correction is not exactly reversible")
        need(all(result["finals"][name] == seed[name] for name in OUTPUTS[1:]),
             "A non-CSV generated payload changed during size composition")
        save_json(state["out"], "map-size-composition.json", {
            "status": "EXACT_SERIALIZED_SIZE_BOUND",
            "catalog_invocations": 1, "maximum_corrections": MAX_CORRECTIONS,
            "attempts": attempts, "csv_decimal_hunks": delta,
            "once_rendered_csv": L.ident(seed[CSV_PATH]),
            "final_csv": L.ident(final_csv), "final_map": L.ident(result["map"]),
            "serialized_map_bytes": size, "other_thirteen_outputs_unchanged": True,
        }, custody=custody)
        apply_result(state, result, seed)
        actual_map, mode = L.read(L.path(state["repo"], MAP))
        actual_csv, csv_mode = L.read(L.path(state["repo"], CSV_PATH))
        need(mode == csv_mode == "100644"
             and actual_map == result["map"] and actual_csv == final_csv
             and csv_size_cell(actual_csv, state["fields"], MAP)[0] == len(actual_map),
             "Applied map/CSV pair differs from its exact size binding")
    except BaseException as error:
        try:
            preserve_observed(state, "failed-catalog-accounting-observed")
            save_json(state["out"], "catalog-accounting-failure.json", {
                "status": "CATALOG_ACCOUNTING_FAILED",
                "error_type": type(error).__name__, "error": str(error),
                "catalog_invocations": state["catalog_invocations"],
                "publication_or_native_acceptance": "not-assessed",
            }, custody=custody)
        except BaseException as capture_error:
            custody_failure(custody, "catalog-accounting-failure-capture", capture_error)
        raise


def cleanup_decision(custody):
    """Return permission to remove the worktree only after complete byte custody.

    This function never removes a file and never replaces an earlier exception.
    A failed capture remains a retention requirement even if a later write works.
    """
    report = {
        "schema": "p196.maintenance-worktree-custody.v1",
        "status": "INCOMPLETE_RETAIN_WORKTREE", "complete": False,
        "worktree": str(custody.repo), "evidence_directory": str(custody.evidence),
        "maintenance_base": custody.base,
        "required_captures": dict(custody.expected),
        "catalog_commands": copy.deepcopy(custody.commands),
        "publication_or_native_acceptance": "not-assessed",
    }
    try:
        need(custody.expected and all(custody.expected.values())
             and set(custody.states) == set(custody.expected),
             "A required preimage capture did not complete")
        need(not custody.failures, "An earlier custody failure requires worktree retention")
        need(custody.repo.resolve() == custody.repo
             and custody.evidence.resolve() == custody.evidence
             and not custody.evidence.is_relative_to(custody.repo),
             "Cleanup source/evidence paths were redirected")
        for ancestor in (custody.evidence, *custody.evidence.parents):
            need(not ancestor.is_symlink(), "Cleanup evidence contains a symlink")
        observed_states = []
        for state in custody.states.values():
            verify_snapshot(custody.repo, state["controls"], L,
                            "Accounting control changed before cleanup")
            observed = preserve_observed(state, "cleanup-observed")
            need(observed["status"] == "CAPTURED" and not observed["errors"],
                 "Required final worktree bodies were not fully captured")
            expected = {}
            for name, record in observed["records"].items():
                raw = L.bind(state["out"], record["image"])
                if record["codec"] == "gzip":
                    raw = gzip.decompress(raw)
                else:
                    need(record["codec"] == "raw", "Unexpected cleanup image codec")
                need(L.ident(raw) == record["raw_identity"],
                     "Cleanup image identity differs")
                expected[name] = (raw, record["mode"])
            verify_snapshot(custody.repo, expected, L,
                            "Actual worktree bytes changed during cleanup capture")
            observed_states.append((state, expected))
        raw_index, _ = index_snapshot(custody.repo)
        save(custody.evidence, "cleanup-index.bin", raw_index, custody=custody)
        for name, entry in tuple(custody.entries.items()):
            need(entry["file"] == name, "Custody member identity changed")
            L.bind(custody.evidence, entry)
        for state, expected in observed_states:
            verify_snapshot(custody.repo, expected, L,
                            "Final worktree bytes changed after evidence verification")
            verify_snapshot(custody.repo, state["controls"], L,
                            "Final accounting control changed after evidence verification")
        need(index_snapshot(custody.repo)[0] == raw_index,
             "Index changed during final custody verification")
        need(not custody.failures, "Final custody verification recorded a failure")
        report.update(
            status="VERIFIED_COMPLETE_CUSTODY", complete=True,
            previous_external_members_verified=len(custody.entries),
            final_index=L.ident(raw_index),
            required_captures=dict(custody.expected),
            failures=[])
        save_json(custody.evidence, "worktree-custody.json", report, custody=custody)
        for state, expected in observed_states:
            verify_snapshot(custody.repo, expected, L,
                            "Worktree changed after the cleanup receipt write")
            verify_snapshot(custody.repo, state["controls"], L,
                            "Accounting control changed after the cleanup receipt write")
        need(index_snapshot(custody.repo)[0] == raw_index,
             "Index changed after the cleanup receipt write")
        return report
    except BaseException as error:
        custody.failed("cleanup-verification", error)
        report.update(status="INCOMPLETE_RETAIN_WORKTREE", complete=False,
                      failures=copy.deepcopy(custody.failures),
                      required_captures=dict(custody.expected))
        return report
