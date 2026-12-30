import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

from research_catalog import OUTPUTS, OBSOLETE_OUTPUTS

sections = {
    "calculation/agent-116": "calculation/nondecimal/neutral-band/base20",
    "calculation/neutral_band/agent10_base50": "calculation/nondecimal/neutral-band/base50",
    "calculation/neutral_band/agent10_base146": "calculation/nondecimal/neutral-band/base146",
    "calculation/neutral_band/agent10_base1286": "calculation/nondecimal/neutral-band/base1286",
    "calculation/new_structures/Agent6NineRailCentreRenewal":
        "calculation/bands/neutral-nine/all-length-centre-renewal",
}
receipt_path = Path("docs/audit/preservation_changes.json")
receipt = json.loads(receipt_path.read_text())
with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    baseline = list(csv.DictReader(stream, delimiter="\t"))
current_to_original = {}
for row in baseline:
    original = row["original_path"]
    path = original
    for mapping in receipt["path_mappings"]:
        if original.startswith(mapping["original_prefix"]):
            path = mapping["current_prefix"] + original[len(mapping["original_prefix"]):]
            break
    current_to_original[path] = row

def git_paths(*args):
    return [x.decode() for x in subprocess.check_output(["git", *args]).split(b"\0") if x]

def dump_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

all_paths = git_paths("ls-files", "-z")
moves = {}
identities = []
for old, new in sections.items():
    paths = [p for p in all_paths if p.startswith(old + "/")]
    assert paths and not Path(new).exists(), (old, new)
    for path in paths:
        dest = new + path[len(old):]
        blob = subprocess.check_output(["git", "rev-parse", "HEAD:" + path], text=True).strip()
        moves[path] = dest
        identities.append({"original": path, "current": dest, "original_git_blob": blob})
        Path(dest).parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "mv", "--", path, dest], check=True)
        if path in current_to_original:
            original = current_to_original[path]["original_path"]
            existing = [m for m in receipt["path_mappings"] if original.startswith(m["original_prefix"])]
            if existing:
                assert len(existing) == 1 and existing[0]["current_prefix"] == path
                existing[0]["current_prefix"] = dest
            else:
                receipt["path_mappings"].append({
                    "original_prefix": original, "current_prefix": dest,
                    "reason": "Relocate the computation by its mathematical subject.",
                })

exclusions = set(OUTPUTS) | set(OBSOLETE_OUTPUTS) | {
    "docs/audit/checkpoint_audit.json", "docs/audit/reference_audit.json",
    "docs/audit/external_links.tsv", "docs/audit/checkpoint_inventory.tsv",
    "docs/audit/frozen_source_map.tsv", str(receipt_path),
}
historical_prefixes = (
    "docs/audit/", "docs/history/", "research/checkpoints/", "reports/research/",
)
historical_parts = {"frozen_sources", "original_payload", "immutable", "historical"}
editable_suffixes = {
    ".md", ".txt", ".py", ".sh", ".cpp", ".c", ".h", ".lean", ".yml", ".yaml", ".tex"
}
edits = {row["path"]: row for row in receipt["changes"]}

def record_change(old, new, body, reason):
    entry = current_to_original.get(old)
    if entry is None:
        return
    original = entry["original_path"]
    digest = hashlib.sha256(body).hexdigest()
    if original in edits:
        edits[original]["current_path"] = new
        edits[original]["current_sha256"] = digest
        edits[original]["reason"] += " " + reason
    else:
        edits[original] = {
            "path": original, "current_path": new,
            "original_git_blob": entry["git_blob_sha1"],
            "current_sha256": digest, "reason": reason,
        }

roles = {"base20_replay.py", "base20_search.py"}
for old in all_paths:
    cur = moves.get(old, old)
    path = Path(cur)
    if cur in exclusions or cur.startswith(historical_prefixes) or set(path.parts) & historical_parts:
        continue
    if path.suffix not in editable_suffixes:
        continue
    try:
        before = path.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        continue
    after = before
    for orig, dest in sections.items():
        # Preserve paths in immutable GitHub links, while updating live GitHub links
        # and repository-relative reproduction paths.
        pattern = re.compile(re.escape(orig) + r"(?=[/\s\`'\"?#):,]|$)")
        def destination(match):
            prefix = after[max(0, match.start() - 180):match.start()]
            if re.search(r"(?:/(?:blob|tree|raw)/|p196-algorithm/)[a-f0-9]{7,40}/$", prefix):
                return match.group()
            return dest
        after = pattern.sub(destination, after)
    if old in moves and path.name in roles:
        token = "Path(__file__).resolve().parents[2]"
        assert after.count(token) == 1, cur
        after = after.replace(token, "Path(__file__).resolve().parents[4]")
    if old in moves and path.name == "base20_search.py":
        wrapper = 'ROOT / "calculation/neutral_band/structure/bauto.cpp"'
        source = 'ROOT / "calculation/decimal_frontier/lattice_formats/code/bauto_orig.cpp"'
        assert after.count(wrapper) == 1, cur
        after = after.replace(wrapper, source)
    if old in moves and path.name == "reproduce.sh":
        token = '$(dirname "$0")/../../..'
        assert after.count(token) == 1, cur
        after = after.replace(token, '$(dirname "$0")/../../../..')
    if after != before:
        data = after.encode("utf-8")
        path.write_bytes(data)
        record_change(old, cur, data, "Update reproduction paths after relocating the computation.")

for entry in identities:
    old, cur = entry["original"], entry["current"]
    assert not Path(old).exists() and Path(cur).is_file(), (old, cur)
    entry["current_sha256"] = hashlib.sha256(Path(cur).read_bytes()).hexdigest()

proof_path = Path("docs/audit/computation-relocations.json")
assert not proof_path.exists()
dump_json(proof_path, {
    "schema": 1,
    "source_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "method": "Original bytes and file modes are retained in the source commit.",
    "files": identities,
})
receipt["changes"] = sorted(edits.values(), key=lambda row: row["path"])
dump_json(receipt_path, receipt)
print(f"Physically moved {len(moves)} calculation sources in {len(sections)} mathematical subtopics.")

language_manifest = Path("docs/audit/documentation_language_exceptions.json")
language = json.loads(language_manifest.read_text())
frozen_paths = [
    "research/checkpoints/494839-source-progress-cp432/frontier43_additional/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp432/frontier43_repairs/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp432/frontier_refined_peer/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp432/semantic43_copied/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp432/semantic43_repairs/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp432/semantic69_future/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp433/frontier17_sixth_nine/packet/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp433/legacy39_zero_repair/packet/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp433/root43_oom_peer/HANDOFF.md",
    "research/checkpoints/494839-source-progress-cp433/semantic13_seven_late/HANDOFF.md"
]
additional_handoffs = ["research/checkpoints/494839-source-progress-cp435/frontier17-fifth-seventeen/packet/HANDOFF.md","research/checkpoints/494839-source-progress-cp435/frontier61-fourteen-fifth/packet/HANDOFF.md","research/checkpoints/494839-source-progress-cp435/original39-sixths-peer/HANDOFF.md"]
frozen_paths.extend(name for name in additional_handoffs if Path(name).is_file())
seen_frozen = {row["path"] for row in language["exceptions"]}
for name in frozen_paths:
    source = Path(name)
    content = source.read_bytes()
    prose = content.decode("utf-8")
    ideographs = set(re.findall(r"[\u3400-\u9fff]", prose))
    if not ideographs:
        continue
    assert ideographs == {"\u548c"}, name
    if name in seen_frozen:
        row = next(row for row in language["exceptions"] if row["path"] == name)
        assert row["sha256"] == hashlib.sha256(content).hexdigest(), name
        continue
    companion = source.with_name(source.stem + ".english.md")
    assert not companion.exists(), str(companion)
    translation = re.sub(r"[ \t]*\u548c[ \t]*", " and ", prose)
    companion.write_text(translation, encoding="utf-8")
    language["exceptions"].append({
        "path": name, "sha256": hashlib.sha256(content).hexdigest(),
        "english_companion": companion.as_posix(),
        "reason": "Preserve the exact checkpoint handoff and supply its English reading.",
    })
dump_json(language_manifest, language)


checkpoint_manifest = Path("research/checkpoints/494839-source-progress-cp435/CHECKPOINT.json")
if checkpoint_manifest.exists():
    actual = subprocess.check_output(["git", "hash-object", str(checkpoint_manifest)], text=True).strip()
    assert actual == "3b44a4f5ce8f0318c6e0e2af08530fe5966359a2", "CP435 checkpoint binding differs"
    index_path = Path("docs/audit/archived_lean_paths.json")
    index = json.loads(index_path.read_text())
    entry = {
    "root": "research/checkpoints/494839-source-progress-cp435",
    "layout": "cp435-source-only-v1",
    "original_head": "0df6163b8a95a7ba76045a16d99ce33ff3a3bd18",
    "checkpoint_git_blob": "3b44a4f5ce8f0318c6e0e2af08530fe5966359a2",
    "git_blobs": {
        "research/checkpoints/494839-source-progress-cp435/root69-ten-fourth/source/P196/W20ScalarT240/Terminal69TenFourthAlgebra.lean": "cf3235eb7dd1398c0152af4d90dce04c1b8fbdcd",
        "research/checkpoints/494839-source-progress-cp435/root69-ten-fourth/source/P196/W20ScalarT240/Terminal69TenFourthActual.lean": "ffbb4e904c90cbe89a4e05fcf101a3daa66b6321",
        "research/checkpoints/494839-source-progress-cp435/frontier17-fifth-seventeen/source/P196/W20ScalarT240/Terminal57FiveSeventeenFifthSeventeenAlgebra.lean": "ecc00c6000dae6b19a924e8b568836700c2d6bc7",
        "research/checkpoints/494839-source-progress-cp435/frontier17-fifth-seventeen/source/P196/W20ScalarT240/Terminal57FiveSeventeenFifthSeventeenActual.lean": "142439dfaef3af314000d2eca781e042836acf4e",
        "research/checkpoints/494839-source-progress-cp435/frontier61-fourteen-fifth/source/P196/W20ScalarT240/Terminal61EightTwelveFourteenFifthAlgebra.lean": "b32877036da6d71d7ea559f69f2409b80e950903",
        "research/checkpoints/494839-source-progress-cp435/frontier61-fourteen-fifth/source/P196/W20ScalarT240/Terminal61EightTwelveFourteenFifthActual.lean": "7886ac34f35e30422ccd9392c65b6e928244c5da",
        "research/checkpoints/494839-source-progress-cp435/frontier61-fourteen-fifth/source/P196/W20ScalarT240/Terminal57FiveSeventeenFifthSeventeenForwardActual.lean": "deba299b264eed8db52d512e57cc084617706cf1",
        "research/checkpoints/494839-source-progress-cp435/semantic65-seven-seven/source/P196/W20ScalarT240/Terminal65ThirteenSevenSevenClosedAlgebra.lean": "ad3e15071d578f5adc49b307dab3f5fa4f8a382e",
        "research/checkpoints/494839-source-progress-cp435/semantic65-seven-seven/source/P196/W20ScalarT240/Terminal65ThirteenSevenSevenClosedActual.lean": "98e5363e60934027f6b60cdbcc80fe65fbdc09cb",
        "research/checkpoints/494839-source-progress-cp435/semantic65-seven-seven/source/P196/W20ScalarT240/Terminal61EightElevenFifteenSevenRefinedActual.lean": "0d6f20aceb2c591cf9528a190a104ada15e4a329"
    }
}
    if not any(row["root"] == entry["root"] for row in index["checkpoints"]):
        module = Path("tools/catalog_archived_lean.py")
        text = module.read_text()
        hook = "def load(root, paths):"
        assert text.count(hook) == 1
        text = text.replace(hook, "\ndef load_cp435(root, paths, entry, archived):\n    \"\"\"Retain the ten exact CP435 source copies outside the active registry.\"\"\"\n    from lean_source import imports as lean_imports\n\n    prefix = \"research/checkpoints/494839-source-progress-cp435\"\n    evidence_pin = \"3b44a4f5ce8f0318c6e0e2af08530fe5966359a2\"\n    require(entry[\"root\"] == prefix and entry[\"original_head\"] == \"0df6163b8a95a7ba76045a16d99ce33ff3a3bd18\"\n            and entry[\"checkpoint_git_blob\"] == evidence_pin, \"CP435 checkpoint binding differs\")\n    raw = regular(root, paths, prefix + \"/CHECKPOINT.json\")\n    require(git_blob(raw) == evidence_pin, \"CP435 exact checkpoint differs\")\n    checkpoint = json.loads(raw)\n    require(checkpoint[\"schema\"] == \"P196_SOURCE_PROGRESS_CP435_V1\"\n            and checkpoint[\"original44\"][\"source_invocations\"] == 0, \"CP435 provenance differs\")\n    sources = {row[\"source\"][\"git_blob\"]: row for row in checkpoint[\"new_sources\"]}\n    inventory = {row[\"path\"]: row for row in checkpoint[\"files\"] if row[\"path\"].endswith(\".lean\")}\n    require(len(sources) == len(inventory) == 10\n            and set(inventory) == set(entry[\"git_blobs\"])\n            and {row[\"sha\"] for row in inventory.values()} == set(sources), \"CP435 exact source set differs\")\n    for name, row in inventory.items():\n        blob = row[\"sha\"]\n        source = sources[blob]\n        pin = source[\"source\"]\n        data = regular(root, paths, name)\n        imports = lean_imports(data.decode(\"utf-8\"))\n        require(name.startswith(prefix + \"/\") and name.endswith(\"/source/\" + source[\"relative_source\"])\n                and row[\"mode\"] == \"100644\" and name not in archived\n                and source[\"entry_status\"] == \"SOURCE_ONLY_UNINVOKED\"\n                and git_blob(data) == blob == entry[\"git_blobs\"][name]\n                and len(data) == pin[\"bytes\"] and digest(data) == pin[\"sha256\"]\n                and imports == source[\"imports\"], \"CP435 archived source identity differs: \" + name)\n        archived[name] = (\"archived-inert-source-only\", frozenset(imports))\n\n\n" + hook)
        hook = "        if layout == CP433_LAYOUT:"
        assert text.count(hook) == 1
        text = text.replace(hook, "        if layout == 'cp435-source-only-v1':\n"
                                  "            load_cp435(root, paths, entry, archived)\n"
                                  "            continue\n" + hook)
        module.write_text(text, encoding="utf-8")
        index["checkpoints"].append(entry)
        dump_json(index_path, index)
