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
