"""Repair documented references using the published physical path ledger."""
from collections import defaultdict
import csv
from hashlib import sha1, sha256
import gzip
import io
import json
from pathlib import Path
import posixpath
import re
import subprocess
import tarfile

rows = [{"p":"docs/CURRENT_STATE.md","line":186,"kind":"missing path","dest":"../lean/P196/V3NumericalReturn/Bridge.lean"},{"p":"reports/boundaries/scalar-240/fifth-column-domains.md","line":35,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FifthCertificates/"},{"p":"reports/boundaries/scalar-240/fourth-column-domains.md","line":12,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthCertificates/"},{"p":"reports/boundaries/scalar-240/fourth-column-domains.md","line":26,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthCertificates/"},{"p":"research/checkpoints/4363-joint-prefix53/CHECKPOINT.md","line":15,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterJoint53To61.lean"},{"p":"research/checkpoints/4363-joint-prefix53/CHECKPOINT.md","line":15,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterJoint53To61Finite.lean"},{"p":"research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md","line":25,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterJoint53To61.lean"},{"p":"research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md","line":25,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterJoint53To61Finite.lean"},{"p":"research/checkpoints/4363-outer-second53/EXPLANATION.md","line":3,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterSecond53.lean"},{"p":"research/checkpoints/4363-outer-second53/EXPLANATION.md","line":3,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterSecond53Finite.lean"},{"p":"research/checkpoints/4363-outer-second53/REJECTED_INLET_UNIQUENESS.md","line":9,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterSecond53.lean"},{"p":"research/checkpoints/4363-outer-second53/REJECTED_INLET_UNIQUENESS.md","line":9,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterSecond53Finite.lean"},{"p":"research/checkpoints/4363-outer-third49/CHECKPOINT.md","line":14,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterThird49.lean"},{"p":"research/checkpoints/4363-outer-third49/CHECKPOINT.md","line":14,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterThird49Finite.lean"},{"p":"research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md","line":39,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/OuterThird49.lean"},{"p":"research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md","line":39,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/OuterThird49Finite.lean"},{"p":"research/checkpoints/4363-outer-third51/CHECKPOINT.md","line":3,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterThird51.lean"},{"p":"research/checkpoints/4363-outer-third51/CHECKPOINT.md","line":3,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/OuterThird51Finite.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthPhysical.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthRelation.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":7,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthFinite.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":7,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthGraph.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":13,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthFinite.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":13,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthGraph.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":25,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthPhysical.lean"},{"p":"research/checkpoints/4363-t240-fourth/README.md","line":25,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/FourthRelation.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Assembly.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblyData.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblySafety.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblyStep.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ScalarPairing.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":24,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ScalarPairing.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":25,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblyData.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":26,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblyStep.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":27,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Assembly.lean"},{"p":"research/checkpoints/494839-w20-assembly/README.md","line":28,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/AssemblySafety.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":5,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/AssemblyData.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":5,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/AssemblyStep.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":5,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/ScalarPairing.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":48,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/AssemblyData.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":48,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/AssemblySafety.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":48,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/AssemblyStep.lean"},{"p":"research/checkpoints/494839-w20-assembly/independent_audit/README.md","line":48,"kind":"missing path","dest":"../../../../lean/P196/W20ScalarT240/ScalarPairing.lean"},{"p":"research/checkpoints/494839-w20-charge/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Charge.lean"},{"p":"research/checkpoints/494839-w20-charge/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/PhaseCharge.lean"},{"p":"research/checkpoints/494839-w20-charge/README.md","line":17,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Charge.lean"},{"p":"research/checkpoints/494839-w20-charge/README.md","line":17,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/PhaseCharge.lean"},{"p":"research/checkpoints/494839-w20-outer-head/README.md","line":28,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Spec.lean"},{"p":"research/checkpoints/494839-w20-outer-head/README.md","line":29,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Tail.lean"},{"p":"research/checkpoints/494839-w20-outer-head/README.md","line":31,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ExceptionalHead.lean"},{"p":"research/checkpoints/494839-w20-outer-head/README.md","line":47,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Spec.lean"},{"p":"research/checkpoints/494839-w20-outer-head/README.md","line":48,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Tail.lean"},{"p":"research/checkpoints/494839-w20-outer-head/exception26.md","line":8,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ExceptionalHead.lean"},{"p":"research/checkpoints/494839-w20-outer-head/exception26.md","line":15,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Spec.lean"},{"p":"research/checkpoints/494839-w20-paired-ends/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/PairedEndSupport.lean"},{"p":"research/checkpoints/494839-w20-prefix/README.md","line":5,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ExceptionalPrefix.lean"},{"p":"research/checkpoints/494839-w20-prefix/README.md","line":20,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ExceptionalPrefix.lean"},{"p":"research/checkpoints/494839-w20-reset-reuse/README.md","line":16,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/PhaseCharge.lean"},{"p":"research/checkpoints/494839-w20-support/README.md","line":18,"kind":"missing path","dest":"../../../lean/P196/N228OddCellJoin/Basic.lean"},{"p":"research/checkpoints/494839-w20-support/README.md","line":18,"kind":"missing path","dest":"../../../lean/P196/N228OddRowSupport/Paths.lean"},{"p":"research/checkpoints/494839-w20-support/README.md","line":18,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/ChargeSupport.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":9,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleWitness.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":10,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleInterface.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":26,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/Spec.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":27,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleWitness.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":28,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleInterface.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":44,"kind":"missing path","dest":"research/checkpoints/4363-w20-t240/T240Spec.lean"},{"p":"research/checkpoints/494839-w20-triple/REPRODUCE.md","line":9,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleWitness.lean"},{"p":"research/checkpoints/494839-w20-triple/REPRODUCE.md","line":10,"kind":"missing path","dest":"../../../lean/P196/W20ScalarT240/TripleInterface.lean"},{"p":"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md","line":15,"kind":"missing path","dest":"../../../lean/P196/N228RootSuffixObstruction/Bridge.lean"},{"p":"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md","line":18,"kind":"missing path","dest":"../../../lean/P196/N228RootSuffixCarry/RootTwoGate.lean"},{"p":"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md","line":23,"kind":"missing path","dest":"../../../lean/P196/N228RootSuffixCarry/RootTenGate.lean"},{"p":"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md","line":34,"kind":"missing path","dest":"../../../lean/P196/N228RootSuffixCarry/Root114Finite.lean"},{"p":"research/checkpoints/f86-right-exterior-source-closure-20261224/README.md","line":35,"kind":"missing path","dest":"../../../lean/P196/N228RootSuffixCarry/Root114Windows.lean"},{"p":"reports/boundaries/scalar-240/seven-prefix-and-coefficient-cuts.md","line":7,"kind":"unresolved literal provenance","dest":"lean/P196/W20ScalarT240/"},{"p":"research/4363-t72-numeric-return/CHECKPOINT.md","line":12,"kind":"unresolved literal provenance","dest":"lean/P196/V3NumericalReturn/Bridge.lean"},{"p":"research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md","line":7,"kind":"unresolved literal provenance","dest":"lean/P196/W20ScalarT240/OuterJoint53To61Finite.lean"},{"p":"research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md","line":7,"kind":"unresolved literal provenance","dest":"lean/P196/W20ScalarT240/OuterJoint53To61.lean"},{"p":"research/checkpoints/4363-t240-fifth/generate-finite.js.txt","line":63,"kind":"unresolved literal provenance","dest":"lean/P196/W20ScalarT240/FifthFinite.lean"},{"p":"research/checkpoints/494839-w20-triple/README.md","line":35,"kind":"unresolved literal provenance","dest":"lean/P196/W20ScalarT240"},{"p":"results/boundaries/seam-period-76/leaf162-conditional-certificate.md","line":11,"kind":"unresolved literal provenance","dest":"lean/P196/N76Leaf162Checked/"}]
root = Path(".")
before_moves = "085c86967571ba6478494e78f03100df3157c750"
base = subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip()

def git(*args, **kw):
    return subprocess.check_output(["git", *args], **kw)

def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def tree(ref):
    records = git("ls-tree", "-r", "-t", "-z", ref).split(b"\0")
    return {p.decode(): meta.decode().split() for x in records if x
            for meta, p in [x.split(b"\t", 1)]}

current = tree("HEAD")
previous = tree(before_moves)
preservation = Path("docs/audit/preservation_changes.json")
receipt = json.loads(preservation.read_bytes())
mappings = {r["original_prefix"]: r["current_prefix"] for r in receipt["path_mappings"]}
reviewed = {r["path"]: r for r in receipt["changes"]}
with Path("docs/audit/original-tree.tsv").open(newline="") as f:
    originals = {r["original_path"]: r for r in csv.DictReader(f, delimiter="\t")}

def target_for(path):
    if path in current:
        return path, False
    direct = mappings.get(path)
    if direct in current:
        return direct, False
    for old, new in mappings.items():
        if old.endswith("/") and path.startswith(old):
            destination = new + path[len(old):]
            if destination in current:
                return destination, False
    prefix = path.rstrip("/") + "/"
    directories = sorted({posixpath.dirname(dest) for src, dest in mappings.items()
                          if src.startswith(prefix) and dest in current})
    if directories and path in previous and previous[path][1] == "tree":
        common = posixpath.commonpath(directories)
        if common in current and common != "lean/P196":
            return common, False
    if path.endswith(".lean") and path + ".txt" in current and path in previous:
        if current[path + ".txt"][2] == previous[path][2]:
            return path + ".txt", False
    if path in previous:
        view = "tree" if previous[path][1] == "tree" else "blob"
        return f"https://github.com/taco-jpg/p196-algorithm/{view}/{before_moves}/{path}", True
    if path == "research/checkpoints/4363-w20-t240/T240Spec.lean":
        revision = "a351479a348b329da35aec31b55f87ca101a9594"
        actual = git("rev-parse", revision + ":" + path, text=True).strip()
        assert actual == "de7351243e4138128234e625253cd72c0a45e6e8", path
        return f"https://github.com/taco-jpg/p196-algorithm/blob/{revision}/{path}", True
    raise ValueError("No proven route for " + path)

by_doc = defaultdict(dict)
for row in rows:
    name, href = row["p"], row["dest"]
    path = href.rstrip("/")
    is_relative = path.startswith("../")
    if is_relative:
        path = posixpath.normpath(posixpath.join(posixpath.dirname(name), path))
    target, external = target_for(path)
    if not external and is_relative:
        target = posixpath.relpath(target, posixpath.dirname(name))
    if href.endswith("/") and not target.endswith("/"):
        target += "/"
    if target != href:
        by_doc[name][href] = target

changes = {}
for name, replacements in sorted(by_doc.items()):
    path = Path(name)
    if not path.is_file():
        continue
    raw = path.read_bytes()
    content = raw.decode()
    for old, new in sorted(replacements.items(), key=lambda x: -len(x[0])):
        token = re.compile(r"(?<![A-Za-z0-9_/.-])" + re.escape(old) + r"(?![A-Za-z0-9_/.-])")
        content = token.sub(lambda match: new, content)
    after = content.encode()
    if after == raw:
        continue
    changes[name] = raw, after
    old_path = next((old + name[len(new):] for old,new in mappings.items() if
                     (new.endswith("/") and name.startswith(new)) or new == name), name)
    if old_path in originals:
        reviewed[old_path] = {
            "path": old_path, "current_path": name,
            "original_git_blob": originals[old_path]["git_blob_sha1"], "current_sha256": sha256(after).hexdigest(),
            "reason": "Correct references to exact physically relocated mathematical sources.",
        }
    path.write_bytes(after)

receipt["changes"] = [reviewed[name] for name in sorted(reviewed)]
preservation.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
ledger_path = Path("docs/audit/documentation_translation_provenance.json")
ledger = json.loads(ledger_path.read_bytes())
archive_path = Path(ledger["archive"]["path"])
assert sha256(archive_path.read_bytes()).hexdigest() == ledger["archive"]["sha256"]
with tarfile.open(archive_path, "r:gz") as archive:
    originals_by_path = {m.name: archive.extractfile(m).read() for m in archive if m.isfile()}
assert set(originals_by_path) == set(ledger["documents"])
doc_names = [name for name in changes if name.endswith(".md")]
new_digests = {sha256(changes[name][0]).hexdigest(): name for name in doc_names if name not in ledger["documents"]}
manifests = defaultdict(dict)
if new_digests:
    query = subprocess.run(
        ["git", "grep", "-I", "-l", "-F", "-f", "-", "--", ":(glob)**/*.json",
         ":(exclude)docs/catalog/**", ":(exclude)docs/audit/reference_audit.json",
         ":(exclude)docs/audit/checkpoint_audit.json"],
        input="".join(digest + "\n" for digest in new_digests).encode(), capture_output=True,
    )
    if query.returncode not in (0, 1):
        raise RuntimeError(query.stderr.decode())
    for manifest_name in query.stdout.decode().splitlines():
        manifest = Path(manifest_name).read_bytes()
        for digest, name in new_digests.items():
            if digest.encode() in manifest:
                manifests[name][manifest_name] = {"sha256": sha256(manifest).hexdigest(),
                                                 "git_blob_sha1": blob(manifest)}

for name in doc_names:
    raw, revised = changes[name]
    old_digest = sha256(raw).hexdigest()
    now = {"sha256": sha256(revised).hexdigest(), "bytes": len(revised)}
    if name in ledger["documents"]:
        old = ledger["documents"][name]
        assert old["current"] == {"sha256": old_digest, "bytes": len(raw)}, name
        old["current"] = now
    else:
        originals_by_path[name] = raw
        ledger["documents"][name] = {
            "archive_member": name, "source_commit": base, "current": now,
            "original": {"sha256": old_digest, "bytes": len(raw), "git_blob_sha1": blob(raw)},
            "manifests": manifests[name],
        }
if set(originals_by_path) != set(ledger["documents"]):
    raise ValueError("Incomplete original-document archive")
if doc_names:
    out = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=0) as compressed:
        with tarfile.open(mode="w|", fileobj=compressed, format=tarfile.PAX_FORMAT) as archive:
            for name, data in sorted(originals_by_path.items()):
                item = tarfile.TarInfo(name)
                item.size = len(data)
                item.mode = 0o644
                archive.addfile(item, io.BytesIO(data))
    contents = out.getvalue()
    archive_path.write_bytes(contents)
    ledger["archive"].update(bytes=len(contents), sha256=sha256(contents).hexdigest())
    ledger_path.write_text(json.dumps(ledger, indent=2, sort_keys=True) + "\n")
    verifier = Path("tools/audit_checkpoints.py")
    check = verifier.read_text()
    mark = 'and isinstance(document, dict) and document.get("archive_member") == name,'
    replacement = 'and isinstance(document, dict) and document.get("archive_member") == name\n' \
                  '                           and _digest(document.get("source_commit", value["source_commit"]), 40),'
    if replacement not in check:
        assert check.count(mark) == 1
        check = check.replace(mark, replacement)
    check = check.replace('provenance_path=self.PATH, recorded_source_commit=self.source_commit,',
                          'provenance_path=self.PATH, recorded_source_commit=document.get("source_commit", self.source_commit),')
    verifier.write_text(check)
print(f"Repaired {len(changes)} documentation and reproduction files using current and pinned historical paths.")
