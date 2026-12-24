#!/usr/bin/env python3
"""Materialize pinned depth-eight inputs; never rerun their inverse layers."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import stat
import urllib.error
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
A_ARTIFACT_ID = 17759222579
A_RUN_ID = 51565186120
A_SOURCE = "36bcd884f72d41d8ed77c7cafd13412628ae5d50"
A_OUTER_SHA256 = "3715fdd71d430b8ffae812fe856f7c1e8b5fe47490574675203cb9333c5e09c8"
A_CANONICAL_DFA_SHA256 = "35f5df67e95587648ab7d13d0a17b6d834b4ba841892a36f10f7ac8bf4a2b164"
B_ARCHIVE_SHA256 = "a7cd856b7edcdf1734afd747ae34726b76ce068059db34d7c76e141b92b44380"
B_STATUS_SHA256 = "d8fd468e214389a83660484ca4ee6eb7926c8f045f64f5d8774c0787af8d2727"
B_DFA_GZIP_SHA256 = "72f3672401800ab0b8496cfa2492a06e8318459a8985ddeb4b3d51ea7b2f31b9"
TOOL_SHA256 = "6a20229dbedc7f8d6977ada66a712dc1cea9fa68356e0e3445a4cb28df3f2986"
QUOTIENT_SHA256 = "4b046f678ea6f8ae334c6762db763a9233ca87232e1138ee56a3aa2ee3cd4e12"
MAX_ARCHIVE_BYTES = 32 * 1024 * 1024
MAX_EXPANDED_BYTES = 128 * 1024 * 1024


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path, data):
    return {"file": str(path), "bytes": len(data), "sha256": sha(data)}


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def read_bounded(response, maximum):
    data = response.read(maximum + 1)
    if len(data) > maximum:
        raise RuntimeError("Input exceeds the declared size limit")
    return data


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def github_metadata(token):
    url = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{A_ARTIFACT_ID}"
    req = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    })
    try:
        with urllib.request.urlopen(req, timeout=30) as response:
            data = json.loads(read_bounded(response, 1024 * 1024))
    except Exception:
        raise RuntimeError("Artifact metadata request failed") from None
    assert data["id"] == A_ARTIFACT_ID
    assert data["workflow_run"]["id"] == A_RUN_ID
    assert data["workflow_run"]["head_sha"] == A_SOURCE
    assert data["digest"] == "sha256:" + A_OUTER_SHA256
    assert not data["expired"]
    return data


def download_a(token):
    """Authenticate only to GitHub; never forward a token to the signed URL."""
    metadata = github_metadata(token)
    url = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{A_ARTIFACT_ID}/zip"
    req = urllib.request.Request(url, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    })
    opener = urllib.request.build_opener(NoRedirect)
    try:
        with opener.open(req, timeout=30) as response:
            packed = read_bounded(response, MAX_ARCHIVE_BYTES)
    except urllib.error.HTTPError as exc:
        if exc.code not in (301, 302, 303, 307, 308):
            raise RuntimeError("Artifact redirect request failed") from None
        location = exc.headers.get("Location", "")
        if not location.startswith("https://"):
            raise RuntimeError("Artifact redirect is not HTTPS")
        try:
            with urllib.request.urlopen(
                    urllib.request.Request(location), timeout=60) as response:
                packed = read_bounded(response, MAX_ARCHIVE_BYTES)
        except Exception:
            raise RuntimeError("Artifact payload download failed") from None
    except Exception:
        raise RuntimeError("Artifact download request failed") from None
    assert len(packed) == metadata["size_in_bytes"]
    assert sha(packed) == A_OUTER_SHA256
    return packed, {k: metadata[k] for k in
                    ("id", "name", "size_in_bytes", "digest", "workflow_run")}


def open_archive(data):
    z = zipfile.ZipFile(io.BytesIO(data))
    total = 0
    names = set()
    for info in z.infolist():
        path = PurePosixPath(info.filename)
        if path.is_absolute() or ".." in path.parts or "\\" in info.filename:
            raise RuntimeError("Unsafe archive member")
        if stat.S_ISLNK(info.external_attr >> 16):
            raise RuntimeError("Symlink archive member")
        if info.filename in names:
            raise RuntimeError("Duplicate archive member")
        names.add(info.filename)
        total += info.file_size
        if total > MAX_EXPANDED_BYTES:
            raise RuntimeError("Expanded archive exceeds declared size limit")
    return z


def validate_dfa(obj, expected_states):
    assert obj["kind"] == "complete_dfa"
    assert obj["initial"] == 0
    table = obj["table"]
    assert len(table) == expected_states
    assert sorted(set(obj["finals"])) == obj["finals"]
    assert all(type(q) is int and 0 <= q < len(table) for q in obj["finals"])
    assert all(len(row) == 19 and
               all(type(q) is int and 0 <= q < len(table) for q in row)
               for row in table)


def selected(z, family, expected_states):
    if family == "A":
        status_name, dfa_name = "a/STATUS.json", "a/depth_8_dfa.json.gz"
    else:
        status_name = "depth8_quotient/STATUS.json"
        dfa_name = "depth8_quotient/minimal_dfa.json.gz"
    status_raw, packed = z.read(status_name), z.read(dfa_name)
    status = json.loads(status_raw)
    record = next(x for x in status["artifacts"]
                  if x["file"] == PurePosixPath(dfa_name).name)
    assert sha(packed) == record["gzip_sha256"]
    raw = gzip.decompress(packed)
    assert sha(raw) == record["json_sha256"]
    obj = json.loads(raw)
    validate_dfa(obj, expected_states)
    key = sha(canonical(obj))
    if family == "A":
        assert status["status"] == "BOUNDED_NONEMPTY_LAYERS_ONLY"
        summary = next(x for x in status["layers"] if x["inverse_depth"] == 8)
        assert summary["minimal_dfa_states"] == expected_states
        assert summary["canonical_dfa_sha256"] == key == A_CANONICAL_DFA_SHA256
        assert status["provenance"]["tool_sha256"] == TOOL_SHA256
    else:
        assert sha(status_raw) == B_STATUS_SHA256
        assert sha(packed) == B_DFA_GZIP_SHA256
        assert status["status"] == "NONEMPTY_DEPTH8_COMPUTED"
        summary = status["result"]
        assert summary["inverse_depth"] == 8
        assert summary["minimal_dfa_states"] == expected_states
        assert summary["canonical_dfa_sha256"] == key
    assert sha(z.read("longcompatible_nfa.py")) == TOOL_SHA256
    return status_raw, packed, {
        "family": family, "inverse_depth": 8,
        "minimum_length": 9 if family == "A" else 8,
        "state_count": expected_states, "canonical_dfa_sha256": key,
        "source_status_member": status_name, "source_dfa_member": dfa_name,
        "source_dfa_artifact_record": record,
    }


def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--a-artifact", type=Path,
                   help="An already downloaded original Actions artifact ZIP")
    p.add_argument("--b-archive", type=Path, default=here / "B_regular_preimages.zip")
    p.add_argument("--tool-dir", type=Path, default=here)
    args = p.parse_args()
    if args.out.exists():
        raise SystemExit("Output directory already exists; inputs are immutable")
    assert sha((args.tool_dir / "longcompatible_nfa.py").read_bytes()) == TOOL_SHA256
    assert sha((args.tool_dir / "nfa_quotient.py").read_bytes()) == QUOTIENT_SHA256
    if args.a_artifact:
        outer = args.a_artifact.read_bytes()
        assert sha(outer) == A_OUTER_SHA256
        metadata = {"id": A_ARTIFACT_ID, "run_id": A_RUN_ID,
                    "head_sha": A_SOURCE, "digest": "sha256:" + A_OUTER_SHA256,
                    "mode": "supplied original artifact bytes"}
    else:
        token = os.environ.get("GITHUB_TOKEN", "")
        if not token:
            raise SystemExit("GITHUB_TOKEN with actions:read is required")
        outer, metadata = download_a(token)
    outer_zip = open_archive(outer)
    candidates = [x for x in outer_zip.namelist()
                  if PurePosixPath(x).name == "a_recovered.zip"]
    assert len(candidates) == 1
    inner = outer_zip.read(candidates[0])
    a_zip = open_archive(inner)
    b_bytes = args.b_archive.read_bytes()
    assert sha(b_bytes) == B_ARCHIVE_SHA256
    b_zip = open_archive(b_bytes)
    assert sha(b_zip.read("nfa_quotient.py")) == QUOTIENT_SHA256
    prepared = {}
    for family, archive, expected in (("A", a_zip, 3388), ("B", b_zip, 3212)):
        prepared[family] = selected(archive, family, expected)
    args.out.mkdir(parents=True)
    (args.out / "A_original_artifact.zip").write_bytes(outer)
    (args.out / "A_recovered.zip").write_bytes(inner)
    receipt = {
        "status": "PINNED_DEPTH8_INPUTS_ONLY_NO_INVERSE_RUN",
        "repository": REPOSITORY, "checkout": os.environ.get("GITHUB_SHA"),
        "A_artifact": metadata,
        "original_archives": {
            "A_original": pin("A_original_artifact.zip", outer),
            "A_inner": pin("A_recovered.zip", inner),
            "B_checkpoint": pin(str(args.b_archive), b_bytes),
        },
        "tool_sha256": TOOL_SHA256, "quotient_sha256": QUOTIENT_SHA256,
        "families": {},
        "scope": "Computational depth-eight languages; exact generic Lean contracts do not certify the numerical tables.",
        "earlier_inverse_layers_repeated": False,
    }
    for family, (status_raw, packed, description) in prepared.items():
        status_path, dfa_path = family + "_depth8_STATUS.json", family + "_depth8_dfa.json.gz"
        (args.out / status_path).write_bytes(status_raw)
        (args.out / dfa_path).write_bytes(packed)
        receipt["families"][family] = {
            **description, "status_file": pin(status_path, status_raw),
            "dfa_file": pin(dfa_path, packed),
        }
    data = json.dumps(receipt, indent=2) + "\n"
    (args.out / "INPUTS.json").write_text(data)
    print(json.dumps({
        "status": receipt["status"],
        "input_receipt_sha256": sha(data.encode()),
        "families": {k: {j: v[j] for j in
                     ("state_count", "minimum_length", "canonical_dfa_sha256")}
                     for k, v in receipt["families"].items()},
    }))


if __name__ == "__main__":
    main()
