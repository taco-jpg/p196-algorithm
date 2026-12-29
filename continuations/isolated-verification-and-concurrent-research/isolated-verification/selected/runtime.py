#!/usr/bin/env python3
"""Provision only the fixed official Lean release and exact default checker source."""
import contextlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import signal
import ssl
import subprocess
import sys
import tarfile
import threading
import time
import urllib.parse
import urllib.request

HERE = Path(__file__).absolute().parent
def load_local(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module
P = load_local("policy")
S = load_local("supervisor")
MIB, GIB, need = P.MIB, P.GIB, P.need
HOSTS = {"api.github.com", "github.com", "release-assets.githubusercontent.com",
         "objects.githubusercontent.com"}
PREFIX = "lean-4.19.0-linux"

def safe_https(url):
    value = urllib.parse.urlsplit(url)
    need(value.scheme == "https" and value.hostname in HOSTS and
         value.username is None and value.password is None and
         value.port in (None, 443) and not value.fragment, "Official HTTPS only")
    return value

class Redirects(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.count = 0
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        safe_https(newurl)
        self.count += 1
        need(self.count <= 3, "Official redirect bound")
        return super().redirect_request(request, fp, code, msg, headers, newurl)

@contextlib.contextmanager
def deadline(seconds):
    def expired(number, frame):
        raise TimeoutError("Whole HTTP deadline")
    previous = signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)

def download(url, path, maximum, seconds, expected_bytes=None):
    need(url in {
        "https://api.github.com/repos/leanprover/lean4/releases/assets/250981932",
        "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst"},
        "Only the two fixed official runtime endpoints")
    need(seconds in (45, 600) and maximum in (MIB, 343842845), "Fixed HTTP budgets")
    safe_https(url)
    redirect = Redirects()
    opener = urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=ssl.create_default_context()), redirect)
    request = urllib.request.Request(url, headers={
        "User-Agent": "p196-isolated14-official-runtime",
        "Accept": "application/vnd.github+json" if "api.github.com" in url else "application/octet-stream",
        "Accept-Encoding": "identity"})
    total = 0
    with deadline(seconds):
        with opener.open(request, timeout=min(seconds, 45)) as response:
            safe_https(response.url)
            need(response.status == 200, "Successful official download")
            need(response.headers.get("Content-Encoding", "identity") == "identity",
                 "Literal download encoding")
            size = response.headers.get("Content-Length")
            if size is not None:
                need(size.isdigit() and int(size) <= maximum, "HTTP declared size bound")
                if expected_bytes is not None:
                    need(int(size) == expected_bytes, "Exact HTTP asset size")
            with P.no_symlink(path).open("xb") as stream:
                while True:
                    block = response.read(1024*1024)
                    if not block:
                        break
                    total += len(block)
                    need(total <= maximum, "HTTP body bound")
                    stream.write(block)
                stream.flush()
                os.fsync(stream.fileno())
    need(expected_bytes is None or total == expected_bytes, "Whole fixed asset length")
    return {"identity": P.file_identity(path, maximum), "redirect_count": redirect.count,
            "official_initial_url": url, "complete": True}

def relative_member(name):
    name = name.rstrip("/")
    path = P.safe_path(name)
    parts = path.parts
    need(parts and parts[0] == PREFIX, "Exact official archive prefix")
    return "/".join(parts[1:])

class BoundedReader:
    def __init__(self, stream, maximum):
        self.stream, self.maximum, self.total = stream, maximum, 0
    def read(self, size=-1):
        need(size >= 0, "Bounded decompressor read")
        raw = self.stream.read(min(size, 1024*1024))
        self.total += len(raw)
        need(self.total <= self.maximum, "Complete decompressed stream bound")
        return raw

def extract_archive(archive, toolchain, evidence):
    toolchain.mkdir(parents=True, exist_ok=False)
    zstd = shutil.which("zstd", path="/usr/bin:/bin")
    need(zstd is not None, "System zstd required")
    stderr_path = evidence / "zstd.stderr"
    process = subprocess.Popen([zstd, "-d", "--stdout", "--", str(archive)],
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        start_new_session=True, preexec_fn=S.child_limits)
    observed, problems = [0], []
    def drain():
        try:
            with stderr_path.open("xb") as out:
                while True:
                    raw = process.stderr.read(65536)
                    if not raw:
                        break
                    room = max(0, 4*MIB-observed[0])
                    observed[0] += len(raw)
                    out.write(raw[:room])
                    if observed[0] > 4*MIB:
                        problems.append("zstd stderr overflow")
                        process.kill()
                out.flush()
                os.fsync(out.fileno())
        except BaseException as error:
            problems.append(type(error).__name__)
    thread = threading.Thread(target=drain, daemon=True)
    thread.start()
    catalog, links, total, members = {}, {}, 0, 0
    reader = BoundedReader(process.stdout, 8*GIB + 64*MIB)
    success = False
    try:
        with tarfile.open(fileobj=reader, mode="r|", ignore_zeros=True) as package:
            for member in package:
                members += 1
                need(members <= 65536, "Archive member bound")
                relative = relative_member(member.name)
                if not relative:
                    need(member.isdir(), "Archive root is directory")
                    continue
                need(relative not in catalog and relative not in links, "Duplicate archive member")
                path = P.no_symlink(toolchain / relative)
                need(not path.exists() or member.isdir() and path.is_dir(), "No archive overwrite")
                need(not member.issparse(), "Sparse runtime member forbidden")
                if member.isdir():
                    path.mkdir(parents=True, exist_ok=True)
                    catalog[relative] = {"kind": "directory", "archive_mode": member.mode}
                elif member.isfile():
                    need(0 <= member.size <= GIB, "Runtime member size bound")
                    total += member.size
                    need(total <= 8*GIB, "Expanded runtime bound")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    source = package.extractfile(member)
                    need(source is not None, "Complete regular archive body")
                    with source, path.open("xb") as out:
                        count = 0
                        while True:
                            raw = source.read(1024*1024)
                            if not raw:
                                break
                            count += len(raw)
                            need(count <= member.size, "Member stream bound")
                            out.write(raw)
                        out.flush()
                        os.fsync(out.fileno())
                    need(count == member.size, "Whole regular member")
                    os.chmod(path, 0o755 if member.mode & 0o111 else 0o644)
                    catalog[relative] = {"kind": "file", "archive_mode": member.mode,
                                         "identity": P.file_identity(path, GIB)}
                elif member.issym() or member.islnk():
                    need(member.linkname and "\0" not in member.linkname and
                         not PurePosixPath(member.linkname).is_absolute(), "Relative runtime link")
                    if member.islnk():
                        target = relative_member(member.linkname)
                    else:
                        pieces = list(PurePosixPath(relative).parent.parts)
                        for piece in member.linkname.split("/"):
                            if piece in ("", "."):
                                continue
                            if piece == "..":
                                need(pieces, "Runtime link escape")
                                pieces.pop()
                            else:
                                pieces.append(piece)
                        target = "/".join(pieces)
                        P.safe_path(target)
                    links[relative] = {"kind": "hardlink" if member.islnk() else "symlink",
                                       "linkname": member.linkname, "target": target,
                                       "archive_mode": member.mode}
                else:
                    raise ValueError("Special runtime archive member")
        while reader.read(1024*1024):
            pass
        need(process.wait(timeout=5) == 0, "Successful complete zstd decoding")
        thread.join(timeout=5)
        need(not thread.is_alive() and not problems, "Complete bounded decoder stderr")
        for relative, link in sorted(links.items()):
            target, seen = link["target"], {relative}
            while target in links:
                need(target not in seen and len(seen) < 64, "Runtime link cycle/depth")
                seen.add(target)
                target = links[target]["target"]
            need(target in catalog and catalog[target]["kind"] == "file",
                 "Runtime link must resolve to a regular member")
            source, destination = toolchain / target, toolchain / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            need(not destination.exists(), "No materialized link overwrite")
            total += catalog[target]["identity"]["bytes"]
            need(total <= 8*GIB, "Link-expanded runtime bound")
            with source.open("rb") as inp, destination.open("xb") as out:
                shutil.copyfileobj(inp, out, 1024*1024)
                out.flush()
                os.fsync(out.fileno())
            os.chmod(destination, source.stat().st_mode & 0o777)
            pin = P.file_identity(destination, GIB)
            need(pin == catalog[target]["identity"], "Literal resolved link copy")
            catalog[relative] = {**link, "resolved_regular_member": target,
                                 "identity": pin, "materialization": "independent-single-link-copy"}
        success = True
        return {"members": members, "regular_and_link_bytes": total,
                "decompressed_bytes": reader.total, "catalog": catalog,
                "zstd_returncode": process.returncode,
                "zstd_stderr": P.file_identity(stderr_path, 4*MIB),
                "complete": True}
    finally:
        if process.poll() is None:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=5)
        thread.join(timeout=5)
        if not success:
            P.write_json(evidence / "extraction-failure.json",
                         {"complete": False, "members_observed": members,
                          "returncode": process.returncode, "stderr_bytes_observed": observed[0]})

def materialize_checker(bundle, root):
    need(bundle["schema"] == "p196.isolated14.official-checker-source.v1" and
         bundle["commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f" and
         bundle["tree"] == "2153faeae5e2e0fd2a8bc04bde47f0c81174dc20",
         "Exact official default checker source")
    rows = bundle["files"]
    need(len(rows) == 21 and len({r["path"] for r in rows}) == 21,
         "Whole official checker tree")
    root.mkdir(parents=True, exist_ok=False)
    result = {}
    for row in rows:
        path = str(P.safe_path(row["path"]))
        raw = row["complete_utf8"].encode()
        need(P.bytes_identity(raw) == row["identity"] and row["mode"] in ("100644", "100755"),
             "Whole official checker source identity")
        P.write_new(root / path, raw)
        os.chmod(root / path, 0o755 if row["mode"] == "100755" else 0o644)
        result[path] = row["identity"]
    need(P.strict_json(P.read_exact(root / "lake-manifest.json", MIB))["packages"] == [],
         "No unbound checker dependencies")
    need(P.read_exact(root / "lean-toolchain", 128).decode().strip() ==
         "leanprover/lean4:v4.19.0", "Official checker toolchain")
    return result

def validate_library_catalog(library, catalog):
    need(library and "Init.olean" in library and "Std.olean" in library,
         "Complete selected official library")
    for relative, pin in library.items():
        P.safe_path(relative)
        need(relative != "P196.olean" and not relative.startswith("P196/"),
             "No inherited project object")
        member = catalog.get("lib/lean/" + relative)
        need(member is not None and member.get("identity") == pin,
             "Every library file has whole official archive provenance")
    return True

def main():
    need(len(sys.argv) == 5, "runtime.py provenance checker-bundle work evidence")
    provenance = P.strict_json(P.read_exact(sys.argv[1], MIB))
    checker_bundle = P.strict_json(P.read_exact(sys.argv[2], MIB))
    work, evidence = P.no_symlink(sys.argv[3]), P.no_symlink(sys.argv[4])
    work.mkdir(parents=True, exist_ok=False)
    evidence.mkdir(parents=True, exist_ok=False)
    selected = provenance["selected_release_asset"]
    before_path, after_path = evidence/"asset-before.json", evidence/"asset-after.json"
    download(selected["url"], before_path, MIB, 45)
    before = P.strict_json(P.read_exact(before_path, MIB))
    P.validate_asset(before, selected)
    archive = evidence / selected["name"]
    acquisition = download(selected["browser_download_url"], archive,
                           selected["size"], 600, selected["size"])
    download(selected["url"], after_path, MIB, 45)
    after = P.strict_json(P.read_exact(after_path, MIB))
    P.validate_asset(after, selected)
    if selected["published_digest"] is not None:
        need(selected["published_digest"] == "sha256:" + acquisition["identity"]["sha256"],
             "Published official digest")
    P.write_json(evidence / "asset-acquisition.json",
                 {"before": P.file_identity(before_path, MIB),
                  "after": P.file_identity(after_path, MIB), "acquisition": acquisition,
                  "published_digest": selected["published_digest"],
                  "expected_archive_digest": None, "fresh_observed_archive": acquisition["identity"]})
    toolchain = work / "toolchain"
    extracted = extract_archive(archive, toolchain, evidence)
    P.write_json(evidence / "archive-members.json", extracted, 16*MIB)
    runtime = provenance["selected_runtime"]
    lean, shared = toolchain/"bin/lean", toolchain/"lib/lean/libleanshared.so"
    need(P.file_identity(lean, GIB) == runtime["binaries"]["lean"] and
         P.file_identity(shared, GIB) == runtime["binaries"]["shared_library"],
         "Exact historical official compiler and shared library")
    project_verifier = work.parent / "project/verify.py"
    spec = importlib.util.spec_from_file_location("isolated_project_verifier", project_verifier)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    library = verifier.library_inventory(toolchain/"lib/lean")
    validate_library_catalog(library, extracted["catalog"])
    P.write_json(evidence / "official-library.json", library, 16*MIB)
    checker_root = work / "checker"
    source_before = materialize_checker(checker_bundle, checker_root)
    P.write_json(evidence / "checker-source-before.json", source_before)
    env = {"PATH": str(toolchain/"bin") + ":/usr/bin:/bin", "HOME": str(work/"home"),
           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1",
           "ELAN_TOOLCHAIN": "leanprover/lean4:v4.19.0"}
    Path(env["HOME"]).mkdir()
    for index, target in enumerate(("Lean4Checker", "lean4checker"), 1):
        result = S.run("official-checker-build-" + str(index),
                       [str(toolchain/"bin/lake"), "build", target],
                       checker_root, env, evidence/("build-"+str(index)), 600)
        need(result["passed"], "Official default checker build failed")
    source_after = {path: P.file_identity(checker_root/path, MIB) for path in source_before}
    need(source_before == source_after, "Official source unchanged after build")
    P.write_json(evidence / "checker-source-after.json", source_after)
    checker = checker_root/".lake/build/bin/lean4checker"
    need(P.file_identity(checker, GIB) == runtime["binaries"]["checker"],
         "Exact established default official checker binary")
    with checker.open("rb") as source, (evidence/"default-lean4checker").open("xb") as sink:
        shutil.copyfileobj(source, sink, 1024*1024)
        sink.flush()
        os.fsync(sink.fileno())
    need(P.file_identity(evidence/"default-lean4checker", GIB) == runtime["binaries"]["checker"],
         "Complete fresh default checker custody")
    need(verifier.library_inventory(toolchain/"lib/lean") == library,
         "Official library unchanged after checker build")
    P.write_json(evidence / "runtime-ready.json", {
        "schema": "p196.isolated14.runtime-ready.v1", "status": "EXACT_OFFICIAL_RUNTIME_READY",
        "lean": str(lean), "checker": str(checker), "library": str(toolchain/"lib/lean"),
        "binaries": runtime["binaries"], "official_asset": acquisition["identity"],
        "library_identity": P.file_identity(evidence/"official-library.json", 16*MIB),
        "archive_catalog": P.file_identity(evidence/"archive-members.json", 16*MIB),
        "checker_source": checker_bundle["commit"], "native_project_execution": False})
    return 0

if __name__ == "__main__":
    try:
        exit_code = main()
    except BaseException as error:
        print("Official runtime preparation failed: " + type(error).__name__, file=sys.stderr)
        exit_code = 1
    sys.exit(exit_code)
