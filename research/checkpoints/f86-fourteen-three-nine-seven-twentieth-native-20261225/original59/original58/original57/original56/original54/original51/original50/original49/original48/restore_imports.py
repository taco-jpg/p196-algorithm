"""Pinned proof-product restoration; no subprocess or native proof execution."""
from __future__ import annotations
import hashlib, json, os, re, shutil, stat, tarfile, tempfile, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
GLOBAL_SCHEMA = "p196-r71-global-accepted-provider-manifest-v1"
COMPAT_SCHEMA = "p196-r71-head3-compatibility-provider-manifest-v1"
COMPAT_PURPOSE = "same_object_compatibility_replay_only"
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
GIT_SHA = re.compile(r"[0-9a-f]{40}\Z")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
KINDS = {"repository_file", "artifact", "archive_member", "nested_archive"}

class RestoreError(RuntimeError):
    pass

def need(condition, message):
    if not condition:
        raise RestoreError(message)

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda: f.read(1048576), b""):
            h.update(b)
    return h.hexdigest()

def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "duplicate JSON key: " + key)
        out[key] = value
    return out

def parse_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object)

def regular(path):
    path = Path(path)
    need(path.exists() and not path.is_symlink(), "missing or linked file: " + str(path))
    need(stat.S_ISREG(path.lstat().st_mode), "nonregular file: " + str(path))

def clean_root(path):
    path = Path(os.path.abspath(os.fspath(path)))
    for p in [*reversed(path.parents), path]:
        need(not p.is_symlink(), "linked root component: " + str(p))
    return path

def mkdir(path):
    path = clean_root(path)
    path.mkdir(parents=True, exist_ok=True)
    need(path.is_dir(), "not a directory: " + str(path))
    return path

def relative(value):
    need(isinstance(value, str) and value and "\0" not in value and "\\" not in value, "invalid relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and ".." not in p.parts and p.parts, "unsafe relative path")
    return p.as_posix()

def module_path(name, suffix):
    need(isinstance(name, str) and MODULE.fullmatch(name), "invalid module name")
    return name.replace(".", "/") + suffix

def write_json(path, value):
    path = Path(path)
    mkdir(path.parent)
    if path.exists() or path.is_symlink():
        regular(path)
    fd, tmp = tempfile.mkstemp(prefix=".intake-", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(value, f, indent=2, ensure_ascii=False)
            f.write("\n")
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)

def preserve_bytes(path, raw):
    path = Path(path)
    mkdir(path.parent)
    if path.exists() or path.is_symlink():
        regular(path)
        need(path.read_bytes() == raw, "existing evidence bytes differ")
    else:
        with path.open("xb") as f:
            f.write(raw)
    path.chmod(0o444)

def copy_exact(source, destination, sha, size=None):
    regular(source)
    need(digest(source) == sha, "source hash changed before copy")
    if size is not None:
        need(Path(source).stat().st_size == size, "source size changed before copy")
    destination = Path(destination)
    mkdir(destination.parent)
    if destination.exists() or destination.is_symlink():
        regular(destination)
        need(digest(destination) == sha, "existing evidence hash differs")
    else:
        with Path(source).open("rb") as src, destination.open("xb") as dst:
            shutil.copyfileobj(src, dst, 1048576)
        need(digest(destination) == sha, "copy hash mismatch")
    destination.chmod(0o444)

def pinned_file(packet, name, pins):
    need(relative(name) == name, "noncanonical packet path")
    sha = pins.get("files", {}).get(name)
    need(isinstance(sha, str) and SHA256.fullmatch(sha), "missing exact pin: " + name)
    path = clean_root(packet / name)
    regular(path)
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == sha, "packet hash mismatch: " + name)
    return raw

def load_packet(packet, name, global_mode):
    packet = clean_root(packet)
    regular(packet / "gate_pins.json")
    pins = parse_json((packet / "gate_pins.json").read_bytes())
    raw = pinned_file(packet, name, pins)
    manifest = parse_json(raw)
    need(manifest.get("enabled") is True, "manifest is disabled")
    if global_mode:
        need(manifest.get("schema") == GLOBAL_SCHEMA, "wrong global manifest schema")
        need(manifest.get("pending_roots") == [], "missing or pending producer roots")
        need(manifest.get("context_conflicts") == [], "missing or unresolved context conflicts")
        need(manifest.get("pending_producers", []) == [], "pending producers")
        c = pins.get("closure", {})
        need(c.get("file") == name and c.get("sha256") == pins["files"][name], "closure hash mismatch")
        need(type(c.get("expected_import_count")) is int and c["expected_import_count"] == len(manifest.get("imports", [])), "closure count mismatch")
    return packet, pins, raw, manifest

def validate_graph(manifest):
    rows = manifest.get("imports")
    need(isinstance(rows, list) and rows, "empty module manifest")
    prefixes = manifest.get("project_prefixes")
    need(isinstance(prefixes, list) and prefixes and all(p in {"P196.", "P196Research13."} for p in prefixes), "invalid project prefixes")
    standard = manifest.get("standard_imports")
    need(isinstance(standard, list) and set(standard) <= {"Std", "Init"}, "unsupported standard import scope")
    modules = {}
    for row in rows:
        name = row.get("module")
        module_path(name, ".olean")
        need(any(name.startswith(p) for p in prefixes) and name not in modules, "out-of-scope or duplicate module")
        need(isinstance(row.get("imports"), list) and all(isinstance(i, str) and MODULE.fullmatch(i) for i in row["imports"]), "invalid declared imports")
        need(isinstance(row.get("original_acceptance"), dict) and row["original_acceptance"], "missing original acceptance provenance")
        for role in ("source", "object"):
            p = row.get(role)
            need(isinstance(p, dict) and isinstance(p.get("sha256"), str) and SHA256.fullmatch(p["sha256"]), "missing product hash")
            need(type(p.get("bytes")) is int and p["bytes"] >= 0, "missing exact product size")
        modules[name] = row
    done, active = set(), set()
    def visit(name):
        if name in standard:
            return
        need(name in modules, "unbound project import: " + name)
        if name in done:
            return
        need(name not in active, "cyclic import graph")
        active.add(name)
        for child in modules[name]["imports"]:
            visit(child)
        active.remove(name)
        done.add(name)
    for name in modules:
        visit(name)
    for name in manifest.get("accepted_roots", []):
        need(name in modules, "accepted root absent from graph")
    return modules

def lean_imports(raw):
    text, masked = raw.decode("utf-8-sig"), []
    i = depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; masked.extend("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; masked.extend("  "); i += 2
            else:
                masked.append("\n" if text[i] == "\n" else " "); i += 1
        elif quoted:
            if text[i] == "\\" and i + 1 < len(text):
                masked.extend("  "); i += 2
            elif text[i] == '"':
                quoted = False; masked.append(" "); i += 1
            else:
                masked.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; masked.extend("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            masked.extend(" " * (end - i)); i = end
        elif text[i] == '"':
            quoted = True; masked.append(" "); i += 1
        else:
            masked.append(text[i]); i += 1
    need(not depth and not quoted, "unterminated source comment or string")
    imports = []
    for line in "".join(masked).splitlines():
        match = re.match(r"^[ \t]*import[ \t]+(.+?)\s*$", line)
        if match:
            names = match.group(1).split()
            need(names and all(MODULE.fullmatch(n) for n in names), "unsupported source import syntax")
            imports.extend(names)
    return imports

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        url = urllib.parse.urlsplit(newurl)
        need(url.scheme == "https" and not url.username and not url.password, "unsafe artifact redirect")
        result = super().redirect_request(req, fp, code, msg, headers, newurl)
        if result is not None:
            result.remove_header("Authorization")
            result.remove_header("Proxy-Authorization")
        return result

class Resolver:
    def __init__(self, manifest, cache_root):
        self.providers = manifest.get("providers")
        need(isinstance(self.providers, dict), "missing provider map")
        need(manifest.get("repository", REPOSITORY) == REPOSITORY, "unexpected repository")
        self.cache = mkdir(cache_root / "payloads")
        self.handles, self.indices = {}, {}
        self.active, self.checked = set(), set()
        self.downloads = []
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        for key, provider in self.providers.items():
            need(isinstance(key, str) and key, "invalid provider identifier")
            self.validate(provider)

    def close(self):
        for _, handle in self.handles.values():
            handle.close()

    def validate(self, spec):
        need(isinstance(spec, dict) and spec.get("kind") in KINDS, "invalid provider kind")
        need(isinstance(spec.get("sha256"), str) and SHA256.fullmatch(spec["sha256"]), "provider hash missing")
        need(spec.get("repository", REPOSITORY) == REPOSITORY and spec.get("repository_full_name", REPOSITORY) == REPOSITORY, "provider repository mismatch")
        if "bytes" in spec:
            need(type(spec["bytes"]) is int and spec["bytes"] >= 0, "invalid provider size")
        if "git_blob" in spec:
            need(isinstance(spec["git_blob"], str) and GIT_SHA.fullmatch(spec["git_blob"]), "invalid Git blob pin")
        if spec["kind"] == "repository_file":
            need(isinstance(spec.get("commit"), str) and GIT_SHA.fullmatch(spec["commit"]), "repository provider needs immutable commit")
            relative(spec.get("path"))
        elif spec["kind"] == "artifact":
            need(type(spec.get("artifact_id")) is int and spec["artifact_id"] > 0, "invalid artifact identifier")
        else:
            need(spec.get("archive") in self.providers, "undeclared parent archive")
            relative(spec.get("member"))
        if spec["kind"] in {"repository_file", "artifact"}:
            self.limit(spec)

    @staticmethod
    def limit(spec):
        values = [spec[k] for k in ("limit", "download_limit_bytes") if k in spec]
        need(all(type(n) is int and n >= 0 for n in values), "invalid download limit")
        need(len(set(values)) <= 1, "conflicting download limits")
        maximum = values[0] if values else spec.get("bytes")
        need(type(maximum) is int and maximum >= 0, "remote provider needs exact bytes or limit")
        need("bytes" not in spec or spec["bytes"] <= maximum, "provider size exceeds limit")
        return maximum

    def check_file(self, path, spec):
        regular(path)
        if "bytes" in spec:
            need(path.stat().st_size == spec["bytes"], "provider size mismatch")
        need(digest(path) == spec["sha256"], "provider SHA256 mismatch")
        if "git_blob" in spec:
            h = hashlib.sha1(b"blob " + str(path.stat().st_size).encode() + b"\0")
            with path.open("rb") as f:
                for b in iter(lambda: f.read(1048576), b""):
                    h.update(b)
            need(h.hexdigest() == spec["git_blob"], "original Git blob mismatch")

    def stream(self, stream, target, spec, maximum):
        fd, tmp = tempfile.mkstemp(prefix=".download-", dir=self.cache)
        count, h = 0, hashlib.sha256()
        try:
            with os.fdopen(fd, "wb") as out:
                while True:
                    b = stream.read(min(1048576, maximum - count + 1))
                    if not b:
                        break
                    count += len(b)
                    need(count <= maximum, "provider exceeds its byte bound")
                    h.update(b); out.write(b)
            need(h.hexdigest() == spec["sha256"], "provider SHA256 mismatch")
            if "bytes" in spec:
                need(count == spec["bytes"], "provider exact size mismatch")
            self.check_file(Path(tmp), spec)
            os.chmod(tmp, 0o444)
            if target.exists() or target.is_symlink():
                self.check_file(target, spec)
            else:
                os.replace(tmp, target)
        finally:
            if os.path.exists(tmp):
                os.unlink(tmp)

    def download(self, spec, target):
        if spec["kind"] == "repository_file":
            path = urllib.parse.quote(spec["path"], safe="/")
            url = f"https://api.github.com/repos/{REPOSITORY}/contents/{path}?ref={spec['commit']}"
            accept = "application/vnd.github.raw+json"
        else:
            url = f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{spec['artifact_id']}/zip"
            accept = "application/vnd.github+json"
        headers = {"Accept": accept, "User-Agent": "p196-pinned-import-restorer", "X-GitHub-Api-Version": "2022-11-28"}
        if self.token:
            headers["Authorization"] = "Bearer " + self.token
        request = urllib.request.Request(url, headers=headers, method="GET")
        try:
            with self.opener.open(request, timeout=60) as response:
                self.stream(response, target, spec, self.limit(spec))
        except urllib.error.HTTPError as error:
            raise RestoreError(f"GitHub read failed with HTTP {error.code}") from None
        except urllib.error.URLError:
            raise RestoreError("GitHub read failed before completion") from None
        self.downloads.append({"provider": spec, "bytes": target.stat().st_size, "sha256": spec["sha256"]})

    def archive(self, identifier):
        if identifier in self.handles:
            return self.handles[identifier], self.indices[identifier]
        need(identifier in self.providers and identifier not in self.active, "unknown or cyclic archive provider")
        self.active.add(identifier)
        try:
            spec = self.providers[identifier]
            path = self.materialize(spec)
            fmt = spec.get("format")
            need(fmt in {"zip", "tar.gz"}, "archive format must be explicit zip or tar.gz")
            handle = zipfile.ZipFile(path) if fmt == "zip" else tarfile.open(path, mode="r:gz")
            entries = handle.infolist() if fmt == "zip" else handle.getmembers()
            index = {}
            for entry in entries:
                name = entry.filename if fmt == "zip" else entry.name
                try:
                    canonical = relative(name)
                except RestoreError:
                    continue
                index.setdefault(canonical, []).append(entry)
            self.handles[identifier], self.indices[identifier] = (fmt, handle), index
            return self.handles[identifier], index
        finally:
            self.active.remove(identifier)

    def member(self, spec, target):
        (fmt, handle), index = self.archive(spec["archive"])
        key = relative(spec["member"])
        entries = index.get(key, [])
        need(len(entries) == 1, "missing or duplicate proof archive member: " + key)
        entry = entries[0]
        actual = entry.filename if fmt == "zip" else entry.name
        need(actual == spec["member"], "unlisted archive path alias")
        is_regular = (not entry.is_dir() and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG)) if fmt == "zip" else entry.isreg() and not entry.issym() and not entry.islnk()
        need(is_regular, "linked or nonregular proof archive member")
        for ancestor in PurePosixPath(key).parents:
            if ancestor.as_posix() == ".":
                continue
            for parent in index.get(ancestor.as_posix(), []):
                need(parent.is_dir() if fmt == "zip" else parent.isdir(), "non-directory proof archive ancestor")
        size = entry.file_size if fmt == "zip" else entry.size
        if "bytes" in spec:
            need(size == spec["bytes"], "archive member size mismatch")
        stream = handle.open(entry) if fmt == "zip" else handle.extractfile(entry)
        need(stream is not None, "unreadable proof member")
        with stream:
            self.stream(stream, target, spec, size)

    def materialize(self, spec):
        self.validate(spec)
        target = self.cache / spec["sha256"]
        identity = json.dumps(spec, sort_keys=True, separators=(",", ":"))
        if spec["kind"] in {"archive_member", "nested_archive"} and identity not in self.checked:
            self.member(spec, target)
        elif target.exists() or target.is_symlink():
            self.check_file(target, spec)
        elif spec["kind"] in {"archive_member", "nested_archive"}:
            self.member(spec, target)
        else:
            self.download(spec, target)
        self.checked.add(identity)
        return target

COMPAT_MODULES = json.loads(r'''{"P196.Foundations.LychrelDigitSums":{"source":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","imports":["Std"]},"P196.Agent1PeriodicEighteenReturn.RunAncestry":{"source":"d3728fa7a54007de9d698a5810fb4e5275215f438595c6510e2bbaab50eb7781","object":"172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2","imports":["P196.Foundations.LychrelDigitSums"]},"P196.Drafts.Agent106RunBirths.ModuleAttempt01":{"source":"f0f7adfd4e878206d62e5fc9b821ca2dd63003e5a45a46ac953560d4693f43c9","object":"66b9b51e03fe56756f0c87e12754f9bf19722be2e85e71263c59f91b89119ddf","imports":["P196.Foundations.LychrelDigitSums"]},"P196.Drafts.Agent106RunBirths.OverflowBirths":{"source":"3b58692a71b0ab3e7ae32dac6cb255f994c5fd2a70435a38a876007f0c4f4709","object":"af4493ef576ed0a40ab7bad99da4bb8a0353cf2009cc2d873252512c5a05007a","imports":["P196.Foundations.LychrelDigitSums"]},"P196.Direct196Nongrowth.IncomingNineEighteen":{"source":"f630e981a86b753d4c63f2e2cee2651f5472fa9b4f6cd26005d431beaa9f17ac","object":"63bbc8a21eef858f5f55dcc017794912eeafc7a0142be25876551f3b6659417c","imports":["P196.Agent1PeriodicEighteenReturn.RunAncestry","P196.Drafts.Agent106RunBirths.ModuleAttempt01","P196.Drafts.Agent106RunBirths.OverflowBirths"]},"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":{"source":"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da","object":"d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92","imports":["P196.Foundations.LychrelDigitSums"]},"P196.Actual196NongrowthAdjacency.OneNineGrowthHead":{"source":"779b8647ff2cae2cc0f3ff95590524c04b53c11a3d3f97d555875fdd40376f50","object":"e07fcfc2668d1ea63c10ff50355871d0376c4ab918d6c72babf8175f86d89efc","imports":["P196.Direct196Nongrowth.IncomingNineEighteen","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]}}''')
COMPAT_VARIANTS = json.loads(r'''{"P196.Agent1PeriodicEighteenReturn.RunAncestry":{"selected":"172e717a0ebb6af04ff14634b727a95867a9973236606f6b6bdc4ea2ff291cf2","original":"c5444a2db065f31066dbf78271f35dfe53428ec8b6a853a1c01298c319e4604b","record":"f6eeb9f4b73aa455d4020adb2f353bff362b31d2214e6b95cd68d7bf85ac346c"},"P196.Drafts.Agent106RunBirths.OverflowBirths":{"selected":"af4493ef576ed0a40ab7bad99da4bb8a0353cf2009cc2d873252512c5a05007a","original":"7e556c93c98e76b955fb785cf9caa2aec85546da8aa04ec835816091febbf56a","record":"20bfb1ce350ba913312b5f023136c19c8883a6ba099f819a573f537a26b69339"}}''')
COMPAT_REPLAYS = ["P196.Direct196Nongrowth.IncomingNineEighteen", "P196.Actual196NongrowthAdjacency.OneNineGrowthHead"]
COMPAT_KEYS = {
    COMPAT_REPLAYS[0]: "db949a1df4a0727609a45abb01f88b2c008ba0d74e3084e7e1fd7ec67a138b6f",
    COMPAT_REPLAYS[1]: "3ca144827071bf34b03ec0c744b5fa5220ec90ab8586ac13dedd7619ba0e6ef2",
}

def validate_compatibility(packet, pins, manifest):
    need(manifest.get("schema") == COMPAT_SCHEMA and manifest.get("purpose") == COMPAT_PURPOSE, "wrong compatibility scope")
    need(manifest.get("status") == "PREPARED_NOT_ACCEPTED", "compatibility input status changed")
    need(manifest.get("original_context_compatibility") == "UNVERIFIED" and manifest.get("compatibility_receipt") is None, "input manifest claims compatibility acceptance")
    rows = validate_graph(manifest)
    need(set(rows) == set(COMPAT_MODULES) and manifest.get("expected_module_count") == 7, "compatibility scope must be exactly the frozen seven modules")
    for name, expected in COMPAT_MODULES.items():
        row = rows[name]
        need(row["source"]["sha256"] == expected["source"] and row["object"]["sha256"] == expected["object"] and row["imports"] == expected["imports"], "compatibility product scope changed")
    variants = manifest.get("selected_variants")
    need(isinstance(variants, list) and len(variants) == 2, "two original variant records required")
    by_name = {v.get("module"): v for v in variants}
    need(set(by_name) == set(COMPAT_VARIANTS), "variant module scope changed")
    for name, expected in COMPAT_VARIANTS.items():
        v, row = by_name[name], rows[name]
        need(v.get("chosen_object_sha256") == expected["selected"] and v.get("original_head_object_sha256") == expected["original"] and v.get("original_strong_acceptance_record_sha256") == expected["record"], "variant provenance changed")
        need(v.get("source_sha256") == row["source"]["sha256"] and v.get("source_bytes") == row["source"]["bytes"] and v.get("chosen_object_bytes") == row["object"]["bytes"] and v.get("imports") == row["imports"], "variant input identity mismatch")
        need(row["original_acceptance"].get("record_sha256") == expected["record"] and row["original_acceptance"].get("record_module_entry") == v.get("original_strong_receipt"), "original StrongEntry receipt mismatch")
    need(manifest.get("affected_reused_consumers") == COMPAT_REPLAYS, "consumer scope changed")
    need(manifest.get("native_scope") == {"new_source_compilations": 0, "new_theorem_credit": 0, "official_replay_modules": COMPAT_REPLAYS}, "compatibility command scope changed")
    cache_row = rows["P196.Drafts.Agent106RunBirths.ModuleAttempt01"]["original_acceptance"]
    need(cache_row.get("replay_key") is None and cache_row.get("status") == "COMPILED_IMPORT_CACHE_ONLY_NO_INDIVIDUAL_REPLAY_ACCEPTANCE", "cache provenance was promoted")
    raw = pinned_file(packet, "compatibility-plan.json", pins)
    plan = parse_json(raw)
    need(plan.get("schema") == "p196-r71-head3-context-compatibility-plan-v1" and plan.get("status") == "PREPARED_NOT_EXECUTED" and plan.get("compatibility_result") is None, "wrong compatibility plan")
    need(plan.get("chosen_variants") == variants and plan.get("head_closure_module_count") == 7 and plan.get("all_other_imports_identical") is True, "plan/input variants differ")
    commands = plan.get("commands")
    need(isinstance(commands, list) and len(commands) == 2, "compatibility command count changed")
    for command, name in zip(commands, COMPAT_REPLAYS):
        need(command.get("argv") == ["<pinned-official-lean4checker>", name] and command.get("source_compilation") is False and command.get("expected_exit_code") == 0, "unexpected compatibility command")
    consumers = plan.get("affected_reused_consumers", [])
    need([r.get("module") for r in consumers] == COMPAT_REPLAYS, "plan consumer order changed")
    for entry in consumers:
        row = rows[entry["module"]]
        original = row["original_acceptance"]
        need(entry["source"]["sha256"] == row["source"]["sha256"] and entry["object"]["sha256"] == row["object"]["sha256"] and entry["imports"] == row["imports"] and entry["original_accepted_replay_key"] == COMPAT_KEYS[entry["module"]] and original.get("replay_key") == COMPAT_KEYS[entry["module"]], "original consumer identity changed")
        need(isinstance(original.get("trace"), dict) and original["trace"].get("sha256") == entry["trace"]["sha256"], "original consumer trace changed")
    return raw

def walk_providers(value, location=""):
    if isinstance(value, dict):
        if value.get("kind") in KINDS:
            yield location or "/", value
            return
        for key, child in value.items():
            yield from walk_providers(child, location + "/" + key.replace("~", "~0").replace("/", "~1"))
    elif isinstance(value, list):
        for i, child in enumerate(value):
            yield from walk_providers(child, location + "/" + str(i))

def contains_subtree(value, expected):
    if value == expected:
        return True
    children = value.values() if isinstance(value, dict) else value if isinstance(value, list) else ()
    return any(contains_subtree(child, expected) for child in children)

def leaves(value):
    if isinstance(value, dict):
        for child in value.values():
            yield from leaves(child)
    elif isinstance(value, list):
        for child in value:
            yield from leaves(child)
    elif isinstance(value, str):
        yield value

def freeze_imports(root):
    for directory, dirs, files in os.walk(root, topdown=False, followlinks=False):
        for name in files:
            p = Path(directory) / name
            regular(p); p.chmod(0o444)
        for name in dirs:
            p = Path(directory) / name
            need(not p.is_symlink(), "linked import directory")
            p.chmod(0o555)
    root.chmod(0o555)

def verify_unchanged(import_root, snapshot):
    """Check exact inventory, immutable modes, and every object SHA."""
    root = clean_root(import_root)
    need(root.is_dir() and isinstance(snapshot, dict) and snapshot, "invalid immutable snapshot")
    allowed_dirs = {""}
    for name, sha in snapshot.items():
        need(relative(name) == name and name.endswith(".olean") and isinstance(sha, str) and SHA256.fullmatch(sha), "invalid snapshot entry")
        allowed_dirs.update(p.as_posix() for p in PurePosixPath(name).parents if p.as_posix() != ".")
    found = {}
    for directory, dirs, files in os.walk(root, followlinks=False):
        p = Path(directory)
        rel_dir = p.relative_to(root).as_posix()
        rel_dir = "" if rel_dir == "." else rel_dir
        need(rel_dir in allowed_dirs and not p.is_symlink() and p.stat().st_mode & 0o222 == 0, "unexpected, linked, or writable import directory")
        for name in dirs:
            need(not (p / name).is_symlink(), "linked import directory")
        for name in files:
            file = p / name
            regular(file)
            key = file.relative_to(root).as_posix()
            need(key in snapshot and file.stat().st_mode & 0o222 == 0, "unexpected or writable import file")
            found[key] = digest(file)
    need(found == snapshot, "immutable import snapshot changed")
    return True

def _restore_products(packet, raw, manifest, cache_root, import_root, evidence_root, compatibility=False, plan_raw=None):
    modules = validate_graph(manifest)
    packet, cache_root, import_root, evidence_root = map(clean_root, (packet, cache_root, import_root, evidence_root))
    for other in (packet, cache_root, evidence_root):
        need(import_root != other and import_root not in other.parents and other not in import_root.parents, "import root is not physically separate")
    need(not import_root.exists() or (import_root.is_dir() and not any(import_root.iterdir())), "import root must be fresh and empty")
    mkdir(cache_root); mkdir(import_root); mkdir(evidence_root)
    intake = {"schema": "p196-r71-import-intake-v1", "status": "restoring_inputs",
              "manifest_sha256": hashlib.sha256(raw).hexdigest(),
              "modules": [], "records": [], "receipts": [], "downloads": [],
              "native_commands_run": 0, "context_conflicts": manifest["selected_variants"] if compatibility else []}
    if compatibility:
        intake.update({"purpose": COMPAT_PURPOSE, "original_context_compatibility": "UNVERIFIED",
                       "selected_variants": manifest["selected_variants"], "compatibility_receipt": None})
    resolver, snapshot = None, {}
    try:
        name = "compatibility_inputs.json" if compatibility else "accepted_imports.json"
        preserve_bytes(evidence_root / name, raw)
        if plan_raw is not None:
            preserve_bytes(evidence_root / "compatibility-plan.json", plan_raw)
        resolver = Resolver(manifest, cache_root)
        for _, spec in walk_providers(manifest):
            resolver.validate(spec)
        records = {}
        for spec in manifest.get("records", []):
            identifier = spec.get("id")
            need(isinstance(identifier, str) and identifier == spec.get("sha256") and identifier not in records, "invalid or duplicate original record identifier")
            product = resolver.materialize(spec)
            target = evidence_root / "original-records" / (identifier + ".json")
            copy_exact(product, target, identifier, spec.get("bytes"))
            records[identifier] = parse_json(target.read_bytes())
            intake["records"].append({"id": identifier, "path": str(target), "sha256": identifier, "provider": spec})
        for location, spec in walk_providers(manifest):
            if location.startswith("/providers/") or location.startswith("/records/") or re.fullmatch(r"/imports/[0-9]+/(source|object)", location):
                continue
            product = resolver.materialize(spec)
            target = evidence_root / "original-receipts" / (spec["sha256"] + ".bin")
            copy_exact(product, target, spec["sha256"], spec.get("bytes"))
            intake["receipts"].append({"manifest_pointer": location, "path": str(target), "bytes": target.stat().st_size, "sha256": spec["sha256"], "provider": spec})
        for name, row in modules.items():
            original = row["original_acceptance"]
            if "record_sha256" in original:
                record_id = original["record_sha256"]
                need(record_id in records, "missing designated original acceptance record")
                entry = original.get("record_module_entry")
                need(isinstance(entry, dict) and contains_subtree(records[record_id], entry), "module entry absent from original record bytes")
                need(entry.get("module", name) == name, "receipt module mismatch")
                hashes = set(leaves(entry))
                need(row["source"]["sha256"] in hashes and row["object"]["sha256"] in hashes, "original record does not bind source/object pair")
            source, obj = resolver.materialize(row["source"]), resolver.materialize(row["object"])
            need(lean_imports(source.read_bytes()) == row["imports"], "source import header differs: " + name)
            relative_object = module_path(name, ".olean")
            source_path = evidence_root / module_path(name, ".lean")
            object_path = import_root / relative_object
            copy_exact(source, source_path, row["source"]["sha256"], row["source"]["bytes"])
            copy_exact(obj, object_path, row["object"]["sha256"], row["object"]["bytes"])
            snapshot[relative_object] = row["object"]["sha256"]
            item = {"module": name, "imports": row["imports"], "source_path": str(source_path),
                    "source_sha256": row["source"]["sha256"], "source_bytes": row["source"]["bytes"],
                    "object_path": str(object_path), "object_sha256": row["object"]["sha256"],
                    "object_bytes": row["object"]["bytes"], "original_acceptance": original,
                    "source_provider": row["source"], "object_provider": row["object"]}
            if compatibility and isinstance(original.get("trace"), dict):
                trace = resolver.materialize(original["trace"])
                h = hashlib.sha256(b"leanprover/lean4:v4.19.0")
                for path in (obj, trace):
                    with path.open("rb") as f:
                        for block in iter(lambda: f.read(1048576), b""):
                            h.update(block)
                expected = original.get("replay_key") or original.get("cache_derived_key")
                need(isinstance(expected, str) and h.hexdigest() == expected, "original object/trace identity differs")
                item["original_trace_path"] = str(evidence_root / "original-receipts" / (original["trace"]["sha256"] + ".bin"))
                item["original_trace_sha256"] = original["trace"]["sha256"]
                item["original_object_trace_key_recomputed"] = expected
            intake["modules"].append(item)
        freeze_imports(import_root)
        verify_unchanged(import_root, snapshot)
        intake.update({"status": "inputs_restored" if compatibility else "passed",
                       "downloads": resolver.downloads, "object_snapshot": snapshot})
        write_json(evidence_root / "intake.json", intake)
        return snapshot
    except Exception as error:
        intake.update({"status": "failed", "error_type": type(error).__name__, "error": str(error)})
        if resolver is not None:
            intake["downloads"] = resolver.downloads
        write_json(evidence_root / "intake.json", intake)
        raise
    finally:
        if resolver is not None:
            resolver.close()

def restore_accepted_imports(packet, cache_root, import_root, evidence_root):
    """Restore a pinned enabled global closure with no pending roots or conflicts."""
    packet, pins, raw, manifest = load_packet(packet, "accepted_imports.json", True)
    return _restore_products(packet, raw, manifest, cache_root, import_root, evidence_root)

def restore_compatibility_inputs(packet, cache_root, import_root, evidence_root):
    """Prepare exactly seven frozen inputs; never assert mixed-context acceptance."""
    packet, pins, raw, manifest = load_packet(packet, "compatibility_inputs.json", False)
    plan_raw = validate_compatibility(packet, pins, manifest)
    return _restore_products(packet, raw, manifest, cache_root, import_root, evidence_root, True, plan_raw)

