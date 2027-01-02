#!/usr/bin/env python3
"""Recover one complete failed diagnostic; this grants no native verification."""
from pathlib import Path, PurePosixPath
import argparse
import base64
import copy
import hashlib
import importlib.util
import io
import json
import os
import re
import signal
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

PACKAGE = Path(__file__).resolve().parent
COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
SELECTION_PIN = {"bytes":7465,"sha256":"6cb4b16c8d4c4f3d1dff52ff6b52f5521743132ad84be7d397bc0a3823956668","git_blob":"57b0402fc575fda3bdff00578f208fa95883ffa7"}
WORKFLOW_TEMPLATE = "name: Recover common04 complete diagnostics\non:\n  push:\n    branches: [organization/physical-reorganization-checkpoint-35]\n    paths:\n      - '.github/public-p196-common04-diagnostic/**'\n      - '.github/workflows/p196-common04-diagnostic.yml'\npermissions:\n  contents: read\n  actions: read\nconcurrency:\n  group: p196-common04-diagnostic-${{ github.ref }}\n  cancel-in-progress: false\njobs:\n  recover:\n    runs-on: ubuntu-24.04\n    timeout-minutes: 20\n    steps:\n      - name: Check out exact recovery controls\n        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n        with:\n          ref: ${{ github.sha }}\n          fetch-depth: 1\n          persist-credentials: false\n          sparse-checkout-cone-mode: false\n          sparse-checkout: |\n            /.github/public-p196-common04-diagnostic/\n            /.github/workflows/p196-common04-diagnostic.yml\n      - name: Test and recover the single selected diagnostic\n        env:\n          P196_RECOVERY_TOKEN: ${{ github.token }}\n          P196_RECOVERY_ROOT_SHA256: '__ROOT_SHA256__'\n        run: |\n          set -eu\n          printf '%s  %s\\n' '__DRIVER_SHA256__' '.github/public-p196-common04-diagnostic/recover_common04.py' | sha256sum --check --strict\n          printf '%s  %s\\n' \"$P196_RECOVERY_ROOT_SHA256\" '.github/public-p196-common04-diagnostic/ROOT.json' | sha256sum --check --strict\n          python3 -I -B .github/public-p196-common04-diagnostic/recover_common04.py --root-sha256 \"$P196_RECOVERY_ROOT_SHA256\" --out \"$RUNNER_TEMP/p196-common04-diagnostic\"\n      - name: Preserve complete recovery evidence on every outcome\n        if: always()\n        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02\n        with:\n          name: p196-common04-recovery-${{ github.run_id }}-${{ github.run_attempt }}\n          path: ${{ runner.temp }}/p196-common04-diagnostic\n          if-no-files-found: warn\n          include-hidden-files: true\n          compression-level: 6\n          overwrite: false\n          retention-days: 30\n"

def load_common():
    path = PACKAGE / "public_common.py"
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or path.is_symlink() or info.st_size != COMMON_PIN["bytes"]:
        raise ValueError("Exact ordinary shared utilities")
    raw = path.read_bytes()
    actual = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual != COMMON_PIN:
        raise ValueError("Exact literal shared utility bytes")
    spec = importlib.util.spec_from_file_location("common04_shared", path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value

C = load_common()
API = "https://api.github.com"
STATIC_NAMES = {"public_common.py","recover_common04.py","test_recover_common04.py","selection.json"}
ROOT_KEYS = {"schema","author","action","repository","branch","base","base_providers","controls",
             "selection","source_review","independent_review","expected_run_number","expected_attempt",
             "archive_grant","native_acceptance","source_changes","main_changes"}

def equal(a, b, message):
    def same(x, y):
        if type(x) is not type(y):
            return False
        if isinstance(x,dict):
            return set(x) == set(y) and all(same(x[k],y[k]) for k in x)
        if isinstance(x,(list,tuple)):
            return len(x) == len(y) and all(same(a,b) for a,b in zip(x,y))
        return x == y
    C.need(same(a,b),message)

def is_pin(value):
    return (type(value) is dict and set(value) == {"bytes","sha256","git_blob"}
            and type(value["bytes"]) is int and value["bytes"] >= 0
            and isinstance(value["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",value["sha256"])
            and isinstance(value["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",value["git_blob"]))

def read_json(path, cap=16777216):
    C.regular(path)
    C.need(path.stat().st_size <= cap, "Bounded ordinary JSON")
    raw = path.read_bytes()
    C.need(len(raw) <= cap, "Complete bounded JSON")
    return raw, C.strict(raw)

def render_workflow(root_sha256, driver_sha256):
    C.need(re.fullmatch(r"[0-9a-f]{64}",root_sha256) and re.fullmatch(r"[0-9a-f]{64}",driver_sha256),
           "Whole selected workflow pins")
    C.need(WORKFLOW_TEMPLATE.count("__ROOT_SHA256__") == 1
           and WORKFLOW_TEMPLATE.count("__DRIVER_SHA256__") == 1, "Exact workflow substitution domain")
    return WORKFLOW_TEMPLATE.replace("__ROOT_SHA256__",root_sha256).replace("__DRIVER_SHA256__",driver_sha256).encode()

def native_tree(entries):
    names = set()
    parts = []
    for row in entries:
        name = row["path"]
        C.need(type(name) is str and name and "/" not in name and "\\" not in name and "\0" not in name
               and name not in (".","..") and name not in names, "Unique immediate native name")
        names.add(name)
        C.need((row["type"],row["mode"]) in (("tree","040000"),("blob","100644"),("blob","100755")),
               "Ordinary native entry")
        C.need(re.fullmatch(r"[0-9a-f]{40}",row["sha"]), "Exact native object id")
        if row["type"] == "blob":
            C.need(type(row["size"]) is int and row["size"] >= 0, "Sized ordinary native leaf")
        key = name.encode() + (b"/" if row["type"] == "tree" else b"")
        body = row["mode"].lstrip("0").encode()+b" "+name.encode()+b"\0"+bytes.fromhex(row["sha"])
        parts.append((key,body))
    raw = b"".join(body for key,body in sorted(parts))
    return hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def checked_provider(value, expected):
    C.need(type(value) is dict and value.get("truncated") is False
           and type(value.get("tree")) is list and value.get("sha") == expected, "Complete selected provider")
    equal(native_tree(value["tree"]), expected, "Complete native provider identity")
    return value["tree"]

def validate_root(root, selection, environment):
    equal(set(root), ROOT_KEYS, "Exact external Root input fields")
    C.need(root["schema"] == "p196.common04.diagnostic-root.v1" and root["author"] == "Root"
           and root["action"] == "RECOVER_SELECTED_DIAGNOSTIC_EXACTLY_ONCE", "Genuine selected Root action")
    equal(root["repository"], selection["repository"], "Exact selected repository")
    equal(root["branch"], selection["branch"], "Exact selected recovery branch")
    equal(root["base"], selection["base"], "Exact checkpoint80 basis")
    equal(root["selection"], SELECTION_PIN, "Exact selected diagnostic contract")
    C.need(set(root["controls"]) == STATIC_NAMES and all(is_pin(p) for p in root["controls"].values()),
           "Complete four static control pins")
    equal(root["controls"]["public_common.py"], COMMON_PIN, "Literal common source")
    equal(root["controls"]["selection.json"], SELECTION_PIN, "Literal selection source")
    C.need(is_pin(root["source_review"]) and is_pin(root["independent_review"]), "Separately pinned source reviews")
    C.need(type(root["expected_run_number"]) is int and root["expected_run_number"] == 1
           and type(root["expected_attempt"]) is int and root["expected_attempt"] == 1,
           "Only the first recovery run and first attempt")
    equal(root["archive_grant"], {"artifact_id":selection["original"]["artifact"]["id"],
          "prior_original_requests":0,"maximum_original_requests":1,"maximum_signed_requests":1,
          "original_log_requests":0,"retries":0}, "Exclusive fresh diagnostic request budget")
    C.need(root["native_acceptance"] is False and root["source_changes"] == 0
           and type(root["source_changes"]) is int and root["main_changes"] == 0
           and type(root["main_changes"]) is int, "Diagnostic-only authority")
    required = {"GITHUB_REPOSITORY":selection["repository"],
                "GITHUB_REF":"refs/heads/"+selection["branch"],"GITHUB_EVENT_NAME":"push",
                "GITHUB_RUN_NUMBER":"1","GITHUB_RUN_ATTEMPT":"1","GITHUB_JOB":"recover",
                "GITHUB_WORKFLOW":"Recover common04 complete diagnostics"}
    for key,value in required.items():
        equal(environment.get(key), value, "Exact recovery environment "+key)
    C.need(re.fullmatch(r"[0-9a-f]{40}",environment.get("GITHUB_SHA",""))
           and re.fullmatch(r"[1-9][0-9]*",environment.get("GITHUB_RUN_ID","")), "Actual recovery head/run")
    equal(set(root["base_providers"]), {"",".github",".github/workflows"}, "Exact sparse native basis")
    before_root = checked_provider(root["base_providers"][""], root["base"]["tree"])
    before_github = checked_provider(root["base_providers"][".github"],selection["protected_github_tree"])
    before_workflows = checked_provider(root["base_providers"][".github/workflows"],selection["protected_workflows_tree"])
    equal(next(x["sha"] for x in before_root if x["path"] == ".github"),selection["protected_github_tree"],"Root GitHub child")
    equal(next(x["sha"] for x in before_github if x["path"] == "workflows"),selection["protected_workflows_tree"],"Workflow child")
    C.need(not any(x["path"] == selection["control_directory"].split("/")[-1] for x in before_github)
           and not any(x["path"] == selection["workflow"].split("/")[-1] for x in before_workflows),
           "Both new destinations absent in complete providers")
    return True

def proposed_tree(root, root_pin, selection):
    files = dict(root["controls"])
    files["ROOT.json"] = root_pin
    package_rows = [{"path":name,"mode":"100644","type":"blob","sha":p["git_blob"],"size":p["bytes"]}
                    for name,p in files.items()]
    package_sha = native_tree(package_rows)
    workflow = render_workflow(root_pin["sha256"],root["controls"]["recover_common04.py"]["sha256"])
    workflow_pin = C.pin(workflow)
    wf = copy.deepcopy(root["base_providers"][".github/workflows"]["tree"])
    wf.append({"path":selection["workflow"].split("/")[-1],"mode":"100644","type":"blob",
               "sha":workflow_pin["git_blob"],"size":workflow_pin["bytes"]})
    wf_sha = native_tree(wf)
    gh = copy.deepcopy(root["base_providers"][".github"]["tree"])
    for row in gh:
        if row["path"] == "workflows":
            row["sha"] = wf_sha
    gh.append({"path":selection["control_directory"].split("/")[-1],"mode":"040000","type":"tree","sha":package_sha})
    gh_sha = native_tree(gh)
    top = copy.deepcopy(root["base_providers"][""]["tree"])
    for row in top:
        if row["path"] == ".github":
            row["sha"] = gh_sha
    return {"tree":native_tree(top),"files":root["base"]["files"]+6,"new_files":6,
            "workflow":workflow_pin,"package_tree":package_sha,"github_tree":gh_sha,"workflows_tree":wf_sha}

def validate_run(value, selection):
    want = selection["original"]
    for key,expected in {"id":want["run"],"run_number":want["run_number"],"run_attempt":want["attempt"],
                        "head_sha":want["head"],"head_branch":want["branch"],"path":want["workflow"],
                        "workflow_id":want["workflow_id"],"status":"completed","conclusion":"failure"}.items():
        C.need(type(value.get(key)) is type(expected) and value[key] == expected, "Exact failed run field "+key)
    equal(value.get("repository",{}).get("full_name"), selection["repository"], "Run repository")
    equal(value.get("head_commit",{}).get("id"), want["head"], "Run head commit")
    equal(value.get("head_commit",{}).get("tree_id"), want["tree"], "Run native head tree")
    return True

def validate_job(value, selection):
    want = selection["original"]
    for key,expected in {"id":want["job"],"run_id":want["run"],"run_attempt":want["attempt"],
                        "head_sha":want["head"],"head_branch":want["branch"],"name":want["job_name"],
                        "status":"completed","conclusion":"failure"}.items():
        C.need(type(value.get(key)) is type(expected) and value[key] == expected, "Exact failed job field "+key)
    equal(value.get("run_url"),API+"/repos/"+selection["repository"]+"/actions/runs/"+str(want["run"]),"Exact job run URL")
    C.need(type(value.get("steps")) is list, "Complete job steps")
    projected = [{key:row[key] for key in ("name","number","status","conclusion")} for row in value["steps"]]
    equal(projected, want["expected_steps"], "Complete original job step domain")
    return True

def validate_artifact(value, selection):
    want,run = selection["original"]["artifact"],selection["original"]
    for key,expected in {"id":want["id"],"name":want["name"],"size_in_bytes":want["bytes"],
                        "digest":"sha256:"+want["sha256"],"expired":False}.items():
        C.need(type(value.get(key)) is type(expected) and value[key] == expected, "Exact diagnostic artifact field "+key)
    workflow = value.get("workflow_run")
    C.need(type(workflow) is dict and type(workflow.get("id")) is int, "Complete artifact original-run binding")
    equal(workflow["id"],run["run"],"Artifact original run")
    equal(workflow.get("head_sha"),run["head"],"Artifact original head")
    equal(workflow.get("head_branch"),run["branch"],"Artifact original branch")
    equal(value.get("archive_download_url"),API+"/repos/"+selection["repository"]+"/actions/artifacts/"+str(want["id"])+"/zip",
          "Only exact diagnostic archive route")
    return True

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def signed_destination(url):
    C.need(type(url) is str and len(url) <= 8192, "Bounded signed destination")
    value = urllib.parse.urlsplit(url)
    host = (value.hostname or "").lower()
    C.need(value.scheme == "https" and value.username is None and value.password is None
           and value.port in (None,443) and not value.fragment and value.path.startswith("/"),
           "Ordinary HTTPS signed destination")
    C.need(host.endswith(".blob.core.windows.net") or host.endswith(".actions.githubusercontent.com"),
           "Exact bounded artifact storage host families")
    return host

def stream_response(response, path, limit, expected_size=None):
    C.need(response.headers.get("Content-Encoding") in (None,"identity"), "No transformed transport bytes")
    length = response.headers.get("Content-Length")
    if length is not None:
        C.need(re.fullmatch(r"[0-9]+",length) and int(length) <= limit, "Bounded transport declaration")
        if expected_size is not None:
            C.need(int(length) == expected_size, "Exact archive transport declaration")
    count = 0
    with path.open("xb") as target:
        while True:
            block = response.read(min(65536,limit-count+1))
            if not block:
                break
            count += len(block)
            C.need(count <= limit, "Running transport byte bound")
            target.write(block)
        target.flush()
        os.fsync(target.fileno())
    if length is not None:
        C.need(count == int(length), "Complete declared transport")
    if expected_size is not None:
        C.need(count == expected_size, "Complete exact archive bytes")
    return C.file_pin(path,limit)

class Acquisition:
    def __init__(self, directory, selection, token, opener=None):
        self.directory = Path(directory)
        self.selection = copy.deepcopy(selection)
        self.token = token
        self.opener = opener or urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect()).open
        self.state = {"schema":"p196.common04.acquisition.v1","original_run":selection["original"]["run"],
                      "original_job":selection["original"]["job"],"artifact":selection["original"]["artifact"]["id"],
                      "metadata":{},"original_archive_requests":0,"signed_requests":0,"original_log_requests":0,
                      "retries":0,"events":[],"status":"READY","archive":None}
        self.journal = self.directory/"acquisition.json"
        C.atomic(self.journal,self.state,initial=True)

    def save(self):
        C.atomic(self.journal,self.state)

    def event(self, name, detail):
        self.state["events"].append({"index":len(self.state["events"]),"event":name,"detail":detail,"time":C.now()})
        self.save()
        emit_line("P196_COMMON04_NETWORK_EVENT "+json.dumps({"event":name,"detail":detail,
              "journal":C.file_pin(self.journal)},sort_keys=True,separators=(",",":")))

    def open_once(self, request):
        try:
            response = self.opener(request,timeout=self.selection["bounds"]["socket_seconds"])
        except urllib.error.HTTPError as error:
            response = error
        except (urllib.error.URLError, OSError, TimeoutError):
            raise ValueError("One selected transport operation failed; no automatic retry") from None
        return response

    def api_request(self, route):
        C.need(route.startswith("/repos/"+self.selection["repository"]+"/actions/"), "Exact API repository prefix")
        return urllib.request.Request(API+route,headers={"Authorization":"Bearer "+self.token,
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
            "Accept-Encoding":"identity","User-Agent":"p196-common04-diagnostic-recovery"})

    def metadata(self, role):
        original = self.selection["original"]
        routes = {"run":"/repos/"+self.selection["repository"]+"/actions/runs/"+str(original["run"]),
                  "job":"/repos/"+self.selection["repository"]+"/actions/jobs/"+str(original["job"]),
                  "artifact":"/repos/"+self.selection["repository"]+"/actions/artifacts/"+str(original["artifact"]["id"])}
        C.need(role in routes and role not in self.state["metadata"] and len(self.state["metadata"]) < 3,
               "Only three exact once-only metadata routes")
        self.state["metadata"][role] = {"route":routes[role],"status":"INTENT"}
        self.event("METADATA_INTENT",{"role":role,"route":routes[role]})
        try:
            with self.open_once(self.api_request(routes[role])) as response:
                C.need(response.code == 200, "Exact metadata HTTP200")
                identity = stream_response(response,self.directory/(role+"-metadata.json"),
                                           self.selection["bounds"]["metadata_bytes"])
            value = C.strict((self.directory/(role+"-metadata.json")).read_bytes())
            {"run":validate_run,"job":validate_job,"artifact":validate_artifact}[role](value,self.selection)
            self.state["metadata"][role].update(status="COMPLETE_VALIDATED",identity=identity)
            self.event("METADATA_COMPLETE",{"role":role,"identity":identity})
            return value
        except BaseException as error:
            self.state["metadata"][role]["status"] = "FAILED_OR_UNCERTAIN"
            self.state["status"] = "FAILED_OR_UNCERTAIN"
            self.event("METADATA_FAILED",{"role":role,"type":type(error).__name__})
            raise

    def archive(self):
        original = self.selection["original"]
        want = original["artifact"]
        C.need(set(self.state["metadata"]) == {"run","job","artifact"}
               and all(x["status"] == "COMPLETE_VALIDATED" for x in self.state["metadata"].values()),
               "All exact original metadata precede the one archive request")
        C.need(self.state["original_archive_requests"] == 0 and self.state["signed_requests"] == 0,
               "No retry or reopening of an original archive")
        route = "/repos/"+self.selection["repository"]+"/actions/artifacts/"+str(want["id"])+"/zip"
        self.state["original_archive_requests"] = 1
        self.state["status"] = "ORIGINAL_REQUEST_IN_FLIGHT"
        self.event("ORIGINAL_ARCHIVE_INTENT",{"artifact":want["id"],"route":route})
        target = self.directory/"artifact.zip"
        try:
            with self.open_once(self.api_request(route)) as response:
                if response.code == 200:
                    identity = stream_response(response,target,want["bytes"],want["bytes"])
                else:
                    C.need(response.code == 302, "Exactly one API redirect or direct response")
                    location = response.headers.get("Location")
                    host = signed_destination(location)
                    self.state["signed_requests"] = 1
                    self.event("SIGNED_DOWNLOAD_INTENT",{"artifact":want["id"],"host":host})
                    request = urllib.request.Request(location,headers={"Accept-Encoding":"identity",
                                                "User-Agent":"p196-common04-diagnostic-recovery"})
                    with self.open_once(request) as signed:
                        C.need(signed.code == 200, "Single signed download returns HTTP200")
                        identity = stream_response(signed,target,want["bytes"],want["bytes"])
            C.need(identity["bytes"] == want["bytes"] and identity["sha256"] == want["sha256"],
                   "Exact complete selected original ZIP digest")
            self.state["archive"] = identity
            self.state["status"] = "ORIGINAL_ARCHIVE_CLOSED"
            self.event("ORIGINAL_ARCHIVE_COMPLETE",{"artifact":want["id"],"identity":identity})
            return target
        except BaseException as error:
            self.state["status"] = "FAILED_OR_UNCERTAIN"
            self.event("ORIGINAL_ARCHIVE_FAILED",{"artifact":want["id"],"type":type(error).__name__,
                                                "retry_authorized":False})
            raise
        finally:
            self.token = ""

def safe_member(info, limit):
    name = info.filename
    C.need(type(name) is str and name and len(name.encode()) <= 4096
           and not name.startswith("/") and "\\" not in name and "\0" not in name and ":" not in name,
           "Normalized archive member")
    parts = name.rstrip("/").split("/")
    C.need(all(x and x not in (".","..") for x in parts), "No parent or empty archive component")
    C.need(name == "/".join(parts)+("/" if info.is_dir() else ""), "Exact normalized member spelling")
    C.need(info.flag_bits & 1 == 0 and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
           "Unencrypted supported archive member")
    mode = (info.external_attr >> 16) & 0xffff
    kind = stat.S_IFMT(mode)
    C.need(kind in ((0,stat.S_IFDIR) if info.is_dir() else (0,stat.S_IFREG)), "No links or special archive members")
    C.need(type(info.file_size) is int and 0 <= info.file_size <= limit, "Exact bounded expanded member")
    if info.is_dir():
        C.need(info.file_size == 0, "Empty ordinary directory member")
    return name

def inspect_archive(path, directory, selection):
    want = selection["original"]["artifact"]
    bounds = selection["bounds"]
    before = C.file_pin(path,want["bytes"])
    C.need(before["bytes"] == want["bytes"] and before["sha256"] == want["sha256"], "Selected whole archive before reading")
    required = set(selection["selected_original_members"]) | set(selection["additional_complete_records"])
    C.need(len(required) == len(selection["selected_original_members"]) + len(selection["additional_complete_records"]),
           "Unique selected diagnostic records")
    rows, seen, regular, selected = [], set(), set(), {}
    total = 0
    with zipfile.ZipFile(path) as archive:
        members = archive.infolist()
        C.need(0 < len(members) <= bounds["archive_members"], "Complete bounded ZIP central directory")
        for info in members:
            name = safe_member(info,bounds["member_bytes"])
            logical = name.rstrip("/")
            C.need(logical not in seen, "No duplicate or directory/file collision")
            seen.add(logical)
            C.need(name.startswith("p196-public-evidence/") or name in
                   ("p196-public-evidence/","p196-public-runtime/","p196-public-runtime/diagnostic-census.json","clean-delivery.json"),
                   "Exact diagnostic upload roots")
            total += info.file_size
            C.need(total <= bounds["expanded_bytes"], "Running complete expanded archive bound")
            if not info.is_dir():
                regular.add(logical)
                C.need(len(regular) <= bounds["regular_files"], "Complete original file count")
            if name in required:
                C.need(not info.is_dir() and info.file_size <= bounds["selected_member_bytes"], "Bounded selected complete record")
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0")
            chunks, amount = [], 0
            with archive.open(info) as stream:
                while True:
                    block = stream.read(1048576)
                    if not block:
                        break
                    amount += len(block)
                    C.need(amount <= info.file_size and amount <= bounds["member_bytes"], "Running declared member bound")
                    sha.update(block); git.update(block)
                    if name in required:
                        C.need(amount <= bounds["selected_member_bytes"], "Running selected-member bound")
                        chunks.append(block)
            C.need(amount == info.file_size, "Complete member size and CRC read")
            identity = {"bytes":amount,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            row = {"path":name,"directory":info.is_dir(),"identity":identity,
                   "crc32":info.CRC,"compressed_bytes":info.compress_size,"external_attr":info.external_attr,
                   "compression_method":info.compress_type}
            rows.append(row)
            if name in required:
                body = b"".join(chunks)
                equal(C.pin(body),identity,"Whole selected body equals streamed identity")
                selected[name] = body
        C.need(len(regular) == want["files"] == bounds["regular_files"], "Exactly all original diagnostic files")
        for name in seen:
            for parent in PurePosixPath(name).parents:
                C.need(str(parent) not in regular, "No file used as an archive directory")
    equal(set(selected),required,"Every selected original diagnostic record present")
    equal(C.file_pin(path,want["bytes"]),before,"Archive unchanged across complete CRC scan")
    for name,pin in selection["selected_original_members"].items():
        equal(C.pin(selected[name]),pin,"Exact selected original member "+name)
    census = {"schema":"p196.common04.complete-original-diagnostic-census.v1",
              "archive":before,"members":rows,"files":len(regular),"entries":len(rows),"expanded_bytes":total,
              "all_member_CRCs_read":True,"all_members_read_to_EOF":True}
    return census,selected

def validate_selected(selected, selection):
    phase = selection["expected_phase"]
    prefix = "p196-public-evidence/"+phase["path"]+"/"
    receipt = C.strict(selected[prefix+"receipt.json"])
    for key in ("returncode","complete_streams","overflow","duration_seconds","wall_seconds","cpu_seconds","address_space_bytes"):
        C.need(type(receipt.get(key)) is type(phase[key]) and receipt[key] == phase[key], "Literal failed phase "+key)
    C.need(receipt.get("status") == "FAILED" and receipt.get("interrupted_signal") is None
           and receipt.get("cleanup") == {"killed":[],"remaining":{}}, "Complete bounded failed command")
    C.need(type(receipt.get("argv")) is list and len(receipt["argv"]) == phase["argv_count"]
           and receipt["argv"][:2] == ["lake","build"], "Exact whole failed lake invocation")
    for name in ("stdout","stderr"):
        row = receipt["streams"][name]
        C.need(row["path"] == name+".log", "Literal original stream path")
        equal({key:row[key] for key in ("bytes","sha256","git_blob")},C.pin(selected[prefix+name+".log"]),
              "Complete original stream/receipt equality")
    execution = C.strict(selected["p196-public-evidence/execution.json"])
    C.need(execution.get("schema") == "p196.clean7768.execution.v1"
           and execution.get("status") == "FAILED_OR_INCOMPLETE"
           and execution.get("clean_mode") == "CLEAN_ALL_CURRENT_MODULES", "Original failure remains failed")
    equal(execution.get("snapshot"),{key:selection["source"][key] for key in ("commit","tree","lean_tree")},
          "Exact original canonical source")
    for name in selection["additional_complete_records"]:
        C.need(type(C.strict(selected[name])) is dict, "Retained complete original JSON "+name)
    return {"receipt":C.pin(selected[prefix+"receipt.json"]),"stdout":C.pin(selected[prefix+"stdout.log"]),
            "stderr":C.pin(selected[prefix+"stderr.log"]),"execution":C.pin(selected["p196-public-evidence/execution.json"]),
            "status":"FAILED_OR_INCOMPLETE","complete_stdout_retained_for_cause_review":True,
            "native_acceptance":False,"source_repair_selected":False}

LOG_EMITTED = 0
LOG_LIMIT = 16777216

def emit_line(line):
    global LOG_EMITTED
    raw = (line+"\n").encode("utf-8")
    C.need(LOG_EMITTED+len(raw) <= LOG_LIMIT, "Strict complete 16MiB recovery log envelope")
    sys.stdout.buffer.write(raw)
    sys.stdout.buffer.flush()
    LOG_EMITTED += len(raw)

def framed_delivery(files, limit=16777216, chunk=12288):
    C.need(type(limit) is int and 0 < limit <= 16777216 and chunk == 12288, "Exact complete framing bounds")
    names = set()
    manifest = []
    for name,body in files:
        C.need(type(name) is str and name and name not in names and not name.startswith("/")
               and all(x not in ("",".","..") for x in name.split("/")) and "\\" not in name,
               "Unique relative delivery role")
        C.need(type(body) is bytes, "Exact binary delivery body")
        names.add(name)
        manifest.append({"path":name,"identity":C.pin(body),"parts":max(1,(len(body)+chunk-1)//chunk),"encoding":"base64"})
    manifest_raw = C.encoded(manifest)
    lines = ["P196_COMMON04_RECOVERY_BEGIN "+json.dumps({"schema":"p196.common04.complete-framing.v1",
             "files":manifest,"manifest":C.pin(manifest_raw)},sort_keys=True,separators=(",",":"))]
    count = 0
    for (name,body),row in zip(files,manifest):
        for index in range(row["parts"]):
            piece = body[index*chunk:(index+1)*chunk]
            value = {"path":name,"index":index,"bytes":len(piece),"sha256":hashlib.sha256(piece).hexdigest(),
                     "data":base64.b64encode(piece).decode("ascii")}
            lines.append("P196_COMMON04_RECOVERY_PART "+json.dumps(value,sort_keys=True,separators=(",",":")))
            count += 1
    prefix = "".join(line+"\n" for line in lines).encode()
    lines.append("P196_COMMON04_RECOVERY_END "+json.dumps({"schema":"p196.common04.complete-framing-end.v1",
        "files":len(manifest),"parts":count,"body_bytes":sum(len(raw) for name,raw in files),
        "manifest":C.pin(manifest_raw),"preceding_frames":C.pin(prefix)},sort_keys=True,separators=(",",":")))
    raw = "".join(line+"\n" for line in lines).encode()
    C.need(len(raw) <= limit, "Whole complete framing fits before any body frame is emitted")
    return lines,{"files":len(manifest),"parts":count,"frame_bytes":len(raw),"body_bytes":sum(len(x[1]) for x in files),
                  "manifest":C.pin(manifest_raw)}

def control_observation(root, root_pin, selection):
    equal({p.name for p in PACKAGE.iterdir()},STATIC_NAMES|{"ROOT.json"}, "Exact five-file recovery package")
    for name,expected in root["controls"].items():
        C.match(PACKAGE/name,expected,16777216)
    C.match(PACKAGE/"ROOT.json",root_pin,1048576)
    workflow = PACKAGE.parent / "workflows" / selection["workflow"].split("/")[-1]
    expected = render_workflow(root_pin["sha256"],root["controls"]["recover_common04.py"]["sha256"])
    C.match(workflow,C.pin(expected),65536)
    return {"controls":copy.deepcopy(root["controls"]),"ROOT.json":root_pin,"workflow":C.pin(expected)}

def repository_root():
    return PACKAGE.parent.parent

def git_observation(directory, name, root, root_pin, selection, environment, clean_env):
    repo = repository_root()
    git_dir = directory / ("git-"+name)
    git_dir.mkdir(mode=0o700)
    command = ["git","--no-replace-objects","-C",str(repo)]
    observations = {}
    for label,args in (("commit",["cat-file","-p","HEAD"]),("status",["status","--porcelain=v1","--untracked-files=all"])):
        phase = C.run(command+args,repo,clean_env,git_dir/label,20,log_cap=65536,cpu=20)
        C.successful(phase)
        observations[label] = (git_dir/label/"stdout.log").read_bytes()
        C.need((git_dir/label/"stderr.log").read_bytes() == b"", "No Git observation stderr")
    commit = observations["commit"]
    git_sha = hashlib.sha1(b"commit "+str(len(commit)).encode()+b"\0"+commit).hexdigest()
    equal(git_sha,environment["GITHUB_SHA"],"Actual immutable CI commit")
    headers = commit.split(b"\n\n",1)[0].decode("utf-8").splitlines()
    trees = [x[5:] for x in headers if x.startswith("tree ")]
    parents = [x[7:] for x in headers if x.startswith("parent ")]
    target = proposed_tree(root,root_pin,selection)
    equal(trees,[target["tree"]],"Exact six-addition complete CI tree")
    equal(parents,[root["base"]["commit"]],"Exact sole checkpoint80 parent")
    equal(observations["status"],b"","CI working tree unchanged")
    return {"commit":git_sha,"tree":target["tree"],"parents":parents,"working_tree_clean":True,
            "files":target["files"],"complete_old_subtrees_literal":True,"six_additions_only":True,
            "whole_commit":C.pin(commit)}

def run_cases(directory, root, selection, clean_env):
    report_path = directory/"case-report.json"
    phase = C.run([sys.executable,"-I","-B",str(PACKAGE/"test_recover_common04.py"),
                   "--out",str(report_path)],PACKAGE,clean_env,directory/"cases",
                  selection["bounds"]["case_wall_seconds"],log_cap=2097152,cpu=120)
    C.successful(phase)
    report = C.strict(report_path.read_bytes())
    equal(report.get("methods"),selection["standalone_case_methods"],"Exact complete fourteen-case domain")
    C.need(report.get("status") == "PASSED" and type(report.get("ran")) is int
           and report["ran"] == 14 and report.get("expected") == 14
           and report.get("failures") == [] and report.get("errors") == []
           and report.get("skipped") == [] and report.get("expectedFailures") == []
           and report.get("unexpectedSuccesses") == [],"All real offline refusal cases pass before acquisition")
    return {"report":C.file_pin(report_path),"phase":phase}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root-sha256",required=True)
    parser.add_argument("--out",required=True)
    args = parser.parse_args()
    directory = None
    acquisition = None
    token = os.environ.pop("P196_RECOVERY_TOKEN","")
    result = {"schema":"p196.common04.diagnostic-recovery-result.v1","status":"FAILED_OR_INCOMPLETE",
              "native_acceptance":False,"source_changes":0,"main_changes":0,"original_log_requests":0}
    def deadline(signum, frame):
        raise TimeoutError("Bounded diagnostic recovery interrupted")
    for sig in (signal.SIGALRM,signal.SIGTERM,signal.SIGINT,signal.SIGHUP):
        signal.signal(sig,deadline)
    signal.alarm(780)
    C.limits(cpu=780,address=8589934592)()
    C.enable_reaping()
    allowed = os.sched_getaffinity(0)
    C.need(bool(allowed), "Available CPU affinity")
    os.sched_setaffinity(0,{min(allowed)})
    environment = {key:os.environ.get(key,"") for key in
        ("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_EVENT_NAME","GITHUB_RUN_NUMBER","GITHUB_RUN_ATTEMPT",
         "GITHUB_JOB","GITHUB_WORKFLOW","GITHUB_SHA","GITHUB_RUN_ID")}
    try:
        C.need(re.fullmatch(r"[0-9a-f]{64}",args.root_sha256), "Independent genuine Root pin")
        temp = Path(os.environ["RUNNER_TEMP"]).resolve()
        candidate = Path(args.out)
        C.need(candidate == temp/"p196-common04-diagnostic" and not candidate.exists()
               and not candidate.is_symlink(), "Fresh owned diagnostic directory")
        candidate.mkdir(mode=0o700)
        directory = candidate
        raw,selection = read_json(PACKAGE/"selection.json",65536)
        equal(C.pin(raw),SELECTION_PIN,"Exact immutable diagnostic selection")
        root_raw,root = read_json(PACKAGE/"ROOT.json",1048576)
        root_pin = C.pin(root_raw)
        equal(root_pin["sha256"],args.root_sha256,"Genuine Root bytes selected by workflow")
        validate_root(root,selection,environment)
        before = control_observation(root,root_pin,selection)
        C.atomic(directory/"controls-before.json",before,initial=True)
        (directory/"ROOT.json").write_bytes(root_raw)
        (directory/"selection.json").write_bytes(raw)
        clean_env = C.clean_environment(temp,temp,os.environ["PATH"])
        git_before = git_observation(directory,"before",root,root_pin,selection,environment,clean_env)
        cases = run_cases(directory,root,selection,clean_env)
        equal(control_observation(root,root_pin,selection),before,"Controls unchanged after offline cases")
        C.need(bool(token) and len(token) <= 8192 and not any(c in token for c in "\r\n\0"), "Ephemeral read token")
        acquisition = Acquisition(directory,selection,token)
        token = ""
        for role in ("run","job","artifact"):
            acquisition.metadata(role)
        archive_path = acquisition.archive()
        census,selected = inspect_archive(archive_path,directory,selection)
        proof = validate_selected(selected,selection)
        selected_dir = directory/"selected"
        selected_dir.mkdir(mode=0o700)
        selected_rows = []
        for index,name in enumerate(sorted(selection["selected_original_members"])):
            target = selected_dir/("%02d.bin"%index)
            with target.open("xb") as stream:
                stream.write(selected[name]);stream.flush();os.fsync(stream.fileno())
            selected_rows.append({"original_path":name,"delivery_path":str(target.relative_to(directory)),
                                  "identity":C.file_pin(target,selection["bounds"]["selected_member_bytes"])})
        custody = {"schema":"p196.common04.complete-diagnostic-custody.v1","original":selection["original"],
                   "original_source":selection["source"],"recovery_environment":environment,"Root_input":root_pin,
                   "archive":census["archive"],"complete_census":census,"selected_members":selected_rows,
                   "additional_original_records_retained_in_complete_zip":[{"path":name,"identity":C.pin(selected[name])}
                       for name in selection["additional_complete_records"]],
                   "complete_failure_proof":proof,"acquisition":copy.deepcopy(acquisition.state),
                   "native_acceptance":False,"source_repair_selected":False,"all_original_failures_preserved":True}
        C.atomic(directory/"CUSTODY.json",custody,initial=True)
        after = control_observation(root,root_pin,selection)
        equal(after,before,"Whole recovery controls unchanged")
        C.atomic(directory/"controls-after.json",after,initial=True)
        git_after = git_observation(directory,"after",root,root_pin,selection,environment,clean_env)
        equal(git_after,git_before,"CI/source unchanged before and after recovery")
        C.need(acquisition.state["original_archive_requests"] == 1
               and acquisition.state["signed_requests"] in (0,1)
               and acquisition.state["status"] == "ORIGINAL_ARCHIVE_CLOSED"
               and acquisition.state["original_log_requests"] == 0, "Exact once-only final custody")
        result.update(status="RECOVERED_COMPLETE_DIAGNOSTICS_ONLY",Root_input=root_pin,
                      recovery_environment=environment,selected_source=selection["source"],
                      selection=SELECTION_PIN,custody=C.file_pin(directory/"CUSTODY.json"),
                      archive=census["archive"],selected_original_members=selected_rows,
                      original_metadata={name:row["identity"] for name,row in acquisition.state["metadata"].items()},
                      request_counts={"original_archive":1,"signed":acquisition.state["signed_requests"],"original_logs":0,"retries":0},
                      cases=cases,ci_before=git_before,ci_after=git_after,
                      compiler_failure=proof,complete_original_files=census["files"])
    except BaseException as error:
        result["error"] = {"type":type(error).__name__,"message":str(error) if not isinstance(error,(urllib.error.URLError,urllib.error.HTTPError)) else "Bounded selected transport failure"}
        if acquisition is not None:
            result["acquisition"] = copy.deepcopy(acquisition.state)
    finally:
        token = ""
        if acquisition is not None:
            acquisition.token = ""
        cleanup = C.cleanup_owned()
        result["cleanup"] = cleanup
        if cleanup["killed"] or cleanup["remaining"]:
            result["status"] = "FAILED_OR_INCOMPLETE"
        signal.alarm(0)
    if directory is None:
        emit_line("P196_COMMON04_RECOVERY_REFUSED "+json.dumps(result,sort_keys=True,separators=(",",":")))
        return 1
    C.atomic(directory/"RESULT.json",result,initial=True)
    files = []
    for path in sorted(directory.rglob("*")):
        if path.is_dir():
            C.need(not path.is_symlink(),"No delivery directory symlink")
            continue
        C.regular(path)
        C.need(path.stat().st_size <= 16777216, "Bounded complete delivered file")
        before_pin = C.file_pin(path,16777216)
        raw = path.read_bytes()
        equal(C.pin(raw),before_pin,"Whole delivery body unchanged while reading")
        equal(C.file_pin(path,16777216),before_pin,"Whole delivery file unchanged after reading")
        files.append((str(path.relative_to(directory)),raw))
    lines,summary = framed_delivery(files,LOG_LIMIT-LOG_EMITTED)
    terminal = "P196_COMMON04_RECOVERY_TERMINAL "+json.dumps({"result":C.file_pin(directory/"RESULT.json"),
               "status":result["status"],"framing":summary,"native_acceptance":False},sort_keys=True,separators=(",",":"))
    C.need(LOG_EMITTED+sum(len((line+"\n").encode()) for line in lines)+len((terminal+"\n").encode()) <= LOG_LIMIT,
           "The complete body framing and terminal both fit before emission")
    for line in lines:
        emit_line(line)
    emit_line(terminal)
    return 0 if result["status"] == "RECOVERED_COMPLETE_DIAGNOSTICS_ONLY" else 1

if __name__ == "__main__":
    raise SystemExit(main())
