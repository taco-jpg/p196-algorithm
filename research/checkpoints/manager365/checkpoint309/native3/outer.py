#!/usr/bin/env python3
"""Original7 first-return: one explicitly bound native task, immutable inputs."""
import time
START = P196_CAPTURED_START
START_WALL = P196_CAPTURED_WALL
import base64, ctypes, datetime, hashlib, io, json, math, os, re, resource
from pathlib import Path, PurePosixPath
import selectors, signal, stat, subprocess, sys, tarfile
import urllib.error, urllib.parse, urllib.request, zlib
CONFIG = json.loads(r"""{"binding_comment":8245182641,"nonce":"manager365-original7-prefix-native3-421debit","frozen":{"driver":{"bytes":91616,"sha256":"4d4ee197e502b20b529ddfddf80e02283d4b2b042c38f6d5fc5a3fd84e03d316","git_blob":"7307c388533c5718c19945408d6e744f8ee0bd41"},"input":{"bytes":1883410,"sha256":"21b6f2f30541ddc5eb533c8a70a88164effd6fa54eae80e9ebfdab940665ce3d","git_blob":"45f0f40bcb3b16bc8bcdc9ecec9a398237b0459d"},"materializer":{"bytes":42979,"sha256":"323814cb09e3f877a0f263eeef4c57d8676670aa982124d581334f1d60912ceb","git_blob":"78de1e0667b380f44bad99de1d8c727d6add5cad"},"standard_manifest":{"bytes":298950,"sha256":"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","git_blob":"126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"},"plans":{"O7_ACQ_RESOURCES.json":{"bytes":449517,"sha256":"350848fe85b2b9185ebfd9ae968559152956dd071cd7cca6681a014be83b8d7c","git_blob":"39b44ccb3d3a0ab92146b93bc117786abf4a7a76"},"O7_ACQ_CONTAINERS.json":{"bytes":162046,"sha256":"52b6fff247cb99f33c2371252cb6ab2cb9116edd8c74400d98c2cc4dfdd1975c","git_blob":"e006d424f628ca5816c721e62db00d43a4dc020b"},"O7_ACQ_RECIPES.json":{"bytes":792873,"sha256":"5a5577bf6f46846690da0400bad10fbb33883cd9834f410a16405a75ee13e88a","git_blob":"7199502c55d6c563821269706305835d1c963fe2"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":560125,"sha256":"40f0c94fbc9ad64b52d2f356ecf8f6576005db3f229db749b6982d5df7b20f3e","git_blob":"cdda45f55136890a60105e605b2401f396a4b0b0"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}},"inline_capture":{"bytes":25797,"sha256":"41e7295c61253546639833197453f786141d707c52665cb760beb106cc4a3ef9","git_blob":"1e67a5affec3a2f42d6fe9c72442abb8396d6459"}},"official_release":{"bytes":343842845,"sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"},"release_url":"https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst","runtime_files":[{"role":"lean_runtime","path":"bin/lean","identity":{"bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d"},"permissions":493},{"role":"lean_runtime","path":"lib/lean/libleanshared.so","identity":{"bytes":153918616,"sha256":"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d","git_blob":"87db9c4cfbbb0066ea995b6143156d6e6254ad23"},"permissions":420},{"role":"lean_runtime","path":"lib/lean/libleanshared_1.so","identity":{"bytes":6120,"sha256":"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098","git_blob":"0cfdce3a78003e57b671ecef7c7b8a86b32021bf"},"permissions":420},{"role":"lean_runtime","path":"lib/lean/libInit_shared.so","identity":{"bytes":6120,"sha256":"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098","git_blob":"0cfdce3a78003e57b671ecef7c7b8a86b32021bf"},"permissions":420}],"checker_source_archive":{"bytes":13846,"sha256":"232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85","git_blob":"4be953fad4e97b82885dedcea98ff72d7a9c1d88"},"checker_source_url":"https://codeload.github.com/leanprover/lean4checker/tar.gz/e11f65c651edd58d68ba260015d2bfde5102cd7f","checker_source_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","standard_manifest":{"bytes":298950,"sha256":"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","git_blob":"126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"},"continuation":{"attempt":3,"prior_native_attempts":2,"prior_debit_seconds":421,"entry_cap_seconds":179,"recovery_reserve_seconds":0,"task_cap_seconds":600,"new_gates":39,"inherited_gates":6,"prefix_admission":{"bytes":23047,"sha256":"010e76814ee1cd75686daf2d2a10a65a12176eb4cd4cd924948eed5e28ed331c","git_blob":"5f70d68b8a37a92b0089a8db12a7d9a55d2e05b0"},"source3_peer":"241d4d55b781cb377c85b302df84165870a780c7","source6_peer":"b0f9a65b7dd4ba417b6d39e6d60ca011cdd49505"},"prefix_admission":{"bytes":23047,"sha256":"010e76814ee1cd75686daf2d2a10a65a12176eb4cd4cd924948eed5e28ed331c","git_blob":"5f70d68b8a37a92b0089a8db12a7d9a55d2e05b0"},"accounting":{"bytes":864,"sha256":"8bc74a4aae7b3da2aa79534847a52619e77330f562f542d293ae67d8d1792f56","git_blob":"5ce2dfa719ea00187d420b314db11206d792ed6f"},"checker_output_identity":{"bytes":154840392,"sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","git_blob":"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"},"checker_binary_custody":{"original_run":52920935511,"archive_id":18311462481,"archive_bytes":173255331,"archive_sha256":"a3e0befb5c068799327de29bec9df424861ad4a9300082d5d5b35e445fb03a03","member":"checker/.lake/build/bin/lean4checker","runtime_record":"456ccd1f8677cf530cb18593e7cd0515417bd371","recovery_index":"5973eba4702449b11ac02125afd8a665797596de","classification":"ORIGINAL_ARCHIVE_ONLY_EXACT_BINARY_EQUALITY_REQUIRED","new_duplicate_binary_upload":false},"prior_bindings":{"P196_ORIGINAL7_RUN_BINDING":{"schema":"p196.original7.owner-run-binding.v1","status":"AUTHORIZED_ONE_FRESH_RUN","task":"p196-manager365-original7-first-return-native","repository":"taco-jpg/p196-algorithm","run_id":52911953997,"run_attempt":1,"head_sha":"d89b41dd3d9cc0ccc3b4a85ec1b964eb587b3b72","workflow_id":475282895,"workflow_path":".github/workflows/p196-original7-first-return-native.yml","workflow_identity":{"bytes":49451,"sha256":"ed762af2ea475d36f7b2633c6e74f31541af0c611852d80b0b749f13248aeb61","git_blob":"61155f6fe17c8ac542b191fa673a9843c47fe658"},"trigger_identity":{"bytes":3075,"sha256":"f06e30744d80ffb379e7afbf589a2e8e5722172691a4a19bd6a961dc04c9a984","git_blob":"34731fa024edc0e6d01d327728b9652d9d8e9b46"},"nonce":"manager365-original7-c494518f67fd5a92-attempt1","frozen":{"driver":{"bytes":76062,"sha256":"0d699b15d8422acd8fc7a32c2e04884375b5a40773483ce5e17875851e1b864a","git_blob":"711f41cf9d9b89fa5ee927ad4fe5090808e2c4cc"},"input":{"bytes":1501968,"sha256":"61f6d1a4f7875b64b4e5bc1e0a8285a3ee205ee4164d783a83a20fb62b0097e3","git_blob":"3faaa9182164dad5c383c0c1ff5f999285cce745"},"materializer":{"bytes":42979,"sha256":"323814cb09e3f877a0f263eeef4c57d8676670aa982124d581334f1d60912ceb","git_blob":"78de1e0667b380f44bad99de1d8c727d6add5cad"},"standard_manifest":{"bytes":298950,"sha256":"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","git_blob":"126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"},"plans":{"O7_ACQ_RESOURCES.json":{"bytes":449517,"sha256":"350848fe85b2b9185ebfd9ae968559152956dd071cd7cca6681a014be83b8d7c","git_blob":"39b44ccb3d3a0ab92146b93bc117786abf4a7a76"},"O7_ACQ_CONTAINERS.json":{"bytes":162046,"sha256":"52b6fff247cb99f33c2371252cb6ab2cb9116edd8c74400d98c2cc4dfdd1975c","git_blob":"e006d424f628ca5816c721e62db00d43a4dc020b"},"O7_ACQ_RECIPES.json":{"bytes":792873,"sha256":"5a5577bf6f46846690da0400bad10fbb33883cd9834f410a16405a75ee13e88a","git_blob":"7199502c55d6c563821269706305835d1c963fe2"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":560125,"sha256":"40f0c94fbc9ad64b52d2f356ecf8f6576005db3f229db749b6982d5df7b20f3e","git_blob":"cdda45f55136890a60105e605b2401f396a4b0b0"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}},"outer":{"bytes":32805,"sha256":"9e754897ab8c0f8ec41216ed5300dc22f77d018d124f27f2a34b462bda17d70f","git_blob":"ccf879c5bfd75a55e8fc50e5cea33c9f157c373e"}},"budget_seconds":600,"native_attempts_before":0,"provider_compile":0,"provider_replay":0,"automatic_retry":false,"serotine_session":null,"setup_commit":"e2a3ae63bfa312d8a1b92efc6e8c86c6afa3ac8d","owner":"Manager365","root_source_review":{"bytes":89143,"sha256":"572eb420a0c76fa4c4196f753707f271b01374ec2d8ed74b780e3428e1b4e124","git_blob":"a8c98e67cc9e03dc5b964bfcbe699a91c8274fa4"},"launcher_peer":"017180d50e6e237e22472008bdc594e96e1c8129"},"P196_ORIGINAL7_RUN_BINDING_ATTEMPT2":{"schema":"p196.original7.owner-run-binding.v2","status":"AUTHORIZED_REVIEWED_SAME_TASK_CONTINUATION","task":"p196-manager365-original7-first-return-native","repository":"taco-jpg/p196-algorithm","run_id":52920935511,"run_attempt":1,"head_sha":"f410c3da58e9511546c61b863f0c0c4a370094ed","workflow_id":475319468,"workflow_path":".github/workflows/p196-original7-package-root-attempt2.yml","workflow_identity":{"bytes":19766,"sha256":"9b2b2c60724c4a5c145fe7661980a2d1d4ac608d627b0a367054de1872727b12","git_blob":"32891d765d8ab7e605cf63739aa713e2c71f6f7a"},"trigger_identity":{"bytes":2716,"sha256":"526e001279d2519987fb127c91ea14db167408b43132aca26fdf1dd1bff34c0d","git_blob":"73e387641910421f7087514cde348a49c6c60a12"},"nonce":"manager365-original7-package-root-attempt2-166debit","frozen":{"driver":{"bytes":79601,"sha256":"1472087822fe880b728ebe7bf06f808a6a63309452ec517ad44a1f410f604a57","git_blob":"9946edaaf5aced54f391301f7113466eee5bc4e8"},"input":{"bytes":1502684,"sha256":"145f0a77d092628c95c0cac7323a135f6ddffa87bec90a5c236180593f874745","git_blob":"e8e4d4f3621688d00c6daef320d591f2532c1807"},"materializer":{"bytes":42979,"sha256":"323814cb09e3f877a0f263eeef4c57d8676670aa982124d581334f1d60912ceb","git_blob":"78de1e0667b380f44bad99de1d8c727d6add5cad"},"standard_manifest":{"bytes":298950,"sha256":"3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124","git_blob":"126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"},"plans":{"O7_ACQ_RESOURCES.json":{"bytes":449517,"sha256":"350848fe85b2b9185ebfd9ae968559152956dd071cd7cca6681a014be83b8d7c","git_blob":"39b44ccb3d3a0ab92146b93bc117786abf4a7a76"},"O7_ACQ_CONTAINERS.json":{"bytes":162046,"sha256":"52b6fff247cb99f33c2371252cb6ab2cb9116edd8c74400d98c2cc4dfdd1975c","git_blob":"e006d424f628ca5816c721e62db00d43a4dc020b"},"O7_ACQ_RECIPES.json":{"bytes":792873,"sha256":"5a5577bf6f46846690da0400bad10fbb33883cd9834f410a16405a75ee13e88a","git_blob":"7199502c55d6c563821269706305835d1c963fe2"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":560125,"sha256":"40f0c94fbc9ad64b52d2f356ecf8f6576005db3f229db749b6982d5df7b20f3e","git_blob":"cdda45f55136890a60105e605b2401f396a4b0b0"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}},"outer":{"bytes":37979,"sha256":"23f7b35c4038aab4eb0acea29fda96d6b37bd692ee0963543ad02b56d901e861","git_blob":"1f98607f45b930f42c10ee221faa65241b91db25"}},"budget_seconds":600,"native_attempts_before":1,"native_attempt":2,"prior_debit_seconds":166,"entry_cap_seconds":314,"recovery_reserve_seconds":120,"provider_compile":0,"provider_replay":0,"automatic_retry":false,"serotine_session":null}},"consumed_runs":[{"id":52911953997,"head_sha":"d89b41dd3d9cc0ccc3b4a85ec1b964eb587b3b72","created_at":"2026-12-31T05:55:26Z","updated_at":"2026-12-31T05:56:42Z","conclusion":"failure","conservative_debit_seconds":77},{"id":52914925626,"head_sha":"0d5da529bede64c4d7e6983cee6595f955c9ce83","created_at":"2026-12-31T06:19:40Z","updated_at":"2026-12-31T06:21:08Z","conclusion":"success","conservative_debit_seconds":89},{"id":52920935511,"head_sha":"f410c3da58e9511546c61b863f0c0c4a370094ed","created_at":"2026-12-31T07:07:26Z","updated_at":"2026-12-31T07:09:54Z","conclusion":"failure","conservative_debit_seconds":149},{"id":52923111362,"head_sha":"cae94eb4e9b30cac5b0c514a6352b7ade10bede6","created_at":"2026-12-31T07:24:11Z","updated_at":"2026-12-31T07:25:56Z","conclusion":"success","conservative_debit_seconds":106}],"inline_capture":{"source":{"bytes":25797,"sha256":"41e7295c61253546639833197453f786141d707c52665cb760beb106cc4a3ef9","git_blob":"1e67a5affec3a2f42d6fe9c72442abb8396d6459"},"absolute_stop_offset":176,"max_seconds":20,"entry_limit":179,"archive_upload":false}}""")
TASK = "p196-manager365-original7-first-return-native"
REPO = "taco-jpg/p196-algorithm"
BRANCH = "ci/p196-growing-return-five-once"
WORKFLOW = ".github/workflows/p196-original7-prefix-continuation-attempt3.yml"
TRIGGER = "research/checkpoints/manager365/original7_native/ACTIVATE_ATTEMPT3.json"
MESSAGE = "Continue P196 original7 from admitted two-target prefix [p196-original7-native3]"
JOB = "original7"
TASK_TOTAL = 600.0
PRIOR_DEBIT = 421.0
TOTAL = 179.0
RECOVERY_RESERVE = 0.0
NATIVE_ATTEMPT = 3
DEADLINE = START + TOTAL
WORK_STOP = START + 149.0
SEAL_STOP = START + 154.0
EXIT_STOP = START + 157.0
LOG_CAP = 8 * 1024 * 1024
ROOT = None
CURRENT = None
JOURNAL = None
STATE = {"schema":"p196.original7.outer.v1","task":TASK,"status":"INITIALIZING",
         "budget_seconds":600,"prior_debit_seconds":PRIOR_DEBIT,
         "entry_cap_seconds":TOTAL,"recovery_reserve_seconds":RECOVERY_RESERVE,
         "native_attempt":NATIVE_ATTEMPT,"provider_compile":0,"provider_replay":0,
         "automatic_retry":0,"adoption":False,"serotine_session":None,"stages":[]}
class Stop(Exception):
    pass
def require(value, message):
    if not value:
        raise Stop(message)
def budget(reserve=0.0):
    require(time.monotonic() + reserve < WORK_STOP, "ENCLOSING_WORK_DEADLINE")
def ident(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def exact(raw, pin, label):
    got = ident(raw)
    require(all(got[k] == pin[k] for k in ("bytes","sha256","git_blob")), "PIN_"+label)
    return got

def unique_json(raw):
    def pairs(items):
        out = {}
        for k,v in items:
            require(k not in out, "DUPLICATE_JSON_KEY")
            out[k] = v
        return out
    return json.loads(raw, object_pairs_hook=pairs)
def relative(name):
    q = PurePosixPath(name)
    require(name and not q.is_absolute() and "\\" not in name and ":" not in name
            and "\0" not in name and all(x not in ("",".","..") for x in name.split("/")),
            "UNSAFE_RELATIVE_PATH")
    return q
def write_new(path, raw, mode=0o444):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)
def save(path, value):
    raw = (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode()
    tmp = path.with_name(path.name+".partial")
    with tmp.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp,path)
    return ident(raw)
def note(event, **fields):
    raw = (json.dumps({"event":event,"elapsed_seconds":time.monotonic()-START,**fields},
                      sort_keys=True,separators=(",",":"))+"\n").encode()
    require(len(raw) <= 4*1024*1024, "JOURNAL_RECORD_BOUND")
    if JOURNAL is not None:
        os.write(JOURNAL,raw)
        os.fsync(JOURNAL)
def file_identity(path, pin=None):
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and not path.is_symlink(), "NOT_REGULAR_FILE")
    digest, git = hashlib.sha256(), hashlib.sha1(b"blob "+str(st.st_size).encode()+b"\0")
    size = 0
    with path.open("rb") as stream:
        while True:
            raw = stream.read(1024*1024)
            if not raw:
                break
            size += len(raw)
            digest.update(raw)
            git.update(raw)
            budget()
    out = {"bytes":size,"sha256":digest.hexdigest(),"git_blob":git.hexdigest()}
    require(size == st.st_size, "FILE_CHANGED_DURING_HASH")
    if pin:
        require(all(out[k] == pin[k] for k in out), "FILE_PIN_MISMATCH")
    return out
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
HTTP = urllib.request.build_opener(NoRedirect())

def open_http(url, authenticated=False):
    budget()
    u = urllib.parse.urlsplit(url)
    require(u.scheme == "https" and u.hostname and not u.username and not u.password
            and not u.fragment and u.port in (None,443), "UNSAFE_HTTP_URL")
    require(u.hostname in ("api.github.com","github.com","codeload.github.com",
                          "raw.githubusercontent.com") or
            u.hostname.endswith(".githubusercontent.com") or
            u.hostname.endswith(".blob.core.windows.net") or
            u.hostname.endswith(".amazonaws.com"), "UNEXPECTED_HTTP_HOST")
    headers = {"User-Agent":"P196-Original7-Strict-Owner"}
    if authenticated:
        require(u.netloc == "api.github.com" and u.path.startswith("/repos/"+REPO+"/"),
                "AUTHENTICATED_URL_NOT_OWN_REPOSITORY")
        headers["Authorization"] = "Bearer "+os.environ["GITHUB_TOKEN"]
        headers["Accept"] = "application/vnd.github+json"
    try:
        return HTTP.open(urllib.request.Request(url,headers=headers),
                         timeout=min(20.0,max(0.001,WORK_STOP-time.monotonic())))
    except urllib.error.HTTPError as error:
        return error
def api(path,label,cap=4*1024*1024):
    require(path.startswith("/repos/"+REPO+"/"), "API_REPOSITORY_SCOPE")
    with open_http("https://api.github.com"+path,True) as stream:
        require(stream.status == 200, "API_STATUS_"+label+"_"+str(stream.status))
        raw = stream.read(cap+1)
    budget()
    require(len(raw) <= cap, "API_BODY_BOUND")
    write_new(ROOT/"evidence"/(label+".json"),raw)
    return unique_json(raw)
def fetch_blob(pin,destination,label):
    require(pin["bytes"] <= 8*1024*1024, "CONTROL_BLOB_BOUND")
    doc = api("/repos/"+REPO+"/git/blobs/"+pin["git_blob"],"blob-"+label,
              2*pin["bytes"]+4096)
    require(doc["encoding"] == "base64" and doc["sha"] == pin["git_blob"]
            and doc["size"] == pin["bytes"], "CONTROL_API_PIN")
    raw = base64.b64decode("".join(doc["content"].split()),validate=True)
    exact(raw,pin,label)
    write_new(destination,raw)
    return raw
def download(url,path,pin,label):
    budget(5)
    response = None
    for _ in range(5):
        response = open_http(url,False)
        if response.status == 200:
            break
        if response.status not in (301,302,303,307,308):
            response.close()
            raise Stop("DOWNLOAD_HTTP_"+label+"_"+str(response.status))
        location = response.headers.get("Location")
        response.close()
        require(isinstance(location,str) and location, "DOWNLOAD_REDIRECT_MISSING")
        url = urllib.parse.urljoin(url,location)
    else:
        raise Stop("DOWNLOAD_REDIRECT_BOUND")
    size,digest = 0,hashlib.sha256()
    git = hashlib.sha1(b"blob "+str(pin["bytes"]).encode()+b"\0")
    with response, path.open("xb") as target:
        while True:
            budget(3)
            block = response.read(min(1024*1024,pin["bytes"]+1-size))
            if not block:
                break
            size += len(block)
            require(size <= pin["bytes"], "DOWNLOAD_SIZE_BOUND")
            target.write(block)
            digest.update(block)
            git.update(block)
        target.flush()
        os.fsync(target.fileno())
    observed = {"bytes":size,"sha256":digest.hexdigest(),"git_blob":git.hexdigest()}
    require(size == pin["bytes"] and observed["sha256"] == pin["sha256"],
            "DOWNLOAD_IDENTITY_"+label)
    if "git_blob" in pin:
        require(observed["git_blob"] == pin["git_blob"], "DOWNLOAD_GIT_IDENTITY")
    note("DOWNLOAD_COMPLETE",label=label,identity=observed)
    return observed

def descendants():
    children = {}
    for name in os.listdir("/proc"):
        if not name.isdigit():
            continue
        try:
            text = Path("/proc",name,"stat").read_text()
            tail = text[text.rfind(")")+2:].split()
            children.setdefault(int(tail[1]),[]).append(int(name))
        except (OSError,ValueError,IndexError):
            continue
    found,pending = [],[os.getpid()]
    while pending:
        for child in children.get(pending.pop(),[]):
            if child not in found:
                found.append(child)
                pending.append(child)
    return found
def kill_all():
    for pid in reversed(descendants()):
        try:
            os.kill(pid,signal.SIGKILL)
        except ProcessLookupError:
            pass
def bounded_cleanup():
    started = time.monotonic()
    stop = min(SEAL_STOP,started+2.0)
    before = descendants()
    reaped,killed = [],set()
    while time.monotonic() < stop:
        active = descendants()
        for pid in reversed(active):
            try:
                os.kill(pid,signal.SIGKILL)
                killed.add(pid)
            except ProcessLookupError:
                pass
        while True:
            try:
                pid,status = os.waitpid(-1,os.WNOHANG)
            except ChildProcessError:
                break
            if pid == 0:
                break
            reaped.append({"pid":pid,"wait_status":status})
        remaining = descendants()
        if not remaining:
            break
        time.sleep(min(0.01,max(0.0,stop-time.monotonic())))
    remaining = descendants()
    STATE["cleanup"] = {"started_monotonic":started,
                        "finished_monotonic":time.monotonic(),
                        "before":before,"killed":sorted(killed),
                        "reaped":reaped,"remaining":remaining,
                        "confirmed_empty":not remaining}
    return not remaining

def hard_alarm(_signum,_frame):
    kill_all()
    os._exit(124)
def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,64*1024**2))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.umask(0o022)
def run_child(argv,env,label,cwd,stage_seconds=None):
    global CURRENT
    budget(5)
    begin = time.monotonic()
    stop = min(WORK_STOP,begin+stage_seconds) if stage_seconds else WORK_STOP
    record = {"label":label,"argv":argv,"cwd":str(cwd),
              "started_monotonic":begin,"status":"DISPATCHING"}
    STATE["stages"].append(record)
    save(ROOT/"evidence/OUTER_RESULT.json",STATE)
    note("CHILD_DISPATCH",**record)
    proc = subprocess.Popen(argv,cwd=cwd,env=env,stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,start_new_session=True,
                            preexec_fn=child_limits)
    CURRENT = proc
    record.update(pid=proc.pid,pgid=proc.pid,status="RUNNING")
    selector = selectors.DefaultSelector()
    streams = {}
    for stream,suffix in ((proc.stdout,"stdout"),(proc.stderr,"stderr")):
        path = ROOT/"evidence"/(label+"."+suffix)
        out = path.open("xb")
        selector.register(stream,selectors.EVENT_READ)
        streams[stream.fileno()] = [out,0,path,suffix]
    try:
        while selector.get_map() or proc.poll() is None:
            require(time.monotonic() < stop, "CHILD_DEADLINE_"+label)
            for key,_ in selector.select(0.1):
                block = os.read(key.fileobj.fileno(),65536)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                out,size,path,suffix = streams[key.fd]
                require(size+len(block) <= LOG_CAP, "CHILD_LOG_BOUND_"+label)
                out.write(block)
                out.flush()
                streams[key.fd][1] += len(block)
        code = proc.wait(timeout=1.0)
        record.update(returncode=code,finished_monotonic=time.monotonic(),
                      status="PASS" if code == 0 else "FAILED")
    finally:
        if proc.poll() is None:
            kill_all()
            try:
                proc.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass
        if record["status"] == "RUNNING":
            record.update(status="INTERRUPTED",returncode=proc.poll(),finished_monotonic=time.monotonic())
        selector.close()
        for out,size,path,suffix in streams.values():
            out.flush()
            os.fsync(out.fileno())
            out.close()
            record[suffix] = {"path":str(path),"bytes":size}
        proc.stdout.close()
        proc.stderr.close()
        CURRENT = None
        record["elapsed_seconds"] = time.monotonic()-begin
        save(ROOT/"evidence/OUTER_RESULT.json",STATE)
        note("CHILD_TERMINAL",**record)
    require(record.get("returncode") == 0, "CHILD_FAILED_"+label)
    for _,_,path,suffix in streams.values():
        record[suffix]["identity"] = file_identity(path)
    return record

def runtime_setup():
    budget(15)
    toolchain = ROOT/"toolchain"
    toolchain.mkdir()
    release = ROOT/"lean-4.19.0-linux.tar.zst"
    release_pin = CONFIG["official_release"]
    observed_release = download(CONFIG["release_url"],release,release_pin,"official-lean419")
    env = {"PATH":str(toolchain/"bin")+":/usr/bin:/bin","LC_ALL":"C.UTF-8",
           "LEAN_SYSROOT":str(toolchain),"LEAN_PATH":str(toolchain/"lib/lean"),
           "OMP_NUM_THREADS":"1","OPENBLAS_NUM_THREADS":"1"}
    run_child(["/usr/bin/tar","--zstd","-xf",str(release),"--strip-components=1",
               "-C",str(toolchain)],env,"setup01-toolchain",ROOT,90.0)
    runtime_files = []
    for row in CONFIG["runtime_files"]:
        path = toolchain/relative(row["path"])
        file_identity(path,row["identity"])
        require(stat.S_IMODE(path.stat().st_mode) == row["permissions"], "RUNTIME_MODE")
        runtime_files.append(row)
    source_archive = ROOT/"official-checker.tar.gz"
    source_pin = CONFIG["checker_source_archive"]
    observed_archive = download(CONFIG["checker_source_url"],source_archive,source_pin,
                                "official-checker-source")
    decoder = zlib.decompressobj(31)
    tar_raw = decoder.decompress(source_archive.read_bytes(),8*1024*1024+1)
    require(len(tar_raw) <= 8*1024*1024 and decoder.eof and not decoder.unused_data
            and not decoder.unconsumed_tail, "CHECKER_SOURCE_EXPANSION")
    checker_root = ROOT/"checker"
    checker_root.mkdir()
    names = set()
    prefix = "lean4checker-"+CONFIG["checker_source_commit"]
    with tarfile.open(fileobj=io.BytesIO(tar_raw),mode="r:") as archive:
        infos = archive.getmembers()
        require(len(infos) <= 1024, "CHECKER_SOURCE_MEMBER_BOUND")
        for info in infos:
            parts = PurePosixPath(info.name).parts
            require(parts and parts[0] == prefix and not info.name.startswith("/")
                    and ".." not in parts and "\\" not in info.name, "CHECKER_SOURCE_PATH")
            if len(parts) == 1:
                require(info.isdir(), "CHECKER_SOURCE_ROOT")
                continue
            name = "/".join(parts[1:])
            relative(name)
            require(name not in names, "CHECKER_SOURCE_DUPLICATE")
            names.add(name)
            require(info.isdir() or info.type in (tarfile.REGTYPE,tarfile.AREGTYPE),
                    "CHECKER_SOURCE_SPECIAL_FILE")
            path = checker_root/relative(name)
            if info.isdir():
                path.mkdir(parents=True,exist_ok=True)
            else:
                require(0 <= info.size <= 4*1024*1024, "CHECKER_SOURCE_FILE_BOUND")
                stream = archive.extractfile(info)
                require(stream is not None, "CHECKER_SOURCE_STREAM")
                with stream:
                    data = stream.read(info.size+1)
                require(len(data) == info.size, "CHECKER_SOURCE_FILE_SIZE")
                write_new(path,data,info.mode&0o777)
    require((checker_root/"lean-toolchain").read_text().strip()
            == "leanprover/lean4:v4.19.0", "CHECKER_TOOLCHAIN")
    command = [str(toolchain/"bin/lake"),"build","Lean4Checker","lean4checker"]
    build = run_child(command,env,"setup02-official-checker",checker_root,90.0)
    checker = checker_root/".lake/build/bin/lean4checker"
    checker_identity = file_identity(checker)
    require(os.access(checker,os.X_OK), "CHECKER_NOT_EXECUTABLE")
    for row in runtime_files:
        file_identity(toolchain/relative(row["path"]),row["identity"])
    record = {
        "schema":"P196_ORIGINAL7_FRESH_RUNTIME_BUILD_V1","task":TASK,"attempt":NATIVE_ATTEMPT,
        "task_start_monotonic":START,"lean_version":"4.19.0",
        "toolchain":"leanprover/lean4:v4.19.0",
        "official_release":{"bytes":release_pin["bytes"],"sha256":release_pin["sha256"],
                            "observed_identity":observed_release},
        "checker_source_commit":CONFIG["checker_source_commit"],
        "checker_source_archive":{"url":CONFIG["checker_source_url"],"identity":observed_archive},
        "checker_build_count":1,"checker_build_exit_code":build["returncode"],
        "checker_build_command":command,
        "checker_build_started_monotonic":build["started_monotonic"],
        "checker_build_finished_monotonic":build["finished_monotonic"],
        "checker_build_stdout":{k:build["stdout"][k] for k in ("path","identity")},
        "checker_build_stderr":{k:build["stderr"][k] for k in ("path","identity")},
        "checker_output":{"path":str(checker),"identity":checker_identity},
        "runtime_files":runtime_files,"stdlib_manifest_identity":CONFIG["standard_manifest"],
        "stdlib_file_count":1471,"historical_checker_output_is_operative_pin":True,
        "checker_binary_custody":CONFIG["checker_binary_custody"],
        "checker_output_matches_known_custody":checker_identity == CONFIG["checker_output_identity"]}
    save(ROOT/"evidence/RUNTIME.json",record)
    require(checker_identity == CONFIG["checker_output_identity"],
            "FRESH_CHECKER_MUST_EQUAL_CUSTODIED_NATIVE2_BINARY")
    note("RUNTIME_READY",checker_output=checker_identity,official_release=observed_release)
    return toolchain,checker,record

def bind_owner():
    env = os.environ
    require(env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_REPOSITORY") == REPO,
            "NOT_BOUND_GITHUB_REPOSITORY")
    require(env.get("GITHUB_RUN_ATTEMPT") == "1" and env.get("GITHUB_JOB") == JOB
            and env.get("GITHUB_REF_NAME") == BRANCH
            and env.get("GITHUB_ACTOR") == "sodium-qed", "UNBOUND_GITHUB_CONTEXT")
    run_id = int(env["GITHUB_RUN_ID"])
    run = api("/repos/"+REPO+"/actions/runs/"+str(run_id),"actual-run")
    require(run.get("id") == run_id and run.get("run_attempt") == 1
            and run.get("event") == "push" and run.get("status") == "in_progress"
            and run.get("head_sha") == env.get("GITHUB_SHA")
            and run.get("head_branch") == BRANCH
            and run.get("path","").split("@")[0] == WORKFLOW
            and run.get("actor",{}).get("login") == "sodium-qed"
            and run.get("actor",{}).get("id") == 128518157
            and run.get("head_commit",{}).get("message") == MESSAGE, "ACTUAL_RUN_MISMATCH")
    require(type(run.get("workflow_id")) is int and run["workflow_id"] > 0,
            "ACTUAL_WORKFLOW_ID_REQUIRED")
    history = api("/repos/"+REPO+"/actions/workflows/"+str(run["workflow_id"])+
                  "/runs?per_page=100","workflow-history")
    rows = history.get("workflow_runs",[])
    require(history.get("total_count") == 1 and len(rows) == 1
            and rows[0].get("id") == run_id and rows[0].get("run_attempt") == 1,
            "NATIVE3_WORKFLOW_MUST_HAVE_ONE_ORIGINAL_RUN")
    require(PRIOR_DEBIT + TOTAL + RECOVERY_RESERVE == TASK_TOTAL,
            "SAME_TASK_600_ALLOCATION")
    total_debit = 0
    for prior in CONFIG["consumed_runs"]:
        previous = api("/repos/"+REPO+"/actions/runs/"+str(prior["id"]),
                       "consumed-run-"+str(prior["id"]))
        require(previous.get("id") == prior["id"]
                and previous.get("run_attempt") == 1
                and previous.get("status") == "completed"
                and previous.get("conclusion") == prior["conclusion"]
                and previous.get("head_sha") == prior["head_sha"]
                and previous.get("created_at") == prior["created_at"]
                and previous.get("updated_at") == prior["updated_at"]
                and previous.get("event") == "push"
                and previous.get("head_branch") == BRANCH
                and previous.get("actor",{}).get("login") == "sodium-qed"
                and previous.get("actor",{}).get("id") == 128518157,
                "CONSUMED_ORIGINAL_RUN_CHANGED")
        for old_binding in CONFIG["prior_bindings"].values():
            if old_binding["run_id"] == prior["id"]:
                require(previous.get("workflow_id") == old_binding["workflow_id"]
                        and previous.get("path","").split("@")[0] == old_binding["workflow_path"],
                        "CONSUMED_NATIVE_OWNER_WORKFLOW_JOIN")
        total_debit += prior["conservative_debit_seconds"]
    require(total_debit == PRIOR_DEBIT and len(CONFIG["consumed_runs"]) == 4,
            "FOUR_CONSUMED_INTERVALS_SUM_TO_421")
    previous_history = api("/repos/"+REPO+"/actions/workflows/475319468/runs?per_page=100",
                           "consumed-native2-workflow-history")
    require(previous_history.get("total_count") == 3
            and len(previous_history.get("workflow_runs",[])) == 3
            and {x.get("id") for x in previous_history["workflow_runs"]} ==
                {52918107391,52918229756,52920935511}
            and all(x.get("run_attempt") == 1 for x in previous_history["workflow_runs"]),
            "CONSUMED_NATIVE2_HISTORY_CHANGED")
    trigger_doc = api("/repos/"+REPO+"/contents/"+TRIGGER+"?ref="+run["head_sha"],"trigger")
    require(trigger_doc.get("encoding") == "base64", "TRIGGER_ENCODING")
    trigger_raw = base64.b64decode("".join(trigger_doc["content"].split()),validate=True)
    trigger_id = ident(trigger_raw)
    require(trigger_doc.get("sha") == trigger_id["git_blob"], "TRIGGER_GIT_IDENTITY")
    trigger = unique_json(trigger_raw)
    want = {**CONFIG["frozen"],"outer":ident(P196_OUTER_BYTES)}
    require(trigger.get("task") == TASK and trigger.get("attempt") == NATIVE_ATTEMPT
            and trigger.get("budget_seconds") == TASK_TOTAL
            and trigger.get("prior_debit_seconds") == PRIOR_DEBIT
            and trigger.get("entry_cap_seconds") == TOTAL
            and trigger.get("recovery_reserve_seconds") == RECOVERY_RESERVE
            and trigger.get("frozen") == want
            and trigger.get("nonce") == CONFIG["nonce"]
            and trigger.get("prefix_admission") == CONFIG["prefix_admission"], "TRIGGER_SCOPE_MISMATCH")
    commit = api("/repos/"+REPO+"/commits/"+run["head_sha"],"activation-commit")
    require(len(commit.get("parents",[])) == 1
            and commit["parents"][0]["sha"] == trigger.get("setup_commit")
            and len(commit.get("files",[])) == 1
            and commit["files"][0].get("filename") == TRIGGER
            and commit["files"][0].get("status") == "added", "ACTIVATION_NOT_TRIGGER_ONLY")
    flow_doc = api("/repos/"+REPO+"/contents/"+WORKFLOW+"?ref="+run["head_sha"],"workflow-source")
    require(flow_doc.get("encoding") == "base64", "WORKFLOW_ENCODING")
    flow_raw = base64.b64decode("".join(flow_doc["content"].split()),validate=True)
    flow_id = ident(flow_raw)
    require(flow_doc.get("sha") == flow_id["git_blob"]
            and trigger.get("workflow_identity") == flow_id, "WORKFLOW_IDENTITY")
    begin,end = "<!-- P196_ORIGINAL7_RUN_BINDING_ATTEMPT3_BEGIN -->","<!-- P196_ORIGINAL7_RUN_BINDING_ATTEMPT3_END -->"
    for n in range(30):
        budget(20)
        doc = api("/repos/"+REPO+"/issues/comments/"+str(CONFIG["binding_comment"]),
                  "owner-comment-"+str(n))
        require(doc.get("user",{}).get("login") == "sodium-qed"
                and doc.get("user",{}).get("id") == 128518157, "WRONG_OWNER_COMMENT_AUTHOR")
        body = doc.get("body","")
        if begin not in body and end not in body:
            time.sleep(1.0)
            continue
        require(body.count(begin) == 1 and body.count(end) == 1, "BINDING_MARKER_COUNT")
        fragment = body.split(begin,1)[1].split(end,1)[0].strip()
        fence = chr(96)*3
        require(fragment.startswith(fence+"json\n") and fragment.endswith("\n"+fence),
                "BINDING_JSON_FENCE")
        binding = unique_json(fragment[8:-4])
        break
    else:
        raise Stop("ACTUAL_OWNER_BINDING_NOT_RECEIVED")
    for marker, old_binding in CONFIG["prior_bindings"].items():
        old_begin, old_end = "<!-- "+marker+"_BEGIN -->", "<!-- "+marker+"_END -->"
        require(body.count(old_begin) == 1 and body.count(old_end) == 1, "OLD_BINDING_MARKERS")
        old_fragment = body.split(old_begin,1)[1].split(old_end,1)[0].strip()
        require(old_fragment.startswith(fence+"json\n") and old_fragment.endswith("\n"+fence),
                "OLD_BINDING_FENCE")
        require(unique_json(old_fragment[8:-4]) == old_binding, "CONSUMED_BINDING_MUST_REMAIN_LITERAL")
    require(binding.get("schema") == "p196.original7.owner-run-binding.v3"
            and binding.get("status") == "AUTHORIZED_REVIEWED_SAME_TASK_CONTINUATION"
            and binding.get("task") == TASK and binding.get("repository") == REPO
            and binding.get("run_id") == run_id and binding.get("run_attempt") == 1
            and binding.get("head_sha") == run["head_sha"]
            and binding.get("workflow_id") == run["workflow_id"]
            and binding.get("workflow_path") == WORKFLOW
            and binding.get("workflow_identity") == flow_id
            and binding.get("trigger_identity") == trigger_id
            and binding.get("nonce") == CONFIG["nonce"]
            and binding.get("frozen") == want
            and binding.get("budget_seconds") == TASK_TOTAL
            and binding.get("native_attempts_before") == 2
            and binding.get("prefix_admission") == CONFIG["prefix_admission"]
            and binding.get("native_attempt") == NATIVE_ATTEMPT
            and binding.get("prior_debit_seconds") == PRIOR_DEBIT
            and binding.get("entry_cap_seconds") == TOTAL
            and binding.get("recovery_reserve_seconds") == RECOVERY_RESERVE
            and binding.get("provider_compile") == 0 and binding.get("provider_replay") == 0
            and binding.get("automatic_retry") is False
            and binding.get("serotine_session") is None, "OWNER_RUN_BINDING_MISMATCH")
    save(ROOT/"evidence/BOUND_OWNER.json",binding)
    note("OWNER_BOUND",run_id=run_id,head_sha=run["head_sha"],binding_comment=CONFIG["binding_comment"])
    return binding

def execute_task():
    binding = bind_owner()
    inputs = ROOT/"inputs"
    inputs.mkdir()
    for key,name in (("driver","driver.py"),("input","INPUT_BUNDLE.json"),
                     ("materializer","materialize.py"),("standard_manifest","STANDARD.json")):
        fetch_blob(CONFIG["frozen"][key],inputs/name,key)
    for name,pin in CONFIG["frozen"]["plans"].items():
        relative(name)
        fetch_blob(pin,inputs/name,name.replace(".","-"))
    compile((inputs/"driver.py").read_bytes(),str(inputs/"driver.py"),"exec")
    note("DRIVER_SYNTAX_ONLY_PASS",source=CONFIG["frozen"]["driver"],proof_commands=0)
    reference = "https://github.com/"+REPO+"/issues/506#issuecomment-"+str(CONFIG["binding_comment"])
    provider_root = ROOT/"providers"
    data_env = {"PATH":"/usr/bin:/bin","LC_ALL":"C.UTF-8",
                "P196_ARTIFACT_READ_TOKEN":os.environ["GITHUB_TOKEN"]}
    run_child(["/usr/bin/python3",str(inputs/"materialize.py"),
               "--inputs-root",str(inputs),"--output-root",str(provider_root),
               "--task-reference",reference,"--started-monotonic",repr(START),
               "--deadline-monotonic",repr(WORK_STOP)],data_env,
              "setup03-provider-materialization",ROOT)
    result_path = provider_root/"evidence/RESULT.json"
    materializer_result_identity = file_identity(result_path)
    materialized = unique_json(result_path.read_bytes())
    require(materialized["status"] == "ALL_500_ORIGINAL_FILES_MATERIALIZED_DATA_ONLY"
            and len(materialized["outputs"]) == 500 and len(materialized["resources"]) == 200
            and len(materialized["containers"]) == 16
            and materialized["provider_compile"] == 0 and materialized["provider_replay"] == 0
            and materialized["caller_started_monotonic"] == START
            and materialized["caller_deadline_monotonic"] == WORK_STOP
            and materialized["source_script_identity"] == CONFIG["frozen"]["materializer"],
            "MATERIALIZER_TERMINAL_CONTRACT")
    toolchain,checker,runtime = runtime_setup()
    runtime_path = ROOT/"evidence/RUNTIME.json"
    runtime_identity = file_identity(runtime_path)
    owner = {"task":TASK,"status":"ACCEPTED_SAME_TASK_CONTINUATION_OWNER","owner":"Manager365",
             "authorization_reference":reference,"claim_reference":reference,
             "attempt":NATIVE_ATTEMPT,"native_attempts_before":2,"task_start_monotonic":START,
             "prior_debit_seconds":PRIOR_DEBIT,"entry_cap_seconds":TOTAL,
             "recovery_reserve_seconds":RECOVERY_RESERVE,
             "cumulative_budget_seconds":600,
             "materializer_result_identity":materializer_result_identity,
             "runtime_record_identity":runtime_identity,
             "github_binding":binding,"serotine_session":None,
             "separate_from_closed_five_target_scope":True}
    owner_path = ROOT/"evidence/OWNER_RECORD.json"
    save(owner_path,owner)
    driver_env = {"PATH":str(toolchain/"bin")+":/usr/bin:/bin","LC_ALL":"C.UTF-8",
                  "LEAN_SYSROOT":str(toolchain),"OMP_NUM_THREADS":"1",
                  "OPENBLAS_NUM_THREADS":"1"}
    argv = ["/usr/bin/python3",str(inputs/"driver.py"),
            "--bundle",str(inputs/"INPUT_BUNDLE.json"),
            "--bundle-sha256",CONFIG["frozen"]["input"]["sha256"],
            "--owner-record",str(owner_path),"--workdir",str(ROOT/"driver"),
            "--provider-root",str(provider_root),"--materializer-result",str(result_path),
            "--lean-root",str(toolchain),"--checker",str(checker),
            "--runtime-record",str(runtime_path),"--task-start-monotonic",repr(START)]
    run_child(argv,driver_env,"native-driver",ROOT)
    file_identity(checker,runtime["checker_output"]["identity"])
    STATE["status"] = "DRIVER_COMPLETED_PENDING_ROOT_REVIEW"
    STATE["native_driver_exit_code"] = 0
    STATE["driver_execution_identity"] = file_identity(ROOT/"driver/EXECUTION.json")
    STATE["materializer_result_identity"] = materializer_result_identity
    STATE["runtime_identity"] = runtime_identity
    STATE["native_elapsed_including_setup"] = time.monotonic()-START
    save(ROOT/"evidence/OUTER_RESULT.json",STATE)

def main():
    global ROOT,JOURNAL
    require(os.environ.get("P196_OUTER_ENABLED") == "ENABLED_BY_REVIEWED_MANAGER",
            "DISABLED_PENDING_MANAGER_REVIEW")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and os.environ.get("GITHUB_TOKEN"),
            "RERUN_OR_MISSING_READ_TOKEN")
    require(math.isfinite(START) and 0 <= START <= time.monotonic() < WORK_STOP,
            "INVALID_FIRST_STEP_CLOCK")
    libc = ctypes.CDLL(None,use_errno=True)
    require(libc.prctl(36,1,0,0,0) == 0, "SUBREAPER_REQUIRED")
    signal.signal(signal.SIGALRM,hard_alarm)
    signal.setitimer(signal.ITIMER_REAL,max(0.001,EXIT_STOP-time.monotonic()))
    run_id = os.environ["GITHUB_RUN_ID"]
    require(re.fullmatch(r"[1-9][0-9]*",run_id), "RUN_ID_FORMAT")
    parent = Path(os.environ["RUNNER_TEMP"]).resolve()/"p196-original7-attempts"
    parent.mkdir(exist_ok=True)
    ROOT = parent/(run_id+"-attempt3")
    ROOT.mkdir(exist_ok=False)
    (ROOT/"evidence").mkdir()
    JOURNAL = os.open(ROOT/"evidence/SETUP_ATTEMPT.jsonl",
                      os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_APPEND,0o600)
    write_new(ROOT/"evidence/outer.py",P196_OUTER_BYTES)
    STATE.update(status="ENTERED",first_step_monotonic=START,first_step_wall=START_WALL,
                 work_cutoff_monotonic=WORK_STOP,hard_exit_monotonic=EXIT_STOP,
                 outer_identity=ident(P196_OUTER_BYTES),
                 github={"run_id":run_id,"run_attempt":1,"native_attempt":NATIVE_ATTEMPT,
                         "head":os.environ.get("GITHUB_SHA")})
    note("FIRST_STEP_CAPTURED",started_monotonic=START,started_wall=START_WALL,
         budget_seconds=TASK_TOTAL,prior_debit_seconds=PRIOR_DEBIT,
         entry_cap_seconds=TOTAL,recovery_reserve_seconds=RECOVERY_RESERVE)
    save(ROOT/"evidence/OUTER_RESULT.json",STATE)
    execute_task()

try:
    main()
except BaseException as error:
    kill_all()
    code = str(error) if isinstance(error,Stop) else type(error).__name__
    STATE["status"] = "FAILED_OR_BLOCKED_PARTIALS_RETAINED"
    STATE["failure"] = {"type":type(error).__name__,"code":code[:240]}
    STATE["elapsed_seconds"] = time.monotonic()-START
    if ROOT is not None and time.monotonic() < SEAL_STOP:
        save(ROOT/"evidence/OUTER_RESULT.json",STATE)
        note("TERMINAL_FAILURE",code=code[:240])
    raise SystemExit(1)
finally:
    cleanup_complete = bounded_cleanup()
    if JOURNAL is not None:
        try:
            os.fsync(JOURNAL)
            os.close(JOURNAL)
        except OSError:
            pass
    if ROOT is not None and time.monotonic() < SEAL_STOP:
        STATE["elapsed_seconds_at_exit"] = time.monotonic()-START
        STATE["cumulative_seconds_at_exit"] = PRIOR_DEBIT+STATE["elapsed_seconds_at_exit"]
        STATE["remaining_task_seconds_at_exit"] = TASK_TOTAL-STATE["cumulative_seconds_at_exit"]
        save(ROOT/"evidence/OUTER_RESULT.json",STATE)
    if cleanup_complete:
        signal.setitimer(signal.ITIMER_REAL,0)
    else:
        while time.monotonic() < EXIT_STOP:
            time.sleep(min(0.05,max(0.0,EXIT_STOP-time.monotonic())))
        hard_alarm(0,None)
