#!/usr/bin/env python3
"""Frozen SparseLift13 proof chain; all253 accepted dependencies are copied exactly."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_saved_four_seed_lift'
CONTEXT_SHA = '5a5100dd1aed2b90c98fb7bce0f894733d63a50fc36e012e0be7f1f90878fd3e'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftData": "f35ed5c3e86232d5e88dd5f0ff29f565447aa47c81f263e957327c9b40153b3d",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions": "8dc79fc23931e70bc6852b323fef6ba98ec0eb4a72e59377fc65e91f35914cce",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000": "4cd14de802c501e77ba3b4b289334b87a470b1b767a8eac419390df335a9e055",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001": "7423d22ca15723916057719d62ef00cbffd4f95fb785874f01dcd75ff94ccf98",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002": "c0df3fb57782bcd5b7178035b7116ce0d47028d2f16f49fefdc78e3e2d614a1a",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003": "3be643cb49bb52dcb298a0dd06c72f1f071ec6cf062ae0bb19aa093ef65c2512",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004": "5f809fc61d4697e656446f7468f41984305b4d3fb5eb240760d3abba5a775a40",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005": "63d3dcc8d9b14c365c8a21af72e5be848d1fbb6da2800d36f53633e53f6adb96",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006": "9c8a0a9878a91ddf5fcd2ecc8fdea1bdf05f60d7d2305fa283bafaf9b8c4ca6a",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007": "1ee8b805901e088d8f2926372f96bd1f84e2cc38a18dcdc154134cd9657c98f8",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008": "237bee39c608757fc8343c244b9fbb221ac82948172778821468c4bc23267708",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009": "a008858e9fe71d441be9d9a3de20be163793608629b9e182b634fe5905a95072",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLift": "3e4d4dd985496b25b69c4f55798bbcc23196bb92a7ebe66b01d80040ebb6e611"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftData": [
    "UniformSixRelaxationProbe.SavedFourSeedLiftData.rawRows",
    "UniformSixRelaxationProbe.SavedFourSeedLiftData.raw_shape"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.liftRows",
    "UniformSixRelaxationProbe.SavedFourSeedLift.RowCertified",
    "UniformSixRelaxationProbe.SavedFourSeedLift.raw_seed_exact"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block000",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block001",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block002",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block003",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block004",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block005",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block006",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block007",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block008",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block009",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block010",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block011",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block012",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block013",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block014",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block015"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block016",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block017",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block018",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block019",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block020",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block021",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block022",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block023",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block024",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block025",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block026",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block027",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block028",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block029",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block030",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block031"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block032",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block033",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block034",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block035",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block036",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block037",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block038",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block039",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block040",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block041",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block042",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block043",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block044",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block045",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block046",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block047"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block048",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block049",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block050",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block051",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block052",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block053",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block054",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block055",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block056",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block057",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block058",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block059",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block060",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block061",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block062",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block063"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block064",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block065",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block066",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block067",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block068",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block069",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block070",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block071",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block072",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block073",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block074",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block075",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block076",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block077",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block078",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block079"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block080",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block081",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block082",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block083",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block084",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block085",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block086",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block087",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block088",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block089",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block090",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block091",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block092",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block093",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block094",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block095"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block096",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block097",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block098",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block099",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block100",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block101",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block102",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block103",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block104",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block105",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block106",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block107",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block108",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block109",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block110",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block111"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block112",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block113",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block114",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block115",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block116",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block117",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block118",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block119",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block120",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block121",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block122",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block123",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block124",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block125",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block126",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block127"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block128",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block129",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block130",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block131",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block132",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block133",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block134",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block135",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block136",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block137",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block138",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block139",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block140",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block141",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block142",
    "UniformSixRelaxationProbe.SavedFourSeedLift.block143"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.block144"
  ],
  "P196.UniformSixRelaxationProbe.SavedFourSeedLift": [
    "UniformSixRelaxationProbe.SavedFourSeedLift.literal_rows",
    "UniformSixRelaxationProbe.SavedFourSeedLift.literal_certificate",
    "UniformSixRelaxationProbe.SavedFourSeedLift.raw_seed_ids_exact",
    "UniformSixRelaxationProbe.SavedFourSeedLift.original_arrow_has_seed",
    "UniformSixRelaxationProbe.SavedFourSeedLift.retained_edge_has_saved_five"
  ]
}
TARGET_AUDIT_NAMESPACES = {
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftData": "UniformSixRelaxationProbe.SavedFourSeedLiftData",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009": "UniformSixRelaxationProbe.SavedFourSeedLift",
  "P196.UniformSixRelaxationProbe.SavedFourSeedLift": "UniformSixRelaxationProbe.SavedFourSeedLift"
}
LANE_TARGETS = {
  "cohort": [
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftData",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009",
    "P196.UniformSixRelaxationProbe.SavedFourSeedLift"
  ]
}

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''): h.update(block)
    return h.hexdigest()

def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def atomic(path, value):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n'); temp.replace(path)

def query(args, cwd=REPO): return subprocess.check_output(args, cwd=cwd, text=True).strip()

def imports(source):
    # Every frozen source in this gate uses ordinary single-line headers.
    return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode('utf-8'), re.M)

def run(name, args, out, env, cwd, wall=1210):
    cpu = min(os.sched_getaffinity(0)); log = out / (name + '.log')
    def limits():
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    prior = resource.getrusage(resource.RUSAGE_CHILDREN); start = time.monotonic(); timed_out = False
    with log.open('w') as stream:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                 preexec_fn=limits, start_new_session=True)
        try: child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True; os.killpg(child.pid, signal.SIGKILL); child.wait()
        finally:
            if child.poll() is None: os.killpg(child.pid, signal.SIGKILL); child.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = {'name': name, 'command': args, 'cwd': str(cwd), 'exit_code': child.returncode,
              'wall_timeout': timed_out, 'seconds': time.monotonic() - start,
              'cpu_user_seconds': usage.ru_utime - prior.ru_utime,
              'cpu_system_seconds': usage.ru_stime - prior.ru_stime,
              'max_child_rss_so_far_kib': usage.ru_maxrss, 'cpu_affinity': [cpu],
              'cpu_limit_seconds': 1200, 'wall_limit_seconds': wall,
              'address_space_limit_bytes': 8 * 1024**3, 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
              'LEAN_PATH': env.get('LEAN_PATH'), 'log': str(log), 'log_sha256': sha(log),
              'status': 'passed' if child.returncode == 0 and not timed_out else 'failed'}
    atomic(out / (name + '.json'), result); print(json.dumps(result), flush=True)
    if result['status'] != 'passed': print(log.read_text()[-20000:], flush=True)
    return result

def audit_axioms(text, endpoints):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = [a.strip() for a in body.split(',') if a.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = []
    assert set(found) == set(endpoints), ('Missing endpoint audit', found, endpoints)
    assert all(set(value) <= ALLOWED_AXIOMS for value in found.values())
    return found

def download_pinned_artifact(spec, destination):
    assert not destination.exists(), 'Never overwrite an artifact-recovery attempt'
    url = 'https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/' + str(spec['artifact_id']) + '/zip'
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    request = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308): raise
        location = urllib.parse.urljoin(url, error.headers['Location'])
        assert urllib.parse.urlparse(location).scheme == 'https', 'Non-HTTPS artifact redirect'
        # No credential is included in the redirected request.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=60)
    total = 0
    with response, destination.open('xb') as stream:
        while True:
            block = response.read(1024 * 1024)
            if not block: break
            total += len(block)
            assert total <= spec['zip_bytes'], 'Artifact exceeds its accepted byte count'
            stream.write(block)
    assert total == spec['zip_bytes'] and sha(destination) == spec['zip_sha256']

def verify_input_files(c, payload, generated):
    for member, binding in c['files'].items():
        path = payload / member
        assert path.is_file() and not path.is_symlink()
        assert (binding['bytes'] is None or path.stat().st_size == binding['bytes']) and sha(path) == binding['sha256'], ('Input bytes changed', member)
    for name, binding in c['targets'].items():
        obj = payload / binding['object']
        if name in generated:
            assert obj.is_file() and sha(obj) == generated[name], ('Target object changed', name)
        else: assert not obj.exists(), ('Unexpected pre-existing target', name)
    expected = {binding['object'] for binding in c['modules'].values()}
    expected.update(c['targets'][name]['object'] for name in generated)
    actual = {p.relative_to(payload).as_posix() for p in (payload / 'lib').rglob('*.olean')}
    assert actual == expected, ('Unexpected object import roots', actual ^ expected)

def run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs, execute=run):
    completed = []
    for index, name in enumerate(c['target_order']):
        check_inputs()
        assert completed == c['target_order'][:index]
        assert all(record['targets'][previous]['status'] == 'passed' for previous in completed)
        binding = c['targets'][name]
        assert all(dep in c['modules'] or dep in completed for dep in binding['imports'] if dep.startswith('P196.'))
        source, obj = payload / binding['source'], payload / binding['object']; obj.parent.mkdir(parents=True, exist_ok=True)
        target_receipt = out / ('target-' + str(index) + '.json')
        target = {'status': 'building', 'stage': 'strict_compile', 'module': name,
                  'source': str(source), 'source_sha256': binding['source_sha256'], 'object': str(obj),
                  'endpoints': binding['endpoints'], 'completed_predecessors': list(completed),
                  'predecessor_objects': {previous: generated[previous] for previous in completed}, 'started_utc': utc()}
        record['targets'][name] = target
        def save():
            atomic(target_receipt, target); atomic(receipt, record)
        save()
        try:
            action = execute('strict-build-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)], out, env, payload / 'sources')
            record['actions'].append(action); target['build'] = action
            if obj.exists(): target['object_sha256'] = sha(obj)
            save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Strict compilation failed', name)
            assert obj.is_file() and obj.stat().st_size > 0
            generated[name] = sha(obj); obj.chmod(0o444); target['object_sha256'] = generated[name]
            target['build_axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            target.update(status='strict_build_pass_replay_pending', stage='official_same_object_replay')
            check_inputs(); save()
            action = execute('official-same-object-replay-' + str(index), [str(checker), name], out, env, payload / 'sources')
            record['actions'].append(action); target['replay'] = action
            target['object_unchanged_after_replay'] = sha(obj) == generated[name]; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)
            check_inputs()
            target.update(status='strict_build_and_replay_pass_audit_pending', stage='imported_endpoint_audit')
            audit = out / ('AuditTarget' + str(index) + '.lean')
            audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in binding['endpoints']))
            target['audit_source_sha256'] = sha(audit); save()
            action = execute('audit-imported-endpoints-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', str(audit)], out, env, payload / 'sources')
            record['actions'].append(action); target['endpoint_audit'] = action; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Endpoint audit failed', name)
            target['axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            assert target['axioms'] == target['build_axioms'] and sha(audit) == target['audit_source_sha256']
            check_inputs()
            target.update(status='passed', stage='complete', source_unchanged=True, object_unchanged=True,
                          strict_object_and_replayed_object_identical=True, completed_utc=utc())
            completed.append(name); record['completed_targets'] = list(completed)
        except BaseException as error:
            target.update(status='failed', error=repr(error), completed_utc=utc())
            record['blocked_targets'] = c['target_order'][index + 1:]
            raise
        finally: save()

def validate_plan(c, repo):
    assert c['lane'] in LANE_TARGETS and c['target_order'] == LANE_TARGETS[c['lane']]
    assert set(c['targets']) == set(c['target_order'])
    context_file = repo / c['accepted_context']['path']
    assert sha(context_file) == c['accepted_context']['sha256'] == CONTEXT_SHA
    context = json.loads(context_file.read_text())
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 253
    assert c['artifact']['artifact_id'] == 17797994107
    for member, pin in c['public_files'].items():
        rel = PurePosixPath(member)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = repo / member
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
    ready = set(c['modules'])
    for module in c['target_order']:
        row = c['targets'][module]; source = repo / row['public_source_path']
        assert row['source'] == 'sources/' + module.replace('.', '/') + '.lean'
        assert row['object'] == 'lib/' + module.replace('.', '/') + '.olean'
        assert row['source_sha256'] == TARGET_SOURCE_PINS[module] == sha(source)
        assert source.stat().st_size == row['source_bytes']
        assert imports(source.read_bytes()) == row['imports']
        names = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', source.read_text(), re.M)
        audit_namespace = TARGET_AUDIT_NAMESPACES[module]
        full = [n if n.startswith(audit_namespace + '.')
                else audit_namespace + '.' + n for n in names]
        assert full == row['endpoints'] == TARGET_ENDPOINTS[module]
        assert all(n in ready for n in row['imports'] if n.startswith('P196.'))
        assert module not in ready
        ready.add(module)
    for row in c['modules'].values():
        assert all(n in c['modules'] for n in row['imports'] if n.startswith('P196.'))
        for kind in ['source', 'object']:
            assert c['files'][row[kind]]['sha256'] == row[kind + '_sha256']
    reached = set()
    def visit(name):
        if name in c['targets']:
            for dep in c['targets'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
        else:
            assert name in c['modules']
            if name in reached: return
            reached.add(name)
            for dep in c['modules'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
    for module in c['target_order']: visit(module)
    assert sorted(reached) == c['target_reachable_project_dependencies']
    assert len(reached) == c['target_reachable_project_dependency_count']
    assert c['dependency_compilation_permitted'] is False and c['dependency_replay_repeated'] is False
    assert c['main_mutation_permitted'] is False
    assert sha(repo / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
    assert sha(repo / c['publication_helper']['path']) == PUBLICATION_HELPER_SHA
    assert len(c['interrupted_native_attempts']) == 2
    for item in c['interrupted_native_attempts']:
        assert item['status'] == 'UNKNOWN_UNCOLLECTED'
        assert sha(repo / item['record_path']) == item['record_sha256']

def main():
    lane, out_arg, expected_manifest = sys.argv[1:4]
    assert lane in LANE_TARGETS
    out = Path(out_arg).resolve()
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-saved-four-seed-lift-' + lane)).resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = DIR / ('source_pins_' + lane + '.json')
    receipt = out / 'strict-object-verification.json'
    assert not receipt.exists() and not (out / 'EXECUTION_GUARD.json').exists()
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1', 'A rerun requires a distinct reviewed source attempt'
    record = {'status': 'running', 'started_utc': utc(), 'actions': [], 'targets': {}, 'completed_targets': [],
              'source_commit': os.environ['GITHUB_SHA'], 'branch': os.environ['GITHUB_REF_NAME'],
              'lane': lane, 'dependency_compilation': False, 'dependency_replays_repeated': False,
              'old_receipts_rebound': False, 'graph_query_invocations': 0}
    atomic(receipt, record)
    try:
        assert sha(manifest) == expected_manifest
        c = json.loads(manifest.read_text())
        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
        assert c['lane'] == lane and c['branch'] == os.environ['GITHUB_REF_NAME']
        assert c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA
        assert c['expected_checker_sha256'] == CHECKER_SHA and c['checker_source_commit'] == CHECKER_COMMIT
        assert query(['git', 'rev-parse', 'HEAD']) == os.environ['GITHUB_SHA']
        subprocess.run(['git', 'merge-base', '--is-ancestor', c['original_source_commit'], os.environ['GITHUB_SHA']], cwd=REPO, check=True)
        validate_plan(c, REPO)
        (out / 'source_pins.json').write_bytes(manifest.read_bytes())
        intent = {'status': 'RUNNING', 'invocations': 1, 'lane': lane, 'source_commit': os.environ['GITHUB_SHA'],
                  'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                  'manifest_sha256': expected_manifest, 'controller_sha256': sha(__file__),
                  'started_utc': utc(), 'native_unknown_attempts_preserved': c['interrupted_native_attempts']}
        with (out / 'EXECUTION_GUARD.json').open('x') as f:
            f.write(json.dumps(intent, indent=2) + '\n'); f.flush(); os.fsync(f.fileno())
        atomic(out / 'RUNNING_INTENT.json', intent)
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted253')
        payload, archive_path, recovery, original_unchanged = helper['restore'](
            c, REPO, out, download_pinned_artifact, sha)
        generated = {}
        def check_inputs():
            assert sha(manifest) == expected_manifest and sha(__file__) == c['controller_sha256']
            assert sha(REPO / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
            for module, row in c['targets'].items():
                assert sha(REPO / row['public_source_path']) == TARGET_SOURCE_PINS[module]
            verify_input_files(c, payload, generated)
            original_unchanged()
        check_inputs()
        record.update(manifest_sha256=expected_manifest, modules=c['modules'], target_order=c['target_order'],
                      target_source_bindings=c['targets'], accepted253_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 253, 'input_files': len(c['files']),
               'target_order': c['target_order'], 'initial_reachable': c['target_reachable_project_dependency_count'],
               'source_commit': os.environ['GITHUB_SHA'], 'lane': lane,
               'original_partial_master_preserved': True, 'future_imports_rejected': True})
        atomic(receipt, record)
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        env.pop('GH_TOKEN', None)
        compiler = Path(query(['elan', 'which', 'lean'], REPO / 'lean')); assert sha(compiler) == COMPILER_SHA
        checker_root = REPO / 'lean/.lake/lean4checker'
        if not (checker_root / '.git').exists():
            assert not checker_root.exists(), 'Unexpected nonrepository checker cache'
            checker_root.parent.mkdir(parents=True, exist_ok=True)
            action = run('fetch-official-checker', ['git', 'clone', '--depth', '1', '--branch', 'v4.19.0', 'https://github.com/leanprover/lean4checker', str(checker_root)], out, env, REPO)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert query(['git', 'rev-parse', 'HEAD'], checker_root) == CHECKER_COMMIT
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        assert query(['git', 'remote', 'get-url', 'origin'], checker_root).removesuffix('.git') == 'https://github.com/leanprover/lean4checker'
        checker = checker_root / '.lake/build/bin/lean4checker'
        if not checker.exists():
            action = run('build-official-checker-only', ['lake', 'build', 'lean4checker'], out, env, checker_root)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        env.update(LEAN_PATH=str(payload / 'lib'), LEAN_SYSROOT=str(compiler.parent.parent))
        record.update(compiler=str(compiler), compiler_sha256=sha(compiler), compiler_version=subprocess.check_output([str(compiler), '--version'], cwd=REPO, env=env, text=True).strip(),
                      checker=str(checker), checker_sha256=sha(checker), checker_commit=CHECKER_COMMIT,
                      LEAN_PATH=env['LEAN_PATH'], LEAN_NUM_THREADS='1', single_complete_import_root=True)
        atomic(receipt, record)
        run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        assert sha(compiler) == COMPILER_SHA and sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True); check_inputs()
        record.update(status='passed', completed_utc=utc(), all_input_bytes_unchanged=True,
                      strict_objects_and_replayed_objects_identical=True, scope=c['scope'])
    except BaseException as error:
        record.update(status='failed', completed_utc=utc(), error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        guard = out / 'EXECUTION_GUARD.json'
        if guard.exists():
            state = json.loads(guard.read_text())
            state.update(status='RETURNED_PASS' if record['status'] == 'passed' else 'RETURNED_FAILURE',
                         receipt_sha256=sha(receipt), completed_utc=utc())
            atomic(guard, state)
    print(json.dumps({'status': record['status'], 'lane': lane,
                      'completed_targets': record['completed_targets'], 'receipt_sha256': sha(receipt)}), flush=True)

if __name__ == '__main__': main()
