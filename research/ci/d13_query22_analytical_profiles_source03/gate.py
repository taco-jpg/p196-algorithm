#!/usr/bin/env python3
"""Analytical23 sources only; all342 original accepted pairs remain copy-only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query22_analytical_profiles_source03'
CONTEXT_SHA = 'fa8075c1972ef4ce91bbc7e64fa25c626f992bae49b3e96500310f43d5f208ee'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile": "aafae9f863270f3b581b1305f835d70b36042896de387154ed54dd2e77bffb90",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder": "bfbed69e90831e0d2d801992fcb6e45a641813c7c0b050df66cd4c509c677638",
  "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity": "6405666ee8b375fb09ef87daae04b53bd9af46342d2b3bb95b560295669747a6",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryZero": "054ff037a97303e5b1ba8c61a356e4a8bc84d533cd89d5f308777d680ba92198",
  "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity": "477abb2dce9b59c44c2271f157fb1743443d2ac04f6472b93e824256d78f2222",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar": "f280f1e017b650ae7e0a05110491955d9c4cbeba343f71170b1e9780c9bb55ed",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile": "fb664d648843eba5b98d7927721a2f5c94cc480290c1f3ccca497fd948f77585",
  "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity": "41834e07c859573c6aba4240432dfbd4f412966ce85206bf99589a048baa813f",
  "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary": "64d29f1f934185242c0c1c3dcab9446f7f7740c2a11154da690bbc239ccbe2b8",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam": "2d0989b7ec3aec649eb915734ddce7cda908c5d091ccf1ec6ddb502cb44c7404",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection": "b3091813feb009eec3a62940c9a7c6d1c33c280f337030b611904cbb45e23c6e",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity": "88a9f921757a65dcd13e5f44447af47f1464d0a7f41c673e31d908b3395f1958",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile": "02f4d7cd7513449a83b9d8a83ff11d9841b6f3d0bbe5ab05d931cc2c7ad27579",
  "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary": "daabd44b250dc658efb49a8984f6ab7a3e9e44194473b75bdb0f323d73083744",
  "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement": "dbb9b149401074ea6b72b076281a690542d06fb712f01d144d82e74699172078",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary": "d073427a501521f0f9c9978e6898de1d546fdaa2266d80762236b4e5eee4caf1",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen": "f0968227f9f71a8565e3d7299ea44509155fd80ea6bff3fc2f2172c3351c7fb8",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary": "1ef0300420fe05241936b26965391a4597f6df43e63be1895bc31ec872212074",
  "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded": "9a4741b0a9ac26989e19288f1cfb723668b4e7f9401896a0bd5c9ce5cb53a13c",
  "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary": "8ad601bce8abf2dfc56b5a00cbccb8311cf9b698ed05a6e93ef216c3a2fa440e",
  "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors": "cf7bc152a172151a7febc7d8a04bfd13b3471b84cb7709e2febd7afe635531e0",
  "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded": "09a286d525136026cf7293fab1f6a9090a82fddba6e5659f58c46e2e9a58f7c8",
  "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction": "98fd9faa32ae327da167888f28ac7357a0042ccbadbdbd5649bb13b382bb17b2"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile": [
    "UniformSixRelaxationProbe.Query22SeventhEighthProfile.seventh_eighth_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder": [
    "UniformSixRelaxationProbe.Query22LeftCarryOrder.left_carries_ordered"
  ],
  "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity": [
    "UniformSixRelaxationProbe.Query22LeftSixthRigidity.left_sixth_rigidity",
    "UniformSixRelaxationProbe.Query22LeftSixthRigidity.left_sixth_carry_one"
  ],
  "P196.UniformSixRelaxationProbe.Query22LeftCarryZero": [
    "UniformSixRelaxationProbe.Query22LeftCarryZero.left_fourth_carries_zero"
  ],
  "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity": [
    "UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_profile_at",
    "UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_profile",
    "UniformSixRelaxationProbe.Query22SeamSixthRigidity.seam_sixth_options"
  ],
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar": [
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.eighth_split",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.c9_carry_chain",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.exceptional_ninth_tail",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.ordinary_terminal_thresholds",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_mu0_u0_ninth",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_mu1_u1_ninth",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c4_u0_tail",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c5_u1_tail",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.q9_c4_u1_ninth_carry",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.c9_ninth_range",
    "UniformSixRelaxationProbe.Query22RowsSevenTenScalar.seam_four_branches"
  ],
  "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile": [
    "UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity": [
    "UniformSixRelaxationProbe.Query22LeftBoundaryRigidity.left_boundary_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary": [
    "UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.fields_shifted_tenth_rules",
    "UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.boundary_of_shifted_tenth",
    "UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.fields_eleventh_boundary",
    "UniformSixRelaxationProbe.Query22ShiftedTenthBoundary.first228_eleventh_boundary"
  ],
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam": [
    "UniformSixRelaxationProbe.Query22RowsSevenTenSeam.actual_four_branches",
    "UniformSixRelaxationProbe.Query22RowsSevenTenSeam.no_zero_zero_boundary"
  ],
  "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection": [
    "UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection.seam_three_branches",
    "UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection.ninth_boundary_seam_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity": [
    "UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity_core",
    "UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity"
  ],
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile": [
    "UniformSixRelaxationProbe.Query22NinthOverlapTailProfile.ninth_overlap_tail_profile_core",
    "UniformSixRelaxationProbe.Query22NinthOverlapTailProfile.ninth_overlap_tail_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary": [
    "UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.ninth_tail_zero_zero_excluded",
    "UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.tenth_tail_boundary_core",
    "UniformSixRelaxationProbe.Query22TenthObservedTailBoundary.observed_tenth_tail_boundary"
  ],
  "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement": [
    "UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.tenth_tail_refinement_core",
    "UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.eleventh_tail_boundary_core",
    "UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary": [
    "UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary.right_carry_one_discrete_boundary_core",
    "UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary.observed_right_carry_one_discrete_boundary"
  ],
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen": [
    "UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen.right_carry_one_with_low_ten",
    "UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen.observed_right_carry_one_with_low_ten"
  ],
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary": [
    "UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.right_carry_zero_boundary_core",
    "UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary",
    "UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten",
    "UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_with_low_ten"
  ],
  "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded": [
    "UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded.right_carry_two_modes_core",
    "UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded.observed_right_carry_two_modes"
  ],
  "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary": [
    "UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary.c1_left_eleventh_boundary_core",
    "UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary.observed_c1_left_eleventh_boundary"
  ],
  "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors": [
    "UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.c1_right_eleventh_successors_core",
    "UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.observed_c1_right_eleventh_successors",
    "UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.observed_twelfth_ninth_zero"
  ],
  "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded": [
    "UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded.observed_right_carry_one_excluded",
    "UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded.observed_right_carry_zero"
  ],
  "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction": [
    "UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.row_twelve_seam_boundary",
    "UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.right_carry_zero_seam_restriction_core",
    "UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction"
  ]
}
TARGET_AUDIT_NAMESPACES = {
  "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile": "UniformSixRelaxationProbe.Query22SeventhEighthProfile",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder": "UniformSixRelaxationProbe.Query22LeftCarryOrder",
  "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity": "UniformSixRelaxationProbe.Query22LeftSixthRigidity",
  "P196.UniformSixRelaxationProbe.Query22LeftCarryZero": "UniformSixRelaxationProbe.Query22LeftCarryZero",
  "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity": "UniformSixRelaxationProbe.Query22SeamSixthRigidity",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar": "UniformSixRelaxationProbe.Query22RowsSevenTenScalar",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile": "UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile",
  "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity": "UniformSixRelaxationProbe.Query22LeftBoundaryRigidity",
  "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary": "UniformSixRelaxationProbe.Query22ShiftedTenthBoundary",
  "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam": "UniformSixRelaxationProbe.Query22RowsSevenTenSeam",
  "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection": "UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity": "UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity",
  "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile": "UniformSixRelaxationProbe.Query22NinthOverlapTailProfile",
  "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary": "UniformSixRelaxationProbe.Query22TenthObservedTailBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement": "UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary": "UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen": "UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen",
  "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary": "UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary",
  "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded": "UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded",
  "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary": "UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary",
  "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors": "UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors",
  "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded": "UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded",
  "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction": "UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction"
}
LANE_TARGETS = {
  "chain": [
    "P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile",
    "P196.UniformSixRelaxationProbe.Query22LeftCarryOrder",
    "P196.UniformSixRelaxationProbe.Query22LeftSixthRigidity",
    "P196.UniformSixRelaxationProbe.Query22LeftCarryZero",
    "P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity",
    "P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar",
    "P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile",
    "P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity",
    "P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary",
    "P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam",
    "P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection",
    "P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity",
    "P196.UniformSixRelaxationProbe.Query22NinthOverlapTailProfile",
    "P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary",
    "P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement",
    "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary",
    "P196.UniformSixRelaxationProbe.Query22TenthRightCarryOneLowTen",
    "P196.UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary",
    "P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded",
    "P196.UniformSixRelaxationProbe.Query22C1LeftEleventhBoundary",
    "P196.UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors",
    "P196.UniformSixRelaxationProbe.Query22PositiveRightCarryExcluded",
    "P196.UniformSixRelaxationProbe.Query22RightCarryZeroSeamRestriction"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 342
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
        assert row['audit_namespace'] == TARGET_AUDIT_NAMESPACES[module]
        prefix = TARGET_AUDIT_NAMESPACES[module] + '.'
        full = [n if n.startswith(prefix) else prefix + n for n in names]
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query22-analytical-profiles-source03-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted342')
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
                      target_source_bindings=c['targets'], accepted342_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 342, 'input_files': len(c['files']),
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
