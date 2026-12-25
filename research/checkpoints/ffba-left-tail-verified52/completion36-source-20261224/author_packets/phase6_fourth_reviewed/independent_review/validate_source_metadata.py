#!/usr/bin/env python3
"""Read text and metadata only; no Lean, object, archive or intake execution."""
from pathlib import Path
import hashlib
import json
import re
import shutil

ROOT = Path('/workspace/scratch/ffba608bf883')
AUTHOR = ROOT / 'provenance/phase6_thirteen_twelve_fourth_pullback_candidate'
OUT = Path(__file__).resolve().parent
CORE = ROOT / 'p196-runtime/root35/original35_acceptance/accepted501_core.json'
LATE_REVIEW = ROOT / 'p196-runtime/cap35/late_join_18ae_review/review.json'
checks = []

def check(name, condition):
    checks.append({'check': name, 'passed': bool(condition)})
    if not condition:
        raise AssertionError(name)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def norm(text):
    return re.sub(r'\s+', '', text)

def header(text, name):
    start = text.index('theorem ' + name)
    end = text.index(' := by', start)
    return text[start:end]

def conclusion(h):
    return h.split(') :', 1)[1].strip()

source_path = AUTHOR / 'RootEightPhaseSixThirteenTwelveFourthPullback.lean'
raw = source_path.read_bytes()
source = raw.decode()
manifest = json.loads((AUTHOR / 'manifest.json').read_bytes())
deps = json.loads((AUTHOR / 'dependency_bindings.json').read_bytes())
core_raw = CORE.read_bytes()
core = json.loads(core_raw)
check('Exact current source SHA256', sha(raw) == '95fb75845d4a38ca8982bbd9b05ba2d196e2969ae0840c453118ff4db94109d5')
check('Exact current source UTF8 bytes', len(raw) == 16215)
check('Exact501 canonical core', sha(core_raw) == '794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
by_module = {r['module']: r for r in core['pairs']}
check('Unique exact501 tuple index', len(by_module) == len(core['pairs']) == 501)
check('Three public endpoints', manifest['endpoint_count'] == len(manifest['endpoints']) == 3)
check('Outside35 scope', manifest['scope'] == 'OUTSIDE_FROZEN_COMPLETION35')
check('Accounting namespace present', 'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in source)
for option in ['autoImplicit false','Elab.async false','maxRecDepth 10000','maxHeartbeats 4000000']:
    check('Exact option ' + option, 'set_option ' + option in source)
for token in ['sorry','admit','native_decide','by_contra']:
    check('No forbidden token ' + token, re.search(r'\b' + token + r'\b', source) is None)
check('No new axioms', re.search(r'^\s*(?:axiom|constant)\b', source, re.M) is None)
check('Exact direct imports', re.findall(r'^import (\S+)',source,re.M) == [
    'P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourthHeads',
    'P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFourteenReverse'])
for row in manifest['files']:
    data = (AUTHOR / row['relative_path']).read_bytes()
    check('Author hash ' + row['relative_path'], sha(data) == row['sha256'])
    check('Author size ' + row['relative_path'], len(data) == row['utf8_bytes'])

accepted_support, pending_support = [], []
for binding in deps['bindings']:
    data = (AUTHOR / binding['snapshot_path']).read_bytes()
    check('Dependency source ' + binding['module'], sha(data) == binding['source_sha256'])
    check('Dependency size ' + binding['module'], len(data) == binding['utf8_bytes'])
    pair = binding['baseline488_pair']
    if pair is not None:
        check('Accepted501 exact tuple ' + binding['module'], by_module[binding['module']] == pair)
        check('Accepted imports ' + binding['module'], re.findall(r'^import (\S+)',data.decode(),re.M) == pair['imports'])
        accepted_support.append(pair)
    else:
        check('Pending source not promoted ' + binding['module'], binding['module'] not in by_module)
        pending_support.append({'module':binding['module'],'source_sha256':binding['source_sha256'],'status':'SOURCE_ONLY_NATIVE_PENDING'})

late = (AUTHOR / 'dependencies/RootEightThirteenTwelveFourthHeads.lean.txt').read_text()
opening = (AUTHOR / 'dependencies/RootEightOpeningThirteenTwelveFront.lean.txt').read_text()
front = (AUTHOR / 'dependencies/RootEightPhaseFourSevenSixteenFront.lean.txt').read_text()
next_head = (AUTHOR / 'dependencies/RootEightPhaseSevenNextHeadBounds.lean.txt').read_text()
reverse = (AUTHOR / 'dependencies/RootEightPhaseSevenFourteenReverse.lean.txt').read_text()
old_header = header(late, 'returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads')
new_header = header(source, 'returning_phase10_twelve_one_phase6_fourth_pullback')
check('Complete old physical result retained as prefix', norm(conclusion(new_header)).startswith(norm(conclusion(old_header)) + '∧'))
open_header = header(opening, 'returning_phase0_seven_thirteen_twelve_complete_front')
start = source.index('abbrev CompleteOpening')
start = source.index(': Prop :=', start) + len(': Prop :=')
end = source.index('\nend PhaseSixThirteenTwelveFourthPullback', start)
check('CompleteOpening is exact original123-field expression', norm(source[start:end]) == norm(conclusion(open_header)))
check('Actual same-F Q7 equation supplied', 'returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7\'' in source)
check('Original same-B late producer call retained', 'Q h R z hz hrow10 V B htrace hs hv' in source)
check('Actual K identified with phase6 triple tail', 'K=(Q 6).tail.tail.tail' in new_header)
check('Actual n identified with phase6 third head', '(Q 6).tail.tail.headD 0=n' in new_header)
check('Terminal4 retained in current raw hypothesis', '(hmap : phase6Residual K n=F++[4])' in source)
check('Tail reverse inlet0 used', 'exitCarry L.reverse 0=1' in source and 'exitCarry F.tail.reverse 0=0' in source)
check('Residual-cons private declaration exact quotient premise', '(hk : (m+a/10)/10=m/10)' in front)
check('Residual-cons macro targets accepted declaration', '`UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons' in next_head)
check('Residual-cons call preserves actual low quotient', 'ffba_next_head_residual_cons L 9 6 (by decide)' in source)
check('Reverse-zero dependency retains full bounded residual', '(hW : bounded (phase6Residual K 9))' in header(reverse,'phase6_nine_complete_reverse_zero'))
check('Current raw uses that exact reverse-zero theorem', 'PhaseSevenFourteenReverse.phase6_nine_complete_reverse_zero\n        L hL hLr hW' in source)
check('Nonempty L from actual reverse carry1', 'simp [hnil,exitCarry] at hLr' in source)
check('Nonempty H from complete residual length', 'have hlength : L.length=H.length' in source and 'List.length_eq_zero_iff.mp hzero' in source)
check('Seven-to-six final row uses actual reverse carry', 'hz.symm.trans h7.2.1' in source)

six = source.split('abbrev SixLinkedFronts',1)[1].split('abbrev SixteenResidual',1)[0].split(':=',1)[1]
seven = late.split('abbrev SevenLinkedFronts',1)[1].split('private theorem scalar_fourth_filter',1)[0].split(':=',1)[1]
six_rows=[norm(x) for x in six.strip().split(' ∨')]
seven_rows=[norm(x) for x in seven.strip().split(' ∨')]
check('Six rows exactly first six prior rows', six_rows == seven_rows[:6] and len(seven_rows)==7)
names = ['phase6_six_fifteen_sixteen_reverse_zero','phase6_opening_late_six_rows','returning_phase10_twelve_one_phase6_fourth_pullback']
check('Exactly three theorem declarations', re.findall(r'^theorem (\S+)',source,re.M) == names)
check('Exactly corresponding audit commands', re.findall(r'^#print axioms (\S+)',source,re.M) == [
    'PhaseSixThirteenTwelveFourthPullback.'+names[0],
    'PhaseSixThirteenTwelveFourthPullback.'+names[1],names[2]])
late_review_raw=LATE_REVIEW.read_bytes()
check('Exact adopted late Cap review',sha(late_review_raw)=='97b313503b1b7427dc89463af2ce2ce80dcb22a151c8f330cc42de1de4a56ebc')
check('Exact adopted opening review',sha((AUTHOR/'adopted_reviews/opening_env_review.json').read_bytes())=='8c44df579da25ec322f1ad0985c3e3a6aa0248306359c1f6da8e00c9575f8951')

physical_body=source[source.index('theorem returning_phase10_twelve_one_phase6_fourth_pullback'):]
late_tuple=re.search(r'obtain ⟨(.*?)⟩ :=\s*returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads',physical_body,re.S).group(1)
opening_tuple=re.search(r'obtain ⟨(.*?)⟩ := hopenCopy',source[source.index('have hopenCopy'):],re.S).group(1)
late_fields=[v.strip() for v in late_tuple.split(',')]
opening_fields=[v.strip() for v in opening_tuple.split(',')]
check('All67 late destructured fields retained',len(late_fields)==67)
check('All123 opening destructured fields retained',len(opening_fields)==123)
check('Exact opening residual projection',opening_fields[115]=='ohnext')
check('Exact opening physical-Q6 projection',opening_fields[118]=='ohQ6')

packet=OUT/'author_packet'
check('Fresh review snapshot directory',not packet.exists())
shutil.copytree(AUTHOR,packet)
(OUT/'adopted_late_cap_review.json').write_bytes(late_review_raw)
support={'accepted501_core_sha256':sha(core_raw),'accepted_support':accepted_support,'pending_support':pending_support,
         'source_status':'SOURCE_ONLY_NATIVE_PENDING','object_bytes_opened':False}
(OUT/'current_dependency_adoption.json').write_text(json.dumps(support,indent=2,sort_keys=True)+'\n')
(OUT/'complete_headers.json').write_text(json.dumps({n:header(source,n) for n in names},indent=2,sort_keys=True)+'\n')
report={'schema':'p196-phase6-thirteen-twelve-fourth-independent-text-validation/v1',
    'status':'PASS_TEXT_SOURCE_METADATA_AND_API_BINDINGS','checks':checks,'check_count':len(checks),
    'execution_context':'LOCAL_PYTHON_STDLIB_TEXT_ONLY','compiler_calls':0,'checker_calls':0,
    'numeric_queries':0,'intake_calls':0,'object_reads':0,'archive_reads':0,'workflow_log_reads':0,
    'remote_calls':0,'accepted_proof_reruns':0}
(OUT/'validation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'source_sha256':sha(raw),'native_proof_status':'PENDING'}))
