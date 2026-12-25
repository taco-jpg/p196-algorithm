from pathlib import Path
import hashlib, importlib.util, json, re

ROOT = Path(__file__).resolve().parent
MOD = 'P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix'
NAME = 'ordinary_nine_prefix_boundary'
ENDPOINT = MOD + '.' + NAME
SOURCE_NAME = 'Q1127161716OrdinaryNinePrefix.lean.txt'
source = (ROOT / SOURCE_NAME).read_text()
def pin(s):
    b = s.encode('utf-8')
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def expr(name, ending):
    return source.split('def '+name,1)[1].split(ending,1)[0].split(' : Prop :=\n',1)[1].strip()
ports = expr('OrdinaryNinePorts', '\n\ndef ')
profile = expr('OrdinaryNineStepProfile', '\n\nprivate theorem ')
declaration = source.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0]
example = 'example\n'+declaration
for old, value in [
    ('OrdinaryNinePorts q L (i+n)', re.sub(r'\bi\b', '(i+n)', ports)),
    ('OrdinaryNineStepProfile q L (i+n)', re.sub(r'\bi\b', '(i+n)', profile)),
    ('OrdinaryNinePorts q L i', ports),
]:
    example = example.replace(old, '('+value+')')
example += ' := by\n  exact '+ENDPOINT+' q L i hq hi0 hg hs0 hz0 hsmall hstart\n'
opens = source.split('namespace '+MOD+'\n',1)[1].split('\ndef OrdinaryNinePorts',1)[0]
header = 'import '+MOD+'\n'+opens+'\n'
audit = header+example+'\n#print axioms '+ENDPOINT+'\n'
metadata = {'module':MOD, 'imports':['P196.Direct196Nongrowth.Q1127161716NineTailStep'],
    'endpoints':[ENDPOINT], 'audit_layout':'batched', 'audit_header':header,
    'type_examples':[example], 'source':pin(source), 'audit':pin(audit),
    'status':'SOURCE_ONLY_SAME_ROW_FINITE_NINE_PREFIX_NATIVE_PENDING'}
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
(ROOT/'ENDPOINTS.json').write_text(json.dumps(metadata,ensure_ascii=False,indent=2)+'\n')
(ROOT/'PREDICATE_EXPANSIONS.json').write_text(json.dumps({'ports':ports,'profile':profile},ensure_ascii=False,indent=2)+'\n')

parent_path = ROOT.parent.parent/'support_recovery_v16/scalar_api_r1_controller/payload/history/nine-tail-baseline/sources/Q1127161716NineTailStep.lean.txt'
parent = parent_path.read_text()
assert pin(parent) == {'bytes':7673,'sha256':'457d555a34859a1a329b0067ac3184f6d34ee19ebd944fbbc735acbcf58b67c4'}
(ROOT/'context').mkdir(exist_ok=True)
(ROOT/'context/Q1127161716NineTailStep.accepted.lean.txt').write_text(parent)
parent_decl = parent.split('theorem growth_two_nongrowths_nine_tail_step',1)[1].split(' := by\n',1)[0]
parent_goal = parent_decl.split(' :\n',1)[1]
parent_goal = re.sub(r'\bt\b','z',parent_goal)
parent_goal = re.sub(r'\br\b','w',parent_goal)
normal = lambda s: re.sub(r'\s+','',s)
assert normal(parent_goal)==normal(profile)

guard_path = ROOT.parent/'q_nine_carry_local_control_r1/lean_source.py'
guard_raw = guard_path.read_text()
assert pin(guard_raw)['sha256']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
(ROOT/'lean_source.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('ordinary_prefix_lexical_guard',guard_path)
guard=importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
checks=[]
def check(name,value):
    checks.append({'name':name,'passed':bool(value)})
check('accepted parent7673/457d source exact',pin(parent)['bytes']==7673)
check('complete accepted point conclusion preserved',normal(parent_goal)==normal(profile))
check('one frozen accepted project import',guard.imports(source)==metadata['imports'])
check('full imported audit imports new target only',guard.imports(audit)==[MOD])
check('source protected lexical guard',not list(guard.banned_matches(guard.strip(source))) and not list(guard.meta_matches(guard.strip(source))))
check('audit protected lexical guard',not list(guard.banned_matches(guard.strip(audit))) and not list(guard.meta_matches(guard.strip(audit))))
check('one public endpoint',len(re.findall(r'^theorem ',source,re.M))==1)
check('one imported full type',len(metadata['type_examples'])==1 and len(re.findall(r'^example\b',audit,re.M))==1)
check('all custom predicates expanded',not re.search(r'\b(?:OrdinaryNinePorts|OrdinaryNineStepProfile)\b',example))
check('accepted point theorem reused through private adapter',source.count('Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step')==1)
check('no scalar division or modulo proof introduced','%10' not in source and '/10' not in source)
check('supplied finite interval retained','(∀ j, i≤j → j<i+n → q j=9)' in declaration)
check('explicit final room','∀ n, i+n<L →' in declaration)
check('complete final ports and profile retained','OrdinaryNinePorts q L (i+n) ∧ OrdinaryNineStepProfile q L (i+n)' in declaration)
check('natural induction retains start row','induction n with' in source and 'hprior := ih' in source)
check('previous upper port uses actual prior upper port','simpa only [hPrevious] using hQB' in source)
check('next point uses accepted adapter','hg hs0 hz0 hNext (hsmall ((i+n)+1) (by omega))' in source)
check('audit canonical renderer exact',audit==header+example.rstrip()+'\n\n#print axioms '+ENDPOINT+'\n')
assert all(c['passed'] for c in checks), checks
report={'schema':'p196-r91-ordinary-nine-prefix-author-checks-v1','status':'PASS_SOURCE_AND_FULL_TYPE_STATIC_CHECKS_NO_NATIVE',
    'checks':checks,'count':len(checks),'source':pin(source),'audit':pin(audit),
    'protected_guard':pin(guard_raw),'native_executions':0,'old_proof_replays':0,'new_acceptances':0}
(ROOT/'AUTHOR_CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
proof='''# SAME-row ordinary nine-prefix transport

Status: source-only; independent review and native verification pending.

The eight initial ports are precisely the previous-nine, Q low, two Q upper, S low/upper, and Z low/upper assumptions of the accepted point theorem. The complete point conclusion is retained as OrdinaryNineStepProfile, with local row letters t/r renamed z/w.

Induct on the supplied prefix length. At zero, apply the accepted theorem to the supplied ports. At a successor, the caller's actual q_(i+n)=9 selects the prior profile's nine arm, giving all next low/upper ports. The next previous-upper cut is the old current-upper cut, not a newly selected carry. Apply the same accepted theorem at i+n+1. Index inequalities follow from explicit final room and i>=1.

The caller supplies the exact finite nine interval. The intended actual attachment starts at i=13 and takes n=x-12, ending at the SAME selected first-four x+1. No actual196 selector or global resolution is claimed.
'''
(ROOT/'PROOF.md').write_text(proof)
files={name:(ROOT/name).read_text() for name in [SOURCE_NAME,'ImportedAudit.lean.txt','ENDPOINTS.json','PREDICATE_EXPANSIONS.json','AUTHOR_CHECKS.json','PROOF.md','build_packet.py','lean_source.py','context/Q1127161716NineTailStep.accepted.lean.txt']}
packet={'schema':'p196-r91-ordinary-nine-prefix-source-packet-v1','status':'SOURCE_ONLY_INDEPENDENT_AND_NATIVE_PENDING',
    'module':MOD,'files':files,'pins':{k:pin(v) for k,v in files.items()},'source':pin(source),'audit':pin(audit),
    'accepted_parent':{'carrier':'2f825906707890c486b59c7330c6a29abd563a71','run':51839744598,'source':pin(parent)},
    'full_public_types':1,'author_checks':len(checks),'native_executions':0}
raw=json.dumps(packet,ensure_ascii=False,indent=2)+'\n'
(ROOT/'SOURCE_PACKET.json').write_text(raw)
print(json.dumps({'source':pin(source),'audit':pin(audit),'packet':pin(raw),'checks':len(checks),'files':len(files)}))
