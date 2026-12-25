#!/usr/bin/env python3
"""Read-only Lean text/hash inspection; writes only this review packet."""
from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/scratch/ffba608bf883')
STAGE=Path('/workspace/library-files/.p196-ffba-runtime39-private/continuation40')
OUT=Path(__file__).parent
SOURCE=ROOT/'p196-runtime/root41/source/RootEightPhaseTwentyThreeNineNineSecond.lean'
SHA='b1453c5467851e6e817fdb6daaa5f48837edd5ebf80471b232f2295f7076c718'
PREVIOUS=ROOT/'p196-runtime/root40/phase19_third_four_environment_review'
CORE_SHA='e26f92131230118a2892686c77cb94c04f2beae79d8183f4b1256de3c3b2ab8b'
PREFIX='P196.UniformCapLeftTailDynamics.'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(o):return (json.dumps(o,indent=2,ensure_ascii=False)+'\n').encode()
checks=[]
def ck(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
b=SOURCE.read_bytes();t=b.decode()
ck('exact current source hash',sha(b)==SHA)
ck('exact current source bytes',len(b)==6689)
core_b=(STAGE/'core516.json').read_bytes()
ck('adopted core516 hash',sha(core_b)==CORE_SHA)
rows={r['module']:r for r in json.loads(core_b)['pairs']}
ck('516 accepted tuples retained',len(rows)==516)
ck('exact direct imports',re.findall(r'^import (.+)$',t,re.M)==[
 PREFIX+'RootEightPhaseNineteenThirdFour',PREFIX+'RootEightPhaseTwentyThreeSixPhysical'])
ck('two public endpoints',re.findall(r'^theorem (\w+)',t,re.M)==[
 'phase23_second_seven_bound_support','returning_nine_nine_second_support'])
ck('one private scalar proof',re.findall(r'^private theorem (\w+)',t,re.M)==['second_scalar'])
ck('advertised two axiom print commands',re.findall(r'^#print axioms (.+)$',t,re.M)==[
 'PhaseTwentyThreeNineNineSecond.phase23_second_seven_bound_support',
 'PhaseTwentyThreeNineNineSecond.returning_nine_nine_second_support'])
ck('no sorry/admit/axiom declarations',re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',t,re.M) is None)
for op in ['set_option autoImplicit false','set_option Elab.async false',
           'set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']:
 ck(op,op in t)
required={
 'actual C suffix inlet1':'let k := exitCarry X.reverse 1',
 'actual aligned suffix inlet0':'let e := exitCarry R.reverse 0',
 'actual Z following suffix inlet0':'let g := exitCarry Y.reverse 0',
 'complete phase24 terminal4':'(hmap : phase24Prefix E=Z++[4])',
 'exact source alignment ports':'(hEform : E=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)',
 'actual target tail outlet premise':'(hztail : exitCarry Z.tail.reverse 0=1)',
 'exact aligned source second':'let t := 2*x+k',
 'exact aligned residual ports':'let R := N152CarrySeparation.NeutralRunInverse.aligned X 0 1',
 'complete aligned prefix':'have hEword : E=13::t::R := by',
 'following outlet binds actual y and g':'have hyc : (y+g)/10=1 := by',
 'shifted map second index':'have hh := congrArg (fun W : List Nat => W.tail.headD 0) hmap',
 'physical extra premise explicit':'(h25tail : exitCarry (Q 25).tail.reverse 0=1)',
 'same Q,V,B arguments':'Q V B htrace hlater h12 h9 h99 hport',
 'same original three traces returned':'exact ⟨htrace,hlater,h23,phase23_second_seven_bound_support',
 'same h23 field extraction':'rcases hcopy with ⟨hC,_,_,_,_,hEform,hE,hmap,hZ,_⟩',
 'x2 boundary fields':'(x=2 → k=1 ∧ y=9 ∧ g=1)',
 'x4 boundary fields':'(x=4 → k=0 ∧ y=12)',
 'x7 conditional boundary fields':'(x=7 → k=0 → y=9 ∧ g=1)',
}
for n,s in required.items():ck(n,s in t)
ck('no invented X/Y nonemptiness',all(s not in t for s in ['X≠[]','Y≠[]','X ≠ []','Y ≠ []']))
pending=(ROOT/'p196-runtime/root40/source/RootEightPhaseNineteenThirdFour.lean').read_bytes()
ck('exact pending prerequisite source',sha(pending)=='18669186cc61f728787c4c1a41172a9ddffdd82a6959f5bc4fb4e11c5db822aa')
previous_review=(PREVIOUS/'review.json').read_bytes()
ck('exact prior independent source review',sha(previous_review)=='37aef6c038848e8c21d425865c218eef95516646870f9c395a2837029b570a0a')
ck('prior review remains source-only',json.loads(previous_review)['status']=='PASS_STATIC_SOURCE_MATHEMATICS_AND_API')
modules=['RootEightPhaseTwentyThreeSixPhysical','RootEightPhaseTwentyFourPhysical',
 'RootEightPhaseTwentyFourPrefix','RootEightPhaseFifteenTwelveNineNineLater']
api={};bindings=[]
for name in modules:
 mod=PREFIX+name;p=STAGE/'lean'/Path(*mod.split('.')).with_suffix('.lean');bb=p.read_bytes();row=rows[mod]
 ck(name+' accepted source hash',sha(bb)==row['source_sha256'])
 ck(name+' exact import order',re.findall(r'^import (.+)$',bb.decode(),re.M)==row['imports'])
 ck(name+' object metadata pin',bool(re.fullmatch('[0-9a-f]{64}',row['object_sha256'])))
 api[name]=bb
 bindings.append({**row,'source_bytes':len(bb),'source_path':str(p),'object_read':False})
raw24=api['RootEightPhaseTwentyFourPrefix'].decode()
trace24=api['RootEightPhaseTwentyFourPhysical'].decode()
ck('phase24 exact low0 and reverse0 definition',
 'List.zipWith (·+·) (digits U 0++[2+exitCarry U 0])\n    ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)' in raw24)
ck('physical trace retains full alignment and terminal',
 'Q 24=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧\n    bounded (Q 24) ∧ phase24Prefix (Q 24)=Q 25++[4]' in trace24)
ck('accepted B999 macro available transitively',
 'macro "ffba_twelve_nine_nine_reverse_digits_cons" : term =>' in api['RootEightPhaseFifteenTwelveNineNineLater'].decode())
headers={}
for n in ['phase23_second_seven_bound_support','returning_nine_nine_second_support']:
 m=re.search(r'^theorem '+n+r'\n[\s\S]*? := by\n',t,re.M)
 ck(n+' complete header',m is not None);headers[n]=m.group(0).removesuffix(' := by\n')
findings=[
 {'topic':'Premise scope','result':'The physical theorem explicitly requires the actual Q25.tail.reverse inlet0 outlet1. This additional premise is preserved as supplied; it is not inferred from an unrelated full-word outlet or claimed unconditionally.'},
 {'topic':'Source suffix and short words','result':'C=[] contradicts head6; singleton C contradicts second≥2. For C=6::x::X, actual k=exitCarry X.reverse1 is bounded, (x+k)/10=0, 和 aligned C1 1=13::(2*x+k)::aligned X0 1. Empty X remains allowed.'},
 {'topic':'Complete phase24 map','result':'The exact accepted phase24 definition has low inlet0, reverse inlet0, high pad1+actual exit, 和 terminal4. The full Z++[4] equation is retained. Z=[] 和 singleton Z are excluded by the actual reverse-tail inlet0 outlet1, so projecting the second cell cannot select the terminal4.'},
 {'topic':'Genuine following carries','result':'e is the actual aligned residual R.reverse inlet0 outlet; g is the actual Z.tail.tail.reverse inlet0 outlet. The actual target outlet is (y+g)/10=1. No inlet1 empty-word convention is incorrectly used for these inlet0 suffixes.'},
 {'topic':'Scalar support','result':'The complete shifted map gives y=(2*x+k+1)%10+3+(2*x+k+e)/10. Together with 2≤x≤7 和 the actual target outlet, this removes x5/6, forces the stated k/y/g boundary at x2, forces k0/y12 at x4, 和 forces y9/g1 in the x7,k0 arm. The x3 和 x7,k1 arms are retained. No realization claim is made.'},
 {'topic':'Physical APIs and retained witnesses','result':'The pending ThirdFour theorem supplies the eight expected fields; B999 supplies Q23.head6 as its tenth field. Exact accepted PhaseTwentyThreeTwentySevenTrace projections supply bounded Q23/Q24/Q25 和 the complete alignment/map. Original Q,V,B, htrace, hlater 和 h23 are returned unchanged, with no new witness selection.'},
 {'topic':'Source status','result':'All153 source lines 和 exact API contracts were inspected. No concrete source correction was identified. ThirdFour is independently source-reviewed but remains native-pending; this dependent theorem remains outside active continuation40.'},
]
review={'status':'PASS_STATIC_SOURCE_MATHEMATICS_AND_API','reviewer':'/root/environment_recovery',
 'source':{'path':str(SOURCE),'module':PREFIX+'RootEightPhaseTwentyThreeNineNineSecond','sha256':SHA,'bytes':len(b),'endpoints':list(headers)},
 'accepted_context':{'core_sha256':CORE_SHA,'accepted_count':516,'adoption_only':True},
 'pending_prerequisite':{'module':PREFIX+'RootEightPhaseNineteenThirdFour','source_sha256':sha(pending),'review_sha256':sha(previous_review),'native_status':'PENDING'},
 'findings':findings,'corrections_requested':[],
 'validation':{'kind':'source-text/hash/metadata only','checks_passed':len(checks)},
 'execution':{'compiler_calls':0,'checker_calls':0,'proof_replays':0,'numeric_searches':0,'object_file_reads':0,'archive_reads':0,'gate_calls':0,'intake_calls':0},
 'status_boundary':'Source-only independent review; own elaboration, replay 和 axiom audit pending. Fixed continuation40 和 all original evidence unchanged.'}
validation={'status':'PASS','checks':checks,'count':len(checks),'source_sha256':SHA,'script_sha256':sha(Path(__file__).read_bytes())}
inp={'candidate':review['source'],'accepted_core_sha256':CORE_SHA,'accepted_apis':bindings,'pending_prerequisite':review['pending_prerequisite'],'prior_base_api_review':str(PREVIOUS/'review.json')}
files={'RootEightPhaseTwentyThreeNineNineSecond.lean':b,'review.json':enc(review),'validation.json':enc(validation),
 'input_bindings.json':enc(inp),'endpoint_headers.json':enc(headers),
 'prerequisite/RootEightPhaseNineteenThirdFour.lean':pending,'prerequisite/third_four_review.json':previous_review}
files.update({'api/'+n+'.lean.txt':bb for n,bb in api.items()})
for n,bb in files.items():
 p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(bb)
 assert p.read_bytes()==bb
inventory={'files':[{'path':n,'sha256':sha(bb),'bytes':len(bb)} for n,bb in sorted(files.items())],
 'validator':{'path':'validate_source.py','sha256':sha(Path(__file__).read_bytes()),'bytes':len(Path(__file__).read_bytes())}}
with (OUT/'inventory.json').open('xb') as f:f.write(enc(inventory))
print(json.dumps({'status':review['status'],'checks':len(checks),'review':str(OUT/'review.json'),
 'review_sha256':sha(files['review.json']),'review_bytes':len(files['review.json']),'packet_files':len(files)+2,'source_sha256':SHA}))
