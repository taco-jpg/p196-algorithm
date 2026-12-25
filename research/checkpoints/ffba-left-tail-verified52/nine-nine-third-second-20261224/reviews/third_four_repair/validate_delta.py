#!/usr/bin/env python3
"""Exact text-only repair review. No Lean, checker, object or gate calls."""
from pathlib import Path
import hashlib,json,re,difflib
ROOT=Path('/workspace/scratch/ffba608bf883')
OUT=Path(__file__).parent
OLD=ROOT/'p196-runtime/root41/history/ThirdFour_v1.lean.txt'
NEW=ROOT/'p196-runtime/root40/source/RootEightPhaseNineteenThirdFour.lean'
ATTEMPT=Path('/workspace/library-files/.p196-ffba-runtime39-private/third_four_draft/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseNineteenThirdFour/20261225T210001146895Z')
PREVIOUS=ROOT/'p196-runtime/root40/phase19_third_four_environment_review/review.json'
OLD_SHA='18669186cc61f728787c4c1a41172a9ddffdd82a6959f5bc4fb4e11c5db822aa'
NEW_SHA='1b98a9eff74cefa1a20036312847c061eb955065dd51fc510730a5d4be0ed09d'
LOG_SHA='2d2bb588a75360da6b24740fa337c3ab3573a085a32c0b3bfa960d28315dcd8c'
OLD_LINE='          simp only [List.reverse_cons,exit_append,exitCarry,hvr]\n'
NEW_LINES=('          rw [List.reverse_cons,exit_append]\n'
 '          change (9+exitCarry (v::M).reverse 1)/10=(9+p)/10\n'
 '          rw [hvr]\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode()
checks=[]
def ck(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
a=OLD.read_bytes();b=NEW.read_bytes();at=a.decode();bt=b.decode()
log=(ATTEMPT/'compile.log').read_bytes();receipt=(ATTEMPT/'receipt.json').read_bytes();r=json.loads(receipt)
prev=PREVIOUS.read_bytes();snapshot=(ATTEMPT/'source.lean').read_bytes()
ck('exact original source',sha(a)==OLD_SHA and len(a)==12850)
ck('exact current source',sha(b)==NEW_SHA and len(b)==12908)
ck('original native source snapshot exact',snapshot==a)
ck('original compile log exact',sha(log)==LOG_SHA and len(log)==2453)
ck('original native receipt exact',sha(receipt)=='eec8917d08faf823f7235c7c7f9aa2c696adf981b607ded4d56f3b102f204998')
ck('original receipt source pin',r['source_sha256']==OLD_SHA)
ck('original failed compile, no replay result',r['passed'] is False and len(r['steps'])==1 and r['steps'][0]['name']=='compile' and r['steps'][0]['exit_code']==1)
ck('receipt binds original complete compile log',r['steps'][0]['log_sha256']==LOG_SHA)
ck('single original h9r line',at.count(OLD_LINE)==1)
ck('single replacement block',bt.count(NEW_LINES)==1)
ck('exact forward delta',at.replace(OLD_LINE,NEW_LINES,1)==bt)
ck('exact inverse delta',bt.replace(NEW_LINES,OLD_LINE,1)==at)
ck('58 UTF8 bytes added only',len(b)-len(a)==58)
headers=lambda t:re.findall(r'^(?:private )?theorem [\s\S]*? := by\n',t,re.M)
ck('all three theorem statement headers unchanged',headers(at)==headers(bt) and len(headers(at))==3)
ck('all imports unchanged',re.findall(r'^import .+$',at,re.M)==re.findall(r'^import .+$',bt,re.M))
ck('all options and limits unchanged',re.findall(r'^set_option .+$',at,re.M)==re.findall(r'^set_option .+$',bt,re.M))
ck('both endpoint axiom commands unchanged',re.findall(r'^#print axioms .+$',at,re.M)==re.findall(r'^#print axioms .+$',bt,re.M))
ck('same actual h9r statement',
 'have h9r : exitCarry (9::v::M).reverse 1=(9+p)/10 := by' in at and
 'have h9r : exitCarry (9::v::M).reverse 1=(9+p)/10 := by' in bt)
ck('same preceding actual hvr fact',
 'have hvr : exitCarry (v::M).reverse 1=p := by\n          simp only [List.reverse_cons,exit_append,exitCarry,p,d]' in bt)
ck('reported proof-local failure present',':159:61: error: unsolved goals' in log.decode() and
 '⊢ (9 + (v + exitCarry M.reverse 1) / 10) / 10 = (9 + p) / 10' in log.decode())
ck('one original reported error',log.decode().count(': error:')==1)
ck('prior static review retained exactly',sha(prev)=='37aef6c038848e8c21d425865c218eef95516646870f9c395a2837029b570a0a')
review={
 'status':'PASS_PROOF_LOCAL_REPAIR_SOURCE_AND_API',
 'reviewer':'/root/environment_recovery',
 'original_source':{'path':str(OLD),'sha256':OLD_SHA,'bytes':len(a)},
 'current_source':{'path':str(NEW),'sha256':NEW_SHA,'bytes':len(b)},
 'original_failure':{'attempt':str(ATTEMPT),'receipt_sha256':sha(receipt),'compile_log_sha256':sha(log),
  'compile_exit_code':1,'replay_performed':False,'diagnostic':'h9r unsolved normalization goal; recursive simp expanded the inner carry before hvr matched.'},
 'delta':{'sites':1,'utf8_byte_delta':58,'forward_exact':True,'inverse_exact':True,
  'unchanged':'Every byte outside the one h9r proof replacement, including all theorem statements, imports, options, private alias, physical consumer 和 resource limits.'},
 'findings':[
  'The replacement rewrites the outer reverse-cons/exit-append boundary once, then explicitly keeps exitCarry (v::M).reverse 1 folded. The existing actual hvr rewrites that exact subterm to p; both quotient expressions then coincide.',
  'The inlet remains1 和 the displayed complete suffix remains v::M. No premise, carry value, public conclusion, word boundary or imported API changed.',
  'The original full static review remains historical. It did not detect this tactic-normalization failure; the original native compile log is preserved as the authoritative failure record. The original sorryAx diagnostic is not accepted proof evidence.',
  'The two public statements 和 private scalar statement are byte-identical. The separate SecondSupport consumer therefore retains the same interface. No source change to that consumer or active continuation40 was made.'
 ],
 'corrections_requested':[],
 'validation':{'checks_passed':len(checks),'kind':'text/hash/inverse-delta only'},
 'execution':{'compiler_calls':0,'checker_calls':0,'object_reads':0,'proof_replays':0,'gate_calls':0,'intake_calls':0},
 'status_boundary':'Current repair own native result remains Root-owned; this review did not inspect or execute the active second attempt.'
}
files={
 'review.json':enc(review),
 'validation.json':enc({'status':'PASS','checks':checks,'count':len(checks),'script_sha256':sha(Path(__file__).read_bytes())}),
 'original18669186.lean.txt':a,'current1b98a9ef.lean.txt':b,
 'original_compile.log':log,'original_receipt.json':receipt,'prior_full_source_review.json':prev,
 'exact_delta.diff':''.join(difflib.unified_diff(at.splitlines(True),bt.splitlines(True),fromfile='original18669186',tofile='current1b98a9ef')).encode(),
 'unchanged_headers.json':enc(headers(bt)),
}
for n,bb in files.items():
 with (OUT/n).open('xb') as f:f.write(bb)
 assert (OUT/n).read_bytes()==bb
inv={'files':[{'path':n,'sha256':sha(bb),'bytes':len(bb)} for n,bb in sorted(files.items())],
 'validator':{'path':'validate_delta.py','sha256':sha(Path(__file__).read_bytes()),'bytes':len(Path(__file__).read_bytes())}}
with (OUT/'inventory.json').open('xb') as f:f.write(enc(inv))
print(json.dumps({'status':review['status'],'review':str(OUT/'review.json'),'review_sha256':sha(files['review.json']),
 'review_bytes':len(files['review.json']),'checks':len(checks),'packet_files':len(files)+2,'current_source_sha256':NEW_SHA}))
