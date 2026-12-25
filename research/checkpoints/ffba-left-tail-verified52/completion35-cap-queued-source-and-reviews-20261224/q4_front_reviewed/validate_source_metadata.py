#!/usr/bin/env python3
"""Independent source-text review; no Lean, object, archive, intake or network calls."""
from pathlib import Path
import hashlib,json,re,shutil
R=Path('/workspace/scratch/ffba608bf883/p196-runtime')
A=R/'cap35/opening_phase4_candidate/packet'
O=Path(__file__).resolve().parent
checks=[]
def check(n,v):
 checks.append({'check':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def header(s,n):
 i=s.index('theorem '+n);return s[i:s.index(':= by',i)].strip()
def concl(h):return h.split(') :',1)[1].strip()
def fields(s):return [x.strip() for x in s.split(',')]
raw=(A/'RootEightOpeningThirteenTwelvePhaseFour.lean').read_bytes();src=raw.decode()
m=json.loads((A/'manifest.json').read_text());d=json.loads((A/'dependency_bindings.json').read_text())
headers=json.loads((A/'all_headers.json').read_text());registry=json.loads((A/'axiom_registry.json').read_text())
contracts=json.loads((A/'complete_api_contracts.json').read_text())
cr=(R/'accepted501-preparation/accepted501_core.json').read_bytes();core=json.loads(cr);by={x['module']:x for x in core['pairs']}
check('Source hash',sha(raw)=='d75586542a0f937f2d24b7e0f3ecf7cb31f055ad11d943550eb53f625b657387')
check('Source bytes',len(raw)==26811)
check('Canonical501 core',sha(cr)=='794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77' and len(by)==501)
check('Exact21 author files',len([p for p in A.rglob('*') if p.is_file()])==21)
for row in m['files']:
 b=(A/row['path']).read_bytes()
 check('Hash '+row['path'],sha(b)==row['sha256'])
 check('Bytes '+row['path'],len(b)==row['utf8_bytes'])
check('Direct imports',re.findall(r'^import (\S+)',src,re.M)==m['direct_imports']==d['direct_imports'])
check('Accounting open','open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge' in src)
for x in ['autoImplicit false','Elab.async false','maxRecDepth 10000','maxHeartbeats 4000000']:
 check('Option '+x,'set_option '+x in src)
for x in ['sorry','admit','native_decide','by_contra','run_tac']:
 check('No '+x,re.search(r'\b'+x+r'\b',src) is None)
check('No new axiom',re.search(r'^\s*(?:axiom|constant)\b',src,re.M) is None)
check('11 headers',len(headers)==11)
for n,row in headers.items():check('Header '+n,src.count(row['header'])==1)
names=['phase4_opening_next_cell','phase3_opening_next_cell','phase2_opening_next_cell','returning_phase0_seven_thirteen_twelve_phase4_front']
check('Four public declarations',re.findall(r'^theorem (\S+)',src,re.M)==names)
check('Four exact audit names',re.findall(r'^#print axioms (\S+)',src,re.M)==['OpeningThirteenTwelvePhaseFour.'+n for n in names[:3]]+names[3:])
check('Four registry endpoints',len(registry['endpoints'])==m['endpoint_count']==4)
for r in registry['endpoints']:check('Registry '+r['name'],r['statement']==headers[r['name']]['header'])
accepted=[]
for pair in d['accepted_api_tuples']:
 b=(A/'support'/(pair['module'].split('.')[-1]+'.lean')).read_bytes()
 check('Accepted tuple '+pair['module'],by[pair['module']]==pair)
 check('Accepted source/imports '+pair['module'],sha(b)==pair['source_sha256'] and re.findall(r'^import (\S+)',b.decode(),re.M)==pair['imports'])
 accepted.append(pair)
p2='P196.UniformCapLeftTailDynamics.RootEightPhaseTwoThreeComplete';b=(A/'support/RootEightPhaseTwoThreeComplete.lean').read_bytes()
check('Actual35 phase2 accepted',sha(b)==by[p2]['source_sha256']=='ec73309ecf7906cc5007cf5fe20003dd9c396959618031be5aed4b3bcb138e9a')
check('Phase2 exact accepted imports',re.findall(r'^import (\S+)',b.decode(),re.M)==by[p2]['imports'])
accepted.append(by[p2])
old=(A/'support/RootEightOpeningThirteenTwelveFront.lean').read_text()
back=(A/'support/RootEightBackwardArithmetic.lean').read_text()
for k,t in [('opening_producer',old),('aligned_private',old),('digit_private',back)]:check('Exact API '+k,contracts[k]['header'] in t)
oh=header(old,'returning_phase0_seven_thirteen_twelve_complete_front');nh=header(src,names[-1])
check('Literal full old result prefix',concl(nh).startswith(concl(oh)+' ∧'))
check('Same supplier once',src.count('returning_phase0_seven_thirteen_twelve_complete_front Q h F7 hrow7')==1)
ob=old[old.index('theorem returning_phase0_seven_thirteen_twelve_complete_front'):]
nb=src[src.index('theorem '+names[-1]):]
ot=re.search(r'exact ⟨(.*?)⟩\s*\n\n#print',ob,re.S).group(1)
nt=re.search(r'obtain ⟨(.*?)⟩ :=\s*returning_phase0_seven_thirteen_twelve_complete_front',nb,re.S).group(1)
ft=re.search(r'exact ⟨(.*?)⟩\s*\n\n#print',nb,re.S).group(1)
check('All123 original fields exact',fields(ot)==fields(nt) and len(fields(ot))==123)
check('Final123 prefix exact',fields(ft)[:123]==fields(ot))
for c in ['D C1 1 10 0','D C1 10 14 1','D C1 5 12 0','D C1 14 16 1','D C1 7 13 0','D C1 16 17 1']:
 check('Nonnine API call '+c,'phase3_fixed_cell_with_tail '+c in src)
for v in [1,5,7]:check('Phase4 scalar d='+str(v),'ffba_opening_phase4_preimage w c '+str(v)+' hw18 hc (by decide)' in src)
for v in [4,8,6,5]:check('Phase2 scalar d='+str(v),'ffba_opening_phase4_preimage s c '+str(v)+' hs18 hc (by decide)' in src)
for t in ['(x=6 ∧ r=16 ∧ s=9 ∧ c=1)','(x=8 ∧ r=17 ∧ ((s=9 ∧ c=0) ∨ s=18))','phase4Residual C1 w=(p::J)++[10]','phase2Residual E1 s=D1++[16]','C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1','exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10','exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10']:
 check('Retained relation '+t,t in src)
for mod in ['RootEightPhaseZeroOneTwoComplete','RootEightOpeningThirteenTwelveFront']:
 check('Pending status '+mod,'P196.UniformCapLeftTailDynamics.'+mod not in by)
check('Fresh snapshot',not (O/'author_packet').exists());shutil.copytree(A,O/'author_packet')
adopt={'accepted501_core_sha256':sha(cr),'accepted_support':accepted,'pending':[d['direct_pending_source'],d['transitive_current_opening_repair']],'author488_metadata_unchanged':True,'actual35_phase2_acceptance_separate':True,'object_reads':0}
(O/'current_dependency_adoption.json').write_text(json.dumps(adopt,indent=2,sort_keys=True)+'\n')
result={'status':'PASS_TEXT_SOURCE_METADATA_AND_API_BINDINGS','check_count':len(checks),'checks':checks,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'intake_calls':0,'object_reads':0,'archive_reads':0,'workflow_log_reads':0,'remote_calls':0}
(O/'validation.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'checks':len(checks),'source_sha256':sha(raw),'native_proof_status':'PENDING'}))
