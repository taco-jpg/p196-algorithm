from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
MOD='P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore'
NAME='exact_after_four_profiles_force_center_gap'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,v):(ROOT/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
d=json.loads((BASE/'after_first_four/final/HELPER_INPUTS.json').read_text())['defs']
helpers=(BASE/'after_four_center_gap_r1/HELPERS.lean.txt').read_text()
params='''    (e u : Nat → Nat) (A E L j : Nat)
    (he : Admissible E e) (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hLow : carry e (j+1)=1)
    (hOut : AfterFourOutgoingProfile u L (j+1))
    (hEP : AfterFourEProfile e u E (j+1))
    (hHalf : j<A/2)'''
opens='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source='import P196.Foundations.LychrelDigitSums\n\nnamespace '+MOD+'\n'+opens+'\n'
source+=d['outDef']+'\n'+d['eDef']+'\n'+helpers+'\ntheorem '+NAME+'\n'+params+' :\n    j+1<A/2 := by\n'
source+=(ROOT/'PUBLIC_PROOF.lean.txt').read_text()+'\n#print axioms '+NAME+'\n\nend '+MOD+'\n'
expanded=params;expansions=[]
for key,expr in [('outDef','AfterFourOutgoingProfile u L (j+1)'),('eDef','AfterFourEProfile e u E (j+1)')]:
 body=d[key].split(' : Prop :=',1)[1].strip();body=re.sub(r'\bz\b','(j+1)',body)
 assert expanded.count(expr)==1
 expanded=expanded.replace(expr,'('+body+')');expansions.append({'source':expr,'expanded':body})
header='import '+MOD+'\n'+opens+'\n'
example='example\n'+expanded+' :\n    j+1<A/2 := by\n  exact '+MOD+'.'+NAME+' e u A E L j he hAE hEL heg heu hU0 hLow hOut hEP hHalf\n'
audit=header+example+'\n#print axioms '+MOD+'.'+NAME+'\n'
(ROOT/'ElevenSixFourteenAfterFourCenterCore.lean.txt').write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',{'module':MOD,'imports':['P196.Foundations.LychrelDigitSums'],
 'endpoints':[MOD+'.'+NAME],'audit_layout':'batched','audit_header':header,'type_examples':[example],
 'source':pin(source),'audit':pin(audit),'status':'STANDALONE_CORE_SOURCE_NATIVE_PENDING'})
(ROOT/'EXACT_R1_HELPERS.lean.txt').write_text(helpers)
dump('PREDICATE_EXPANSIONS.json',expansions)
dump('PROVENANCE.json',{'source_owner':'7d74474194126fb75705691ac7f5c564053da229',
 'source_directory':'research/checkpoints/serotine91-after-first-four-center-gap-r1-20261224',
 'copied_definitions':{k:pin(d[k]) for k in ['outDef','eDef']},'copied_helpers':pin(helpers),
 'scope':'Exact profile center obstruction extracted from the reviewed first-four proof; only accepted Foundation import. No A-row or actual-orbit premise.',
 'full_imported_example':example,'new_native_executions':0})
files=[]
for p in sorted(ROOT.rglob('*')):
 if p.is_file() and p.name!='SOURCE_PACKET.json':
  s=p.read_text();files.append({'path':p.relative_to(ROOT).as_posix(),'content':s,**pin(s)})
dump('SOURCE_PACKET.json',{'schema':'p196-r91-after-four-center-core-v1','status':'SOURCE_COMPLETE_NATIVE_PENDING',
 'module':MOD,'source':pin(source),'audit':pin(audit),'files':files,'full_public_types':1,'native_executions':0})
print(json.dumps({'source':pin(source),'audit':pin(audit),'packet':pin((ROOT/'SOURCE_PACKET.json').read_text())},indent=2))
