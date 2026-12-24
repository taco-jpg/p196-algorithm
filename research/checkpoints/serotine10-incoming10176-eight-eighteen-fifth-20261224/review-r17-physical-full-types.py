from pathlib import Path
import re,json,hashlib,zipfile
root=Path("/tmp/p196-root10-source/research/checkpoints/serotine10-incoming10176-eight-eighteen-fifth-20261224")
source=(root/'sources/Incoming10176EightEighteenFifth.lean.txt').read_text()
audit=(root/'ImportedTypes.lean.txt').read_text()
apis=json.loads((root/'review-r17-api-intake.json').read_bytes())
checks=[]
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def ck(name,condition):
 assert condition,name
 checks.append(name)
def norm(s):return re.sub(r'\s+',' ',s).strip()
ck('source e409 exact',sha(source)=='e40985fee09045bdebe94158c739d187312fb0fc28986d5b0b629b9bf80f30a5')
ck('audit c58f exact',sha(audit)=='c58f0f3b0f71335029df7e9cc94fcf18b0c753fcb3cd95c35b5ba9bd8944c01a')
for name,x in apis.items():
 if 'text' in x:ck('accepted original API bytes '+name,sha(x['text'])==x['expected_sha256'])
with zipfile.ZipFile('/workspace/scratch/8614d5bda595/p196-r17-outer-four-accepted/original-artifact.zip') as z:
 b=z.read(apis['Foundation']['original_member'])
 ck('original Foundation source hash',hashlib.sha256(b).hexdigest()==apis['Foundation']['source_sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
 for key,text in apis['Foundation']['snippets'].items():ck('original Foundation signature '+key,text in b.decode())
names=re.findall(r'^theorem ([A-Za-z0-9_]+)',source,re.M)
ck('exact six public endpoints',len(names)==6)
examples=re.split(r'^example',audit,flags=re.M)[1:]
ck('two definition expansions plus six full type examples',len(examples)==8)
for name,ex in zip(names,examples[2:]):
 h=source.split('theorem '+name,1)[1].split(' := by',1)[0]
 ah=ex.split(':=',1)[0]
 ck('complete header identical '+name,norm(h)==norm(ah))
 ck('same endpoint applied '+name,name in ex.split(':=',1)[1])
for index,pred in enumerate(['EightFifthCases','EighteenFifthCases']):
 body=source.split('def '+pred,1)[1].split(': Prop :=',1)[1].split('private theorem',1)[0].strip()
 rhs=examples[index].split(pred+' q s L =',1)[1].split(':=',1)[0].strip()
 ck('complete actual-cut definition expansion '+pred,rhs.startswith('(') and rhs.endswith(')') and norm(body)==norm(rhs[1:-1]))
ck('only accepted FourthCuts direct import',re.findall(r'^import (.+)$',source,re.M)==['P196.Actual196NongrowthAdjacency.Incoming10176FourthCuts'])
for which,label,low,result in [('eight',8,0,14),('eighteen',18,1,15)]:
 block=source.split('theorem incoming10176_'+which+'_fifth',1)[1].split('/-- The same canonical1000',1)[0]
 ck(which+' original high direction', 'let d := carry q (L-4)' in block and 'let e := carry q (L-1-4)' in block and 'change d = (q 4 + e) / 10 at hguard' in block)
 ck(which+' original transition index4', '(folded_carry_transition q L 4 (by omega) ha.2.2.2.1).2' in block)
 ck(which+' original delay index3', 'folded_delay_update q L 3 (by omega) ha.2.2.2.1' in block and f'extended q L (L-4) = ({label}+d) % 10' in block)
 ck(which+' exact original emission index4', 'folded_emission_overflow q L 4 (by omega) hg' in block)
 ck(which+' low carry actual q',f'carry q 4 = {low}' in block and 'rw [hq3, hcuts.2.1]' in block)
 ck(which+' source symmetry rejects width5 and6','change q 1 = q 3 at hsym' in block and 'change q 2 = q 3 at hsym' in block and 'have hL5 : 5 ≤ L := hf.1' in block)
 ck(which+' same successor adjacency','two_nongrowth_profile_adjacent s (L+1) hs.2.2.1 hs.2.2.2.1\n      h0 h1 hsmall 3' in block)
 ck(which+' known post third value',f'have hs3 : s 3 = {result}' in block)
 ck(which+' explicit Nat certificate transport', 'have hcases :' in block and 'he4.trans hv' in block)
 ck(which+' derived width before fifth-column bound',block.index('have hL7')<block.index('have hxb'))
 can=source.split('theorem canonical_incoming10176_'+which+'_fifth',1)[1].split('/-- Literal',1)[0]
 ck(which+' genuine canonical overflow row','canonical_next_overflow n d L hcan hg' in can)
 ck(which+' original three-nongrowth small-row lemma','canonical_three_nongrowth_small (step n)' in can and '(by simpa only [hqnext] using h2) hpal' in can)
 act=source.split('theorem actual196_incoming10176_'+which+'_fifth',1)[1].split(':= by',1)[1]
 ck(which+' literal original t plus4','show t+4 = (((t+1)+1)+1)+1 by omega, orbit' in act)
ck('two transparent finite certificates',len(re.findall(r'private theorem (?:eight|eighteen)_choices',source))==2 and source.count(':= by\n  decide')==2)
ck('no prohibited proof placeholder or native decision',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source))
result={'status':'SOURCE_API_FULL_TYPE_REVIEW_PASS','source_commit':'008e52cec1b64ba2c56b2526d1f30a77bc284afc','source_sha256':sha(source),'source_bytes':len(source.encode()),'audit_sha256':sha(audit),'audit_bytes':len(audit.encode()),'endpoints':names,'actual_assertions':len(checks),'checks':checks,'native_invocations':0,'strict_compile_passed':False,'official_replay_passed':False,'imported_type_audit_passed':False,'reviewer':'Serotine17 / GPT-6 Astra Pro','scope':'SAME original q and successor s; physical high-carry direction, original low carry, folded index3/4 emission, actual symmetry width7, complete raw/canonical/actual six types. No backward7114 classifier reproof or source edit.'}
(root/'review-r17-physical-full-types.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
