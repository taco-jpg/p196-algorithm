from pathlib import Path
import hashlib,json,re
R=Path('research_cache');P=R/'incoming_seventh/revisions/r1'
a=(R/'original_incoming_seventh_074/actual-files/P196/Direct196Nongrowth/ElevenSixFourteenIncomingSeventh.lean').read_text()
b=(P/'ElevenSixFourteenIncomingSeventh.r1.lean.txt').read_text()
checks=[]
def ck(k,v):
 checks.append({'check':k,'pass':bool(v)});assert v,k
def pin(s):return {'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()}
rev=b
for term in ['carry a 6','carry f 6','carry a 7']:
 pattern=r'\n +by_cases hzero : '+re.escape(term)+r' = 0 <;> omega'
 ck('one case split '+term,len(list(re.finditer(pattern,rev)))==1)
 rev=re.sub(pattern,' omega',rev)
ck('three edits reverse exactly',rev==a)
au=(P/'ImportedAudit.lean.txt').read_text()
oldau=(R/'original_incoming_seventh_074/modules/00-ElevenSixFourteenIncomingSeventh/ImportedAudit.lean').read_text()
ck('old source actual hash',pin(a)['sha256']=='7b1a9f9e713b72f9f50d6e6e2225a8325ebb1b32a7a19cfbf8d8c557ab08b482')
ck('new source exact frozen hash',pin(b)=={'bytes':14002,'sha256':'b590a7edbd7b26d1b34a4d85a7cd9be12bf1bf4feeb931782e5e8fb312dab676'})
ck('full audit unchanged',au==oldau and pin(au)['sha256']=='47c8fc6539217dd12888f54a43273162bff48744dbe37d1dcd6332a43e47fb09')
headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem ([A-Za-z0-9_]+)\n(.*?) := by\n',s)
ck('all public and private headers unchanged',headers(a)==headers(b))
ck('both actual wrappers byte identical',a.split('theorem actual196_same_predecessors_seventh',1)[1]==b.split('theorem actual196_same_predecessors_seventh',1)[1])
ck('imports unchanged',re.findall(r'(?m)^import .*$',a)==re.findall(r'(?m)^import .*$',b))
m=json.loads((P/'ENDPOINTS.json').read_text())
ck('full3 metadata unchanged',(P/'ENDPOINTS.json').read_bytes()==(R/'incoming_seventh/ENDPOINTS.json').read_bytes() and len(m['endpoints'])==len(m['type_examples'])==3)
for name in ['aLow6Bound','fLow6Bound','aLow7Bound']:ck('existing binary bound '+name,'have '+name+' := carry_bounded' in a)
log=(R/'original_incoming_seventh_074/modules/00-ElevenSixFourteenIncomingSeventh/evidence/compile.log').read_text()
ck('four actual diagnostics mapped',len(re.findall(r':(?:147|155|178):(?:35|41): error:',log))==4)
ck('actual log exact',pin(log)=={'bytes':4901,'sha256':'787e5de6f7fdd0b3d327e07338fc17f597cc4428ad4bc65c838dae9031065099'})
ck('no proof holes or native evaluation',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',b))
math=[{'site':'a5Fourteen','argument':'alpha0 forces a5<=5 against a5>=7. alpha1 gives a5>=14, reflected beta1, then a5=14.'},{'site':'both f5Cases branches','argument':'Both original f4 branches give x+beta=6+10*alpha, beta=floor((x+gamma)/10). alpha0 gives beta0,x6; alpha1 gives beta1,x15.'},{'site':'output a6 <=7','argument':'10<=a6<=16 and output+10*alpha=a6+1 force alpha1 using output<=9, hence output<=7.'}]
r={'status':'PASS_INDEPENDENT_SOURCE_REPAIR_FULL3_NATIVE_PENDING','reviewer':'root','author':'direct196_frontier','original_failure':{'carrier':'2b24fa8ea97603bfb2bc2fad9f647e83d2978c9c','run':51815605585,'native_executions':1,'accepted':0},'source':pin(b),'audit':pin(au),'checks':checks,'check_count':len(checks),'conditional_mathematical_checks':math,'mathematical_check_count':3,'native_executions_by_reviewer':0,'ref_mutations':0,'scope':'Only three carry splits inside existing proofs. All full types, actual wrappers, imports and metadata retained. Native acceptance remains pending.'}
raw=json.dumps(r,indent=2)+'\n';(P/'root_source_repair_review.json').write_text(raw)
print(json.dumps({'checks':len(checks),'mathematical_checks':3,**pin(raw)}))
