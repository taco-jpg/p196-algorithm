import hashlib,json,pathlib,re
BASE=pathlib.Path('/home/agent/root64-post173-recovery/equalities51-original-custody/original/r64-eight18-fourteenth-equalities-native')
OUT=pathlib.Path('/home/agent/root64-post173-recovery/fourteenth-unused-repair');OUT.mkdir(parents=True,exist_ok=True)
NAME='OuterElevenTenEightEighteenFourteenthSupport'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
source=(BASE/'lean/P196/Actual196NongrowthAdjacency'/f'{NAME}.lean').read_text();old=source;ops=[]
changes=[('raw_first_fourteen_scalar','hr'),('raw_second_fourteen_scalar','hu'),('eighteen_after_eight','hc'),('third_u15_nine_scalar','hp'),('third_u15_nine_scalar','hP')]
for theorem,var in changes:
 start=source.index('private theorem '+theorem+' ');end=source.index(':=',start);header=source[start:end];needle='('+var+' :';assert header.count(needle)==1
 i=start+header.index(needle)+1;ops.append({'theorem':theorem,'old':var,'new':'_'+var,'offset':i});source=source[:i]+'_'+source[i:]
reverse=source
for op in reversed(ops):
 i=op['offset'];assert reverse[i:i+len(op['new'])]==op['new'];reverse=reverse[:i]+op['old']+reverse[i+len(op['new']):]
assert reverse==old and len(source.encode())==len(old.encode())+5
pub='theorem actual196_0001000_ten_eight_eighteen_fourteenth_support';oldtype=old[old.index(pub):old.index(':=',old.index(pub))];newtype=source[source.index(pub):source.index(':=',source.index(pub))];assert oldtype==newtype
audit=(BASE/'lean/Audits'/f'{NAME}.lean').read_bytes();log=(BASE/'evidence'/f'{NAME}.compile.log').read_bytes();run=(BASE/'evidence/run.json').read_bytes()
assert len(re.findall(r': error: unused variable `[^`]+`',log.decode()))==5
assert len(re.findall(r': error:',log.decode()))==5 and 'sorryAx' not in log.decode()
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','P196':'UNDECIDED','author':'root','original_head':'95bcbef832f8d75b6e41ce50956346c382ade14a','original_custody':'70ef7e33308f10886980d5b094d423002b5f6c9e','original_run':52038092833,'original_job':160900192386,'original_attempt':1,'source':fp(source),'audit':fp(audit),'exact_private_identifier_prefixes':5,'assumptions_removed':0,'mathematical_proof_body_changes':0,'public_type_changed':False,'warning_policy_changed':False,'resource_or_import_changes':0,'native_execution':0,'independent_review':None,'native_acceptance':None,'qualification':'The previous strict compile failed on five unused private parameters. Its final standard axiom output is not native acceptance; there was no object, replay or imported audit. This source-only successor changes exactly five parameter names.'}
files={NAME+'.lean.txt':source.encode(),'FullTypeAudit.lean.txt':audit,'PUBLIC_TYPE.txt':newtype.encode(),'prior/FailedSource.lean.txt':old.encode(),'prior/OriginalCompileFailure.log':log,'prior/OriginalRun.json':run,'REPAIR_OPERATIONS.json':(json.dumps({'schema':1,'operations':ops,'whole_inverse':True},indent=2)+'\n').encode(),'SOURCE_REPAIR_SCOPE.json':(json.dumps(scope,indent=2)+'\n').encode()}
for n,b in files.items():
 p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
(OUT/'BUILD_SOURCE_REPAIR.py').write_bytes(pathlib.Path(__file__).read_bytes())
print(json.dumps({'directory':str(OUT),'source':fp(source),'audit':fp(audit),'operations':ops}))
