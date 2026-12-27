from pathlib import Path
import json, hashlib, re
D=Path(__file__).resolve().parent
module='P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor'
name='growing_seventeen_zero_predecessor'
source_path=D/(module.split('.')[-1]+'.lean.txt')
source=source_path.read_text()
start=source.index('theorem '+name+'\n')
stop=source.index(' := by',start)
header=source[start:stop]
parameters=header[len('theorem '+name):]
args=['f','a','F','A','v','hf','hAF','hfg','hfa','hRoom','hSeventeen','hZero']
example='example'+parameters+' := by\n  exact '+module+'.'+name+' '+' '.join(args)+'\n'
audit='import '+module+'\nopen DecimalDigits FoldedDecimal DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\n\n'+example+'\n#print axioms '+module+'.'+name+'\n'
(D/'ImportedAudit.lean.txt').write_text(audit)
def pin(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
solutions=[];tested=0
for x in range(19):
 for y in range(19):
  for z in range(19):
   for low in range(2):
    for farther in range(2):
     tested+=1
     low_p=(x+low)//10;low_s=(y+low_p)//10;low_after=(z+low_s)//10
     back_s=(z+farther)//10;back_p=(y+back_s)//10;back_v=(x+back_p)//10
     out_p=(y+low_p)%10;out_s=(z+low_s)%10
     back_out_v=(x+back_p)%10;back_out_p=(y+back_s)%10
     if out_p+back_out_v!=17 or out_s+back_out_p!=0:continue
     row=dict(f=[x,y,z],low=[low,low_p,low_s,low_after],back=[back_v,back_p,back_s,farther])
     assert [x,y,z]==[7,9,10] and [low_p,low_s,low_after]==[0,0,1] and [back_v,back_p,back_s]==[0,1,1],row
     solutions.append(row)
assert solutions
checks=[('one Foundation import',source.startswith('import P196.Foundations.LychrelDigitSums\n')),('no forbidden proof device',re.search(r'\b(sorry|admit|axiom|native_decide)\b',source) is None),('one public endpoint',len(re.findall(r'^theorem ',source,re.M))==1),('no a v=11 premise','(hEleven' not in header and 'a v=11' not in header),('complete conclusion retained',header.count('backCarry')==3 and 'f (v+2)=10' in header),('all bounded local carry models',len(solutions)>0)]
assert all(v for _,v in checks)
report=dict(schema='p196-seventeen-zero-author-data-v1',status='PASS_DATA_SOURCE_ONLY_NOT_LEAN_VERIFIED',checks=[dict(name=k,pass_=v) for k,v in checks],models_checked=tested,matching_models=solutions,qualification='This finite local model check corroborates the candidate; the universal theorem still requires original Lean compile, replay and full imported audit. No actual196 occurrence or contradiction is claimed.')
(D/'AUTHOR_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
meta=dict(schema='p196-seventeen-zero-complete-endpoints-v1',status='SOURCE_ONLY_NATIVE_PENDING',module=module,source=pin(source),audit=pin(audit),endpoints=[dict(name=name,fully_qualified_name=module+'.'+name,argument_count=len(args),argument_names=args,complete_public_header=header,complete_literal_audit=example)])
(D/'ENDPOINTS.json').write_text(json.dumps(meta,indent=2)+'\n')
proof='''# Growing predecessor of consecutive17,0

Candidate universal statement: for an admissible growing F→A transition with A=F+1, a(v+1)=17 and a(v+2)=0 force f(v),f(v+1),f(v+2)=(7,9,10), together with the specified six carries. No assumption on a(v) is needed.

The accepted next_zero_overflow theorem supplies strict interior room and the two zero outputs. The middle17 sum and the adjacent forward/backward column equations force its forward digit9, the preceding backward digit8, and four carries. The two neighboring column equations then fix f(v)=7 and f(v+2)=10. This refines the surviving middle17 branch of the admitted base11 older-ancestor obstruction. The full actual parent already supplies the required F→A witness.

Status: source-only until the original Lean stages and independent review complete. The bounded local model enumeration is corroboration only. There is no claim that the pattern occurs in orbit196 or settles P196.
'''
(D/'PROOF.md').write_text(proof)
packet=dict(schema='p196-seventeen-zero-source-packet-v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',module=module,source_path=source_path.name,audit_path='ImportedAudit.lean.txt',source=pin(source),audit=pin(audit),endpoint_count=1,argument_counts=[12],prior_verified_obstruction='c46c1be39fc4e9eef53ce55e60642b0687d7bfc0',foundation_source='8a865176625283648a8a20dd2411ed77670eb0a2',novelty_scope='Exact held source and GitHub endpoint/issue search found no prior exact endpoint; Serotine10052 reserves this continuation, not proof of global novelty.',files=[])
for p in [source_path,D/'ImportedAudit.lean.txt',D/'ENDPOINTS.json',D/'AUTHOR_CHECKS.json',D/'PROOF.md',Path(__file__)]:
    b=p.read_bytes();packet['files'].append(dict(path=p.name,**pin(b),content=b.decode()))
(D/'SOURCE_PACKET.json').write_text(json.dumps(packet,indent=2)+'\n')
print(json.dumps(dict(status=packet['status'],source=packet['source'],audit=packet['audit'],packet=pin((D/'SOURCE_PACKET.json').read_bytes()),models_checked=tested,matching_models=len(solutions),checks=len(checks))))
