#!/usr/bin/env python3
"""Check a complete proof-body replacement and preserve original diagnostics."""
from pathlib import Path
import hashlib,json,re

P=Path(__file__).resolve().parent
checks=[]
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def ck(n,v):
    if not v:raise AssertionError(n)
    checks.append({'check':n,'pass':True})
def save(n,v):(P/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
old=(P/'original/SOURCE.lean.txt').read_text();new=(P/'source/Terminal21IncomingTwoColumnArithmetic.lean.txt').read_text()
stdout=(P/'original/STDOUT.txt').read_bytes();handoff=json.load(open(P/'original/DIAGNOSTIC_HANDOFF.json'))
ck('original whole source',pin(old)=={'git_blob':'fc62dd9d1193453f4311249b62f03ebe32123223','bytes':981,'sha256':'4b0c53e225d32fce2cbcca2d4c483740dd964498b563203c9e4885ba2da670af'})
ck('original whole stdout',pin(stdout)=={'git_blob':'6411f73e7ef5ff4aa401a93ede4359b9c0614016','bytes':744,'sha256':'c1f87379bb71454411810bc24b15a03d203e8d7b989628b1b3e09078e5bd491f'})
ck('exact original diagnostic handoff',pin((P/'original/DIAGNOSTIC_HANDOFF.json').read_bytes())['git_blob']=='a4ffeecacd603f4a177a902cdaff34644da1bfb6')
rows=[r for r in handoff['rows'] if r['module']=='P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic']
ck('sole exact module diagnostic',len(rows)==1 and rows[0]['source']==pin(old) and rows[0]['diagnostic']==pin(stdout))
ck('original final process unknown retained',rows[0]['original_final_process_record']=='UNAVAILABLE_IN_RECOVERED_LOG')
ck('actual original omega error present',b'error: omega could not prove the goal' in stdout)
ck('original sorryAx diagnostic retained',b'depends on axioms: [sorryAx]' in stdout)

marker=' := by\n';tail='\n#print axioms incoming_two_column_correlations\nend W20ScalarT240.Terminal21IncomingTwoColumnArithmetic\n'
ck('one main proof delimiter in original',old.count(marker)==1)
oh,ob=old.split(marker,1);nh,nb=new.split(marker,1)
ck('complete public header unchanged',oh==nh)
ck('complete printed suffix unchanged',old.endswith(tail) and new.endswith(tail))
oldbody=ob[:-len(tail)];newbody=nb[:-len(tail)]
ck('exact failed proof body',oldbody=='  dsimp\n  omega\n')
ck('one entire proof-body forward',old.replace(oldbody,newbody)==new)
ck('one entire proof-body inverse',new.replace(newbody,oldbody)==old)
ck('one original theorem and no new public declaration',re.findall(r'(?m)^(?:theorem|def|axiom) (\w+)',new)==['incoming_two_column_correlations'])
ck('same Std-only import',re.findall(r'(?m)^import (\S+)$',new)==['Std'])
ck('no prohibited proof form',re.search(r'\b(?:sorry|admit|axiom|native_decide|run_tac|eval)\b',new) is None)
ck('unchanged public namespace',re.findall(r'(?m)^namespace (\S+)$',new)==['W20ScalarT240.Terminal21IncomingTwoColumnArithmetic'])
ck('unchanged print',re.findall(r'(?m)^#print axioms (\S+)$',new)==['incoming_two_column_correlations'])
for name in ['ell','h','u','K','x','y']:
    original_line=re.search(r'(?m)^    let '+name+r' := (.+)$',oh).group(1)
    current_line=re.search(r'(?m)^  let '+name+r' := (.+)$',newbody).group(1)
    ck('exact local occurrence '+name,original_line==current_line)
proof_names=['hell','hh','hu','hK','hx','hy','hparity','hcross','hy0','hy18','hxlow','hxhigh','hend0','hend18']
for n in proof_names:ck('explicit correlation proof '+n,re.search(r'(?m)^  have '+n+r' :',newbody) is not None)
ck('complete unchanged conjunction assembled',('  exact ⟨'+','.join(proof_names)+'⟩\n') in newbody)
ck('explicit low-port bit split','have hellbit : ell=0 ∨ ell=1 := by omega' in newbody)
ck('explicit high-port bit split','have hhbit : h=0 ∨ h=1 := by omega' in newbody)
ck('separate zero endpoint uses preceding shared inequality','have hle := hy0 hyzero' in newbody)
ck('separate maximum endpoint uses preceding shared inequality','have hle := hy18 hymax' in newbody)
ck('no new scalar/cell case table','Fin 19' not in new and 'decide +kernel' not in new)

def record(text):
    start=text.index('theorem incoming_two_column_correlations')
    end=text.index('\n#print axioms',start)
    full=text[start:end]
    typ,body=full.split(marker,1)
    ck('complete declaration reconstruction '+pin(text)['git_blob'],typ+marker+body==full)
    return {'name':'incoming_two_column_correlations','module':'P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic',
            'namespace':'W20ScalarT240.Terminal21IncomingTwoColumnArithmetic','source':pin(text),
            'start_byte':len(text[:start].encode()),'end_byte':len(text[:end].encode()),
            'full':full,'type':typ,'delimiter':marker,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)}
or_=record(old);nr=record(new)
ck('full public declaration type pin exact',or_['type_pin']==nr['type_pin'])
save('COMPLETE_API.json',{'schema':'p196-incoming-two-column-arithmetic-repair-api-v1','old':or_,'current':nr,'public_type_unchanged':True,'imports':['Std'],'prints':['W20ScalarT240.Terminal21IncomingTwoColumnArithmetic.incoming_two_column_correlations'],'new_native_status':'NOT_INVOKED'})
save('WHOLE_SOURCE_INVERSE.json',{'schema':'p196-incoming-two-column-arithmetic-proof-body-inverse-v1','before':pin(old),'after':pin(new),'operations':[{'before':oldbody,'after':newbody,'occurrences':1}],'whole_forward_verified':True,'whole_inverse_verified':True,'public_type_pin':nr['type_pin'],'original_stdout':pin(stdout),'old_status':'CONCRETE_ORIGINAL_LEAN_ERROR_DIAGNOSTIC_FINAL_PROCESS_UNAVAILABLE','new_status':'NOT_INVOKED'})
save('AUTHOR_COMPARISON.json',{'schema':'p196-incoming-two-column-arithmetic-repair-comparison-v1','status':'PASS_FULL_SOURCE_TYPE_AND_DIAGNOSTIC_STATIC_CHECKS_ONLY','checks':checks,'count':len(checks),'source':pin(new),'old_source':pin(old),'old_stdout':pin(stdout),'whole_public_type':nr['type'],'whole_old_body':oldbody,'whole_new_body':newbody,'Lean_invocations':0,'query_or_model_calls':0})
save('MANIFEST.json',{'schema':'p196-incoming-two-column-arithmetic-repair-manifest-v1','status':'PROOF_ONLY_SUCCESSOR_INDEPENDENT_PEER_PENDING_NOT_INVOKED','source':pin(new),'prior_source':pin(old),'prior_diagnostic':pin(stdout),'prior_final_process_record':'UNAVAILABLE_IN_RECOVERED_LOG','api':pin((P/'COMPLETE_API.json').read_bytes()),'inverse':pin((P/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'comparison':pin((P/'AUTHOR_COMPARISON.json').read_bytes()),'public_types':1,'prints':1,'imports':['Std'],'prior_finite_group_reruns':0,'new_native_invocations':0})
files=[{'path':str(f.relative_to(P)),**pin(f.read_bytes())} for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
save('INDEX.json',{'schema':'p196-incoming-two-column-arithmetic-repair-index-v1','files':files,'file_count':len(files)})
save('HANDOFF.json',{'schema':'p196-incoming-two-column-arithmetic-repair-handoff-v1','source':pin(new),'old_source':pin(old),'stdout':pin(stdout),'manifest':pin((P/'MANIFEST.json').read_bytes()),'index':pin((P/'INDEX.json').read_bytes()),'api':pin((P/'COMPLETE_API.json').read_bytes()),'inverse':pin((P/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'checks':len(checks),'qualification':'Proof body only; complete public type/imports/print preserved. Original diagnostic proves an elaboration failure, not a fabricated final process outcome. Current source NOT_INVOKED.'})
print(json.dumps({'source':pin(new),'checks':len(checks),'index':pin((P/'INDEX.json').read_bytes()),'handoff':pin((P/'HANDOFF.json').read_bytes())}))
