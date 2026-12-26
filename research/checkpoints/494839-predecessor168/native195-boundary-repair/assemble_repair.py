from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/494839441414/semantic_five_row_timeout_repair')
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,x):
    t=json.dumps(x,ensure_ascii=False,indent=2)+'\n';(P/n).write_text(t);return pin(t)
old=(P/'history/ClockZeroFiveRowBoundaryCompatibility.lean.txt').read_text()
assert pin(old)['git_blob']=='46e30e1454945b9efde5fb4a0336cd9649c03ed2'
marker='/-- Every five-row actual cell supplies one of the finite local assignments.'
pos=old.index(marker);helpers=(P/'PROOF_HELPERS.lean.fragment.txt').read_text()+'\n'
declaration=old.index('theorem edge_cellB\n');start=old.index(':= by\n',declaration)+len(':= by\n')
end=old.index('\n/-- The five consecutive rows',start)
oldbody=old[start:end];newbody=(P/'EDGE_PROOF.lean.fragment.txt').read_text()+'\n'
new=old[:start]+newbody+old[end:];new=new[:pos]+helpers+new[pos:]
assert new.count(helpers)==1 and new.count(newbody)==1
restored=new.replace(helpers,'',1).replace(newbody,oldbody,1);assert restored==old
sp=P/'source/P196/W20ScalarT240/ClockZeroFiveRowBoundaryCompatibility.lean.txt';sp.parent.mkdir(parents=True,exist_ok=True);sp.write_text(new)
public=[]
for name in ['edge_cellB','caps_cellB','caps_closed_impossible']:
    a=old.index('theorem '+name+'\n');b=old.index(':= by',a)
    c=new.index('theorem '+name+'\n');d=new.index(':= by',c)
    assert old[a:b]==new[c:d]
    public.append({'name':name,'full_public_type':old[a:b],'type_pin':pin(old[a:b]),'equal':True})
assert re.findall(r'^import .*$',old,re.M)==re.findall(r'^import .*$',new,re.M)
assert re.findall(r'^set_option .*$',old,re.M)==re.findall(r'^set_option .*$',new,re.M)
assert re.findall(r'^#print axioms .*$',old,re.M)==re.findall(r'^#print axioms .*$',new,re.M)
assert 'omega' not in newbody
delta=save('WHOLE_SOURCE_INVERSE.json',{'schema':'p196-five-row-proof-only-repair-inverse-v1','before':pin(old),'after':pin(new),'operations':[{'kind':'insert_before','anchor':marker,'text':helpers},{'kind':'replace','before':oldbody,'after':newbody}],'whole_inverse_exact':True,'public_types':public,'imports_options_prints_unchanged':True,'old_body_replay_count':0,'query_calls':0,'Lean_invocations':0})
result=save('REPAIR_BINDING.json',{'source':pin(new),'delta':delta,'original_source':pin(old),'original_diagnostic':pin((P/'diagnostics/STDOUT.txt').read_bytes()),'status':'PROOF_ONLY_SOURCE_REPAIR_PENDING_INDEPENDENT_REVIEW_AND_NATIVE','same_maxHeartbeats':4000000,'same_maxRecDepth':10000,'original_final_process_record':'UNAVAILABLE_IN_RECOVERED_LOG','qualification':'The exact stdout establishes deterministic heartbeat errors and downstream missing edge_cellB diagnostics. No final process return code or object acceptance is inferred.','new_private_helpers':5,'public_types_unchanged':3,'proof_structure':'Isolate Nat arithmetic and clocks from the physical-row context; extract lengths/bounds before cell equations; construct the final Boolean relation through a scalar-only lemma.','native_invocations':0,'dependency_replays':0})
print(json.dumps({'source':pin(new),'delta':delta,'binding':result,'public_types':len(public)},indent=2))
