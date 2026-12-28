from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent;m='ComplementaryNineSevenPorts'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1 and r['stages'][0]['returncode']==1
h=P/'failed_attempt1';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','build_source.py']:shutil.copy2(P/n,h/n)
s=(P/(m+'.lean')).read_text();a=(P/(m+'Audit.lean')).read_bytes();old=s
ops=[{'before':'    rw [hA0]\n    rfl\n','after':'    have hZero : carry A 0=0 := rfl\n    rw [hA0,hZero]\n    decide\n'}, {'before':'  have match : Matched A V i 0 := ⟨by simpa only [Nat.zero_add] using hAi,hAl⟩\n  have transfer := same_matched_ancestor_transfer A P V i 0 hA hiA hAg hAP (by decide) match\n','after':'  have hMatchedFrame : Matched A V i 0 := ⟨by simpa only [Nat.zero_add] using hAi,hAl⟩\n  have transfer := same_matched_ancestor_transfer A P V i 0 hA hiA hAg hAP (by decide) hMatchedFrame\n'}]
for o in ops:assert s.count(o['before'])==1;s=s.replace(o['before'],o['after'])
back=s
for o in reversed(ops):assert back.count(o['after'])==1;back=back.replace(o['after'],o['before'])
assert back==old
P.joinpath(m+'.lean').write_text(s);assert P.joinpath(m+'Audit.lean').read_bytes()==a
P.joinpath('SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'operations':ops,'complete_inverse':True,'public_headers_and_audit_unchanged':True,'observed_failure':'Explicit carry-zero reduction was missing before closed Nat division, and match was an invalid local identifier. Full original error and sorryAx diagnostic remain archived; no failed object admitted.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a),'prior_failed_seconds':r['stages'][0]['seconds']}))
