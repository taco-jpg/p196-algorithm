from pathlib import Path
import json,shutil,hashlib
P=Path(__file__).resolve().parent;module='SeventeenOneU26OneElevenThirteenElevenExclusion'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
F=P/'failed_attempt2';F.mkdir()
for n in [module+'.lean',module+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','SOURCE_REPAIR_DELTA.json']:
 shutil.copy2(P/n,F/n)
s=(P/(module+'.lean')).read_text();a=(P/(module+'Audit.lean')).read_text()
ops=[
 ('(h : ((11,t0,r0,13,a0,b0,c0),(11,t,r,q,a,b,c)) ∈ AllowedPairs52) :','(h : ((11,t0,r0,13,a0,b0,c0),(11,t,r,q,a,b,c)) ∈ AllowedPairs52) (hq : q=16) :'),
 ('  simp [AllowedPairs52,Prod.mk.injEq] at h\n  omega','  simp [AllowedPairs52,Prod.mk.injEq] at h\n  rcases h with h | h | h <;> omega'),
 ('U 28=11 → Q U L 28=13 → U 29≠11','U 28=11 → Q U L 28=13 → U 29=11 → Q U L 29≠16'),
 ('  intro hU28 hQ28 hU29\n','  intro hU28 hQ28 hU29 hQ29\n'),
 ('  obtain ⟨hT29,hR29,hQ29,hUh30⟩ := selected_pair _ _ _ _ _ _ _ _ _ _ _ hPairs','  obtain ⟨hT29,hR29,_,hUh30⟩ := selected_pair _ _ _ _ _ _ _ _ _ _ _ hPairs hQ29')]
t=s
for x,y in ops:assert t.count(x)==1;t=t.replace(x,y)
u=t
for x,y in reversed(ops):assert u.count(y)==1;u=u.replace(y,x)
assert u==s
aa=a.replace(ops[2][0],ops[2][1]);assert aa!=a
P.joinpath(module+'.lean').write_text(t);P.joinpath(module+'Audit.lean').write_text(aa)
P.joinpath('CORRELATED_SCOPE_CORRECTION.json').write_text(json.dumps({'schema':1,'status':'EXACT_REJECTED_DRAFT_SCOPE_CORRECTION','operations':[{'before':x,'after':y}for x,y in ops],'audit_operation':{'before':ops[2][0],'after':ops[2][1]},'whole_inverse_exact':True,'old_proposed_conclusion':'U28=11,Q28=13 implies U29!=11','corrected_conclusion':'U28=11,Q28=13,U29=11 implies Q29!=16','retained_counterconditions_to_private_selector':['U29/T29/R29/Q29=11/3/7/14, reflected30=0/1/0','U29/T29/R29/Q29=11/3/7/15, reflected30=0/1/1'],'qualification':'The failed drafts never produced an object or a valid theorem. The isolated diagnostic proved that the attempted private projection discarded two rows without evidence. This explicit corrected conditional scope retains both rows; the existing checked52 theorem and all successful suppliers remain unchanged.','first_selector_normalization_did_not_resolve_the_scope_error':True,'full_original_history_hypotheses_unchanged':True,'new_guard':'Q29=16 only within the exact excluded correlated subcase','diagnostic_receipt':'diagnostic_selector/DIAGNOSTIC_RECEIPT.json'},indent=2)+'\n')
scope=json.loads((P/'SOURCE_SCOPE.json').read_text());scope['guards']=['U28=11','Q28=13','U29=11'];scope['conclusion']='Q29!=16';scope['draft_scope_correction']='CORRELATED_SCOPE_CORRECTION.json';P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps(scope,indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
assert not (P/(module+'.olean')).exists()
