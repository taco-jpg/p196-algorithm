from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
W=Path('/workspace/scratch/ab208c869d0b')
parent=W/'research_cache/swapped_r_nine_run/context/OrdinaryNineExitCenter.lean.txt'
p=parent.read_text()
helper=p[p.index('private theorem ordinary_exit_profile'):p.index('theorem ordinary_nine_exit_center_restriction')]
prefix=W/'research_cache/ordinary_nine_prefix_r1/Q1127161716OrdinaryNinePrefix.lean.txt'
pref=prefix.read_text()
ports=pref[pref.index('def OrdinaryNinePorts'):pref.index('def OrdinaryNineStepProfile')].split(':=',1)[1].strip()
point=pref[pref.index('def OrdinaryNineStepProfile'):pref.index('private theorem step_from_ports')].split(':=',1)[1].strip()
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
module='P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion'
name='ordinary_two_exit_impossible'
statement='''theorem ordinary_two_exit_impossible
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : OrdinaryNinePorts q L j)
    (hpoint : OrdinaryNineStepProfile q L j)
    (htwo : q j=2) : False'''
proof=''' := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  change carry S (L+1)=0 at hs0
  change carry Z (L+1)=0 at hz0
  change nextColumns Z (L+1) (j+1)≤9 at hsmall
  obtain ⟨hprev,hQL,_hQBprev,hQB,hSL,_hSB,hZL,_hZB⟩ := hports
  change carry S j=0 at hSL
  change carry Z j=1 at hZL
  have hNextBacks := hpoint.2.1 htwo
  change carry S (L+1-(j+1))=0 ∧ carry Z (L+1-(j+1))=0 at hNextBacks
  have hOld := ordinary_exit_profile q L j hq hj0 (by omega) hg hs0
    hprev hQL hQB hSL hZL (by omega)
  obtain ⟨hQLNext,hSLNext,_hSAt,_hZAt,hZLFormula,_hBeta⟩ := hOld
  change carry S (j+1)=1 at hSLNext
  have hZLNext : carry Z (j+1)=0 := by
    change carry Z (j+1)=(2*q j+carry S (L+1-(j+1))+1)/10 at hZLFormula
    rw [htwo,hNextBacks.1] at hZLFormula
    exact hZLFormula
  have hIndex : (j+1)-1=j := by omega
  have hPrevious : q ((j+1)-1)=2 := by simpa only [hIndex] using htwo
  have hPreviousBack : carry q (L-((j+1)-1))=0 := by
    simpa only [hIndex] using hQB
  exact Q1127161716TwoTailExclusion.growth_two_nongrowths_two_tail_impossible
    q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack
    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall
'''
source='''import P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
import P196.Direct196Nongrowth.Q1127161716TwoTailExclusion

/-! Reusable SAME-row ordinary coefficient-two exclusion.
The next low cuts are derived from the retained ordinary point, with no new ports. -/
namespace P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''+helper+statement+proof+'\n#print axioms '+module+'.'+name+'\n\nend '+module+'\n'
def expansion(body):return '(\n  let i := j;\n'+body+'\n)'
expanded=statement.replace('theorem '+name,'example',1).replace('OrdinaryNinePorts q L j',expansion(ports)).replace('OrdinaryNineStepProfile q L j',expansion(point))
example=expanded+' := by\n  exact '+module+'.'+name+' q L j hq hj0 hnext hg hs0 hz0 hsmall hports hpoint htwo\n'
auditHeader='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
audit=auditHeader+example+'\n#print axioms '+module+'.'+name+'\n'
assert audit==auditHeader+example.rstrip()+'\n\n#print axioms '+module+'.'+name+'\n'
metadata={'schema':'serotine91-ordinary-two-exit-endpoints-v1','status':'SOURCE_ONLY_INDEPENDENT_REVIEW_PENDING','module':module,'imports':['P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix','P196.Direct196Nongrowth.Q1127161716TwoTailExclusion'],'endpoints':[module+'.'+name],'audit_layout':'batched','audit_header':auditHeader,'type_examples':[example],'source':{'path':'Q1127161716OrdinaryTwoExitExclusion.lean.txt',**pin(source)},'audit':{'path':'ImportedAudit.lean.txt',**pin(audit)}}
provenance={'copied_private_helper':{'path':str(parent.relative_to(W)),**pin(helper)},'accepted_prefix_source':{'path':str(prefix.relative_to(W)),**pin(pref)},'q2_core_packet':'76cb9cdf66c00ee969e87184523df206983b1f61','new_native_runs':0,'claimed_old_recompilations':0,'scope':'SAME q, full ordinary ports and point at j, interior next index, inherited clocks and next W-small. Derive all three next low cuts; return False only under q_j=2.'}
checks=[('private_helper_exact',helper in source),('full_ports_definition_expanded',ports in example),('full_point_definition_expanded',point in example),('no_new_next_low_hypotheses','(hQLNext' not in statement and '(hSLNext' not in statement and '(hZLNext' not in statement),('one_public_endpoint',len(re.findall(r'^theorem ',source,re.M))==1),('sole_new_core_plus_accepted_prefix',source.splitlines()[:2]==['import P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix','import P196.Direct196Nongrowth.Q1127161716TwoTailExclusion']),('no_sorry_or_axiom',not re.search(r'\b(sorry|admit)\b|^axiom ',source,re.M)),('canonical_audit_renderer',audit==auditHeader+example.rstrip()+'\n\n#print axioms '+module+'.'+name+'\n')]
assert all(v for _,v in checks)
proofText='''# Reusable ordinary two-exit bridge

The existing OrdinaryNineStepProfile at q_j=2 supplies the actual reflected S/Z cuts at j+1, both zero. The byte-identical private ordinary_exit_profile from the accepted ordinary center source supplies Q-low(j+1)=0, S-low(j+1)=1, S_j=12 and Z_j=4. Its retained formula gives Z-low(j+1)=0. The current Q-back(j)=0 is exactly the previous reflected cut required at j+1. The new coefficient-two core then applies at the supplied interior index j+1.

Every public row, clock, index and carry is actual. The complete OrdinaryNinePorts and OrdinaryNineStepProfile are expanded in the audit. The statement imports no modified-U5 or actual-orbit source, so the same endpoint is available to U4 callers. It does not discard any other exit value or assert impossibility at a non-interior index.
'''
files={'Q1127161716OrdinaryTwoExitExclusion.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(metadata,ensure_ascii=False,indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,indent=2)+'\n','PROOF.md':proofText,'AUTHOR_CHECKS.json':json.dumps({'status':'STATIC_PASS_NO_NATIVE','count':len(checks),'checks':[{'name':k,'pass':v} for k,v in checks]},indent=2)+'\n','context/OrdinaryNineExitCenter.accepted.lean.txt':p,'context/OrdinaryNinePrefix.accepted.lean.txt':pref}
for n,s in files.items():
 dst=B/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(s)
print(json.dumps({'source':pin(source),'audit':pin(audit),'metadata':pin(files['ENDPOINTS.json']),'checks':len(checks)}))
