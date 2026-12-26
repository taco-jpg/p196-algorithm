from pathlib import Path
import hashlib,json,re

B=Path(__file__).resolve().parent
W=Path('/workspace/scratch/ab208c869d0b')
MODEL=W/'research_cache/q_four_tail_step/Q1127161716FourTailStep.lean.txt'
model=MODEL.read_text()
def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
helpers=model[model.index('private theorem back_equation'):model.index('private theorem two_nongrowths_small_profile')]
module='P196.Direct196Nongrowth.Q1127161716TwoTailExclusion'
name='growth_two_nongrowths_two_tail_impossible'
header='''import P196.Foundations.LychrelDigitSums

/-! A SAME-row coefficient-two exit cannot have the retained next cuts
and a small third successor at the next interior column. -/
namespace P196.Direct196Nongrowth.Q1127161716TwoTailExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''
scalars='''private theorem delayed_two_lower (v alpha s : Nat)
    (h : s+10*(v/10)=v+2+alpha) : 2≤s := by
  omega

private theorem two_zero_back_small_impossible
    (s beta d z gamma e w : Nat)
    (hsLower : 2≤s)
    (hsBack : 0=(s+beta)/10) (hsLow : d=(s+1)/10)
    (hfirst : z+10*d=2*s+1+beta)
    (hzBack : 0=(z+gamma)/10) (hzLow : e=z/10)
    (hsecond : w+10*e=2*z+gamma) (hsmall : w≤9) : False := by
  have hsLe : s≤9 := by omega
  have hzLe : z≤9 := by omega
  have heZero : e=0 := by omega
  have hzFour : z≤4 := by omega
  by_cases hsNine : s=9
  · have hbetaZero : beta=0 := by omega
    have hdOne : d=1 := by omega
    have hzNine : z=9 := by omega
    omega
  · have hsEight : s≤8 := by omega
    have hdZero : d=0 := by omega
    have hzFive : 5≤z := by omega
    omega

'''
statement='''theorem growth_two_nongrowths_two_tail_impossible
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i) (hi : i<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hprev : q (i-1)=2)
    (hqLow : carry q i=0)
    (hqBackPrev : carry q (L-(i-1))=0)
    (hsLow : carry (nextColumns q L) i=1)
    (hsBack : carry (nextColumns q L) (L+1-i)=0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hzBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i≤9) :
    False'''
proof=''' := by
  let M := L+1
  let s := nextColumns q L
  let z := nextColumns s M
  let w := nextColumns z M
  have hiM : i<M := by dsimp [M]; omega
  change carry s M=0 at hs0
  change carry z M=0 at hz0
  change carry s i=1 at hsLow
  change carry s (M-i)=0 at hsBack
  change carry z i=0 at hzLow
  change carry z (M-i)=0 at hzBack
  change w i≤9 at hsmall
  have wq : nextWidth q L=M := by simp [nextWidth,hg,M]
  have hs : Admissible M s := by
    simpa only [wq] using NormalizationBridge.admissible_next q L hq
  have ws : nextWidth s M=M := by simp [nextWidth,hs0]
  have hz : Admissible M z := by
    simpa only [ws] using NormalizationBridge.admissible_next s M hs
  have qLow : carry q (i+1)=q i/10 := by
    change (q i+carry q i)/10=q i/10
    rw [hqLow,Nat.add_zero]
  have grow := growth_equation q L i hq (by omega) hi hg
  change s i+10*(carry q (i+1)+carry q (L-(i-1)))=
    q i+q (i-1)+carry q i+carry q (L-i) at grow
  rw [qLow,hqBackPrev,hprev,hqLow] at grow
  have sBalance : s i+10*(q i/10)=q i+2+carry q (L-i) := by omega
  have sLower : 2≤s i := delayed_two_lower (q i) (carry q (L-i)) (s i) sBalance
  have sBack := back_equation s M i hs hiM
  rw [hsBack] at sBack
  have sLow : carry s (i+1)=(s i+1)/10 := by
    change (s i+carry s i)/10=(s i+1)/10
    rw [hsLow]
  have first := nongrowth_equation s M i hs hiM hs0
  change z i+10*(carry s (i+1)+carry s (M-i))=
    2*s i+carry s i+carry s (M-(i+1)) at first
  rw [hsBack,hsLow] at first
  have firstBalance : z i+10*carry s (i+1)=2*s i+1+carry s (M-(i+1)) := by omega
  have zBack := back_equation z M i hz hiM
  rw [hzBack] at zBack
  have zLow : carry z (i+1)=z i/10 := by
    change (z i+carry z i)/10=z i/10
    rw [hzLow,Nat.add_zero]
  have second := nongrowth_equation z M i hz hiM hz0
  change w i+10*(carry z (i+1)+carry z (M-i))=
    2*z i+carry z i+carry z (M-(i+1)) at second
  rw [hzBack,hzLow] at second
  have secondBalance : w i+10*carry z (i+1)=2*z i+carry z (M-(i+1)) := by omega
  exact two_zero_back_small_impossible
    (s i) (carry s (M-(i+1))) (carry s (i+1))
    (z i) (carry z (M-(i+1))) (carry z (i+1)) (w i)
    sLower sBack sLow firstBalance zBack zLow secondBalance hsmall
'''
source=header+helpers+scalars+statement+proof+'\n#print axioms '+module+'.'+name+'\n\nend '+module+'\n'
params='q L i hq hi0 hi hg hs0 hz0 hprev hqLow hqBackPrev hsLow hsBack hzLow hzBack hsmall'
example=statement.replace('theorem '+name,'example',1)+' := by\n  exact '+module+'.'+name+' '+params+'\n'
auditHeader='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
axioms='#print axioms '+module+'.'+name+'\n'
audit=auditHeader+example+'\n'+axioms
assert audit==auditHeader+example.rstrip()+'\n\n'+axioms
meta={'schema':'serotine91-two-tail-exclusion-endpoints-v1','status':'SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW','module':module,'endpoints':[module+'.'+name],'audit_layout':'batched','audit_header':auditHeader,'type_examples':[example],'source':{'path':'Q1127161716TwoTailExclusion.lean.txt',**pin(source)},'audit':{'path':'ImportedAudit.lean.txt',**pin(audit)},'imports':['P196.Foundations.LychrelDigitSums'],'scope':'Actual admissible q and its one-growing/two-nongrowing successors at an arbitrary interior column i. Retain q(i-1)=2 and the actual low/reflected carries; prove False from W_i<=9. No actual-orbit occurrence or generic free-bit realization is asserted.'}
provenance={'helpers_exact_from':str(MODEL.relative_to(W)),'model_pin':pin(model),'three_helper_block':pin(helpers),'private_scalar_proof':'Two explicit s=9 versus s<=8 cases; no assignment enumeration.','new_native_runs':0,'foundation_rebuilds':0,'review_status':'PENDING','checked_existing_public_apis':['Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step','Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step','Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction','Q1127161716OrdinaryNinePrefix.ordinary_nine_prefix_boundary','QNineCarryLocalControl.nongrowth_nine_carry_profile','QNineCarryLocalControl.same_growth_predecessor_excludes_12_3_3'],'lookup_limit':'No equivalent next-interior coefficient-two exclusion was found among these held public APIs. This is not a repository-wide uniqueness claim.'}
files={'Q1127161716TwoTailExclusion.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,ensure_ascii=False,indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,ensure_ascii=False,indent=2)+'\n','context/FourTailStep.accepted.lean.txt':model}
checks=[{'name':'three_helpers_byte_exact','pass':helpers in source},{'name':'sole_foundation_import','pass':source.splitlines()[0]=='import P196.Foundations.LychrelDigitSums'},{'name':'one_public_endpoint','pass':len(re.findall(r'^theorem ',source,re.M))==1},{'name':'no_sorry_admit_axiom_declaration','pass':not re.search(r'\b(sorry|admit)\b|^axiom ',source,re.M)},{'name':'complete_type_literal_audit','pass':statement.split(name,1)[1].strip()==example.split('example',1)[1].split(' := by',1)[0].strip()},{'name':'both_audit_renderers_equal','pass':audit==auditHeader+example.rstrip()+'\n\n'+axioms},{'name':'wrap_case_is_explicit','pass':'by_cases hsNine : s=9' in source},{'name':'current_cuts_are_actual','pass':all(x in statement for x in ['carry q','carry (nextColumns q L)','carry (nextColumns (nextColumns q L) (L+1))'])},{'name':'no_public_scalar_bit_parameters','pass':all(x not in statement for x in ['(beta','(gamma','(alpha'])}]
assert all(x['pass'] for x in checks)
files['AUTHOR_CHECKS.json']=json.dumps({'status':'STATIC_PASS_NO_NATIVE','checks':checks,'count':len(checks)},indent=2)+'\n'
for n,s in files.items():
 p=B/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
print(json.dumps({'source':pin(source),'audit':pin(audit),'metadata':pin(files['ENDPOINTS.json']),'static_checks':len(checks)}))
