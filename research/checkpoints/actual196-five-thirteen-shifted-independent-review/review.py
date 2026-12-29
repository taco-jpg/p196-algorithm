from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-shifted513-review');I=json.loads((P/'INPUTS.json').read_text());s=I['source'];a=I['audit']
M=json.loads(Path('/tmp/p196-root95-higher-width8-m218-inputs/MANIFEST.json').read_text());providers={r['module']:r for r in M['providers']}
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
checks=[]
def C(name,ok,detail=''):checks.append(dict(id=name,pass_=bool(ok),detail=detail))
module='P196.Actual196NongrowthAdjacency.FiveThirteenShiftedExclusion'
C('whole_source_matches_frozen_author',s==Path('/tmp/p196-shifted513-618/FiveThirteenShiftedExclusion.lean').read_text() and pin(s.encode())['git_blob']=='bf810855fdec70b59de62fdb834ed5390ebdaf67')
C('whole_audit_matches_frozen_author',a==Path('/tmp/p196-shifted513-618/ImportedAudit.lean').read_text() and pin(a.encode())['git_blob']=='b6214b1a0ee1e5d71e3ef67e4db87ca863fbcbc2')
C('sole_accepted_direct_import',re.findall(r'^import (\S+)',s,re.M)==['P196.Actual196FourteenSourceNineReturnSlice08'])
C('exact_namespace','namespace '+module in s)
C('strict_source_options','set_option autoImplicit false' in s and 'set_option Elab.async false' in s)
C('strict_audit_options','set_option autoImplicit false' in a and 'set_option Elab.async false' in a)
C('no_holes_or_custom_axioms',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',s+a))
names=['actual196_two_sixteen_shifted_impossible','actual196_five_thirteen_shifted_impossible'];endpoints=[]
expected=[
'\n    (k W b : Nat) (d : Nat → Nat) (hW : 5 ≤ W) (hb : b < 2)\n    (hcanon : Canonical (orbit 196 k) d W)\n    (hprefix : wordPrefix (columnSum d W) 4 = [2,16,15+2*b,10+5*b]) : False',
'\n    (k W b : Nat) (d : Nat → Nat) (hW : 6 ≤ W) (hb : b < 2)\n    (hcanon : Canonical (orbit 196 k) d W)\n    (hprefix : wordPrefix (columnSum d W) 4 = [5,13,12+4*b,1+10*b]) : False']
for n,t in zip(names,expected):
 raw=re.search(r'^theorem '+n+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip();full=module+'.'+n;args=['k','W','b','d','hW','hb','hcanon','hprefix']
 C(n+'_whole_type',raw==t);C(n+'_whole_imported_example','example'+raw+' := by' in a);C(n+'_all_eight_callers',full+' '+' '.join(args) in a)
 C(n+'_axiom_requests','#print axioms '+full in s and '#print axioms '+full in a)
 endpoints.append(dict(name=full,raw_type=raw,callers=args))
imports={}
selection={'01':['nongrowing_uncons','nongrowing_prefix','growing_four_frame','image_four','short_forward_nongrowing','actual_width_four_positive'],'03':['growing_actual_interior_balance'],'07':['actual_fourteen_eight_middle_impossible'],'08':['actual_one_eight_seven_large_impossible','actual_one_eight_eight_large_impossible']}
for suf,ns in selection.items():
 mod='P196.Actual196FourteenSourceNineReturnSlice'+suf;r=providers[mod];text=Path(r['source']['path']).read_text()
 C(mod+'_literal_accepted_source',all(pin(text.encode())[k]==r['source'][k] for k in ['bytes','sha256','git_blob']))
 interfaces={}
 for n in ns:
  match=re.search(r'^theorem '+n+r'([\s\S]*?)\s*:=',text,re.M)
  C(n+'_accepted_interface_present',match is not None)
  if match:interfaces[n]=match.group(1).rstrip()
 imports[mod]=dict(source=r['source'],object=r['object'],complete_imported_interfaces=interfaces,acceptance=r.get('acceptance'))
for mod,n in [('P196.Actual196BSecondNongrowingRootOneGrowingRestriction','growing_output_bounds'),('P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness','nongrowing_inverse_unique'),('P196.Direct196Overflow.ZeroGapASecondActual','previous_columns')]:
 r=providers[mod];text=Path(r['source']['path']).read_text()
 C(mod+'_literal_accepted_source',all(pin(text.encode())[k]==r['source'][k] for k in ['bytes','sha256','git_blob']))
 match=re.search(r'^theorem '+n+r'([\s\S]*?)\s*:=',text,re.M)
 C(n+'_accepted_interface_present',match is not None)
 imports[mod]=dict(source=r['source'],object=r['object'],complete_imported_interfaces={n:match.group(1).rstrip()},acceptance=r.get('acceptance'))
C('two_same_actual_predecessors',s.count('ZeroGapASecondActual.previous_columns k W d hk hcanon')==2)
C('both_same_width_ng_joins',s.count('have hKW : K = W := by simpa [nextWidth,ho] using hwidth')==2)
C('growing216_first_cell_bound','growing_output_bounds 2 1 16 a z (by decide) hz hy hv' in s)
C('growing216_bound_contradiction',16>2+10)
C('ng216_all_bit_arithmetic',all([1,8,(15+2*b)//2,10+(10+5*b)//2]==[1,8,7+b,15+2*b] for b in range(2)))
C('ng513_all_bit_arithmetic',all([5//2,10+13//2,10+(12+4*b-1)//2,10+(1+10*b-1)//2]==[2,16,15+2*b,10+5*b] for b in range(2)))
C('large_head_one_thresholds',15>=11 and 17>=12)
C('source_width5_derived_in_ng216','(k-1) K 15 e\n      (by omega)' in s and '(k-1) K 17 e\n      (by omega)' in s)
C('arbitrary_fourth_growing513_contract','(hp : wordPrefix (nextColumns q K) 4 = [5,13,12+4*z,v])' in s)
C('growing513_balance_range',all(4<=4+4*b<=8 for b in range(2)))
C('growing513_same_actual_exclusion','(k-1) K (4+4*b) p u e hK (by omega) (by omega) hpbit hubit he hsource' in s)
C('ng513_same_actual_new_helper','actual196_two_sixteen_shifted_impossible (k-1) K b e\n    (by omega) hb he hsource' in s)
C('no_unavailable_contradiction_tactic','by_contra' not in s)
C('no_unresolved_actualState_unqualified','actualState' not in s+a)
R=dict(schema='p196-distinct-whole-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(c['pass_'] for c in checks) else 'REVIEW_HAS_BLOCKERS',reviewer='Root95/Serotine95',source_author='M191/Serotine618',reviewed_commit='b98b201a5db06be5433a62d42708385fe40fa36c',source_author_final='cdc9392c94b87a4a61864047be89b5ab7ccc690d',module=module,source=pin(s.encode()),audit=pin(a.encode()),endpoints=endpoints,raw_public_types={e['name']:e['raw_type'] for e in endpoints},argument_order={e['name']:e['callers'] for e in endpoints},full_source_read=True,full_audit_read=True,full_type_count=2,explicit_caller_argument_count=16,complete_imported_interfaces=imports,checks_passed=sum(c['pass_'] for c in checks),checks_failed=sum(not c['pass_'] for c in checks),checks=checks,source_changed=False,audit_changed=False,native_acceptance=False,observed_axioms=None,findings=['Both endpoints quantify the original actual canonical orbit row; every backward edge uses the one predecessor returned by previous_columns.','The216 growth case contradicts the accepted upper bound on the very first overflow cell; its NG inverse selects18715 or18817 with the actual own-width5 guards.','The513 growth helper generalizes only the unused fourth output; its first three physical cells fall within the accepted fourteen-eight-middle exclusion.','The513 NG branch has the same original width and actual predecessor, permitting the new216 endpoint.','All two full public types and all16 caller arguments are reproduced in the imported audit; native proof compilation and axioms remain to be checked.'],limitations='Independent source/API observations are not Lean acceptance. This review executes no Lean proof, accepted supplier build or replay.',operations=dict(native_invocations=0,accepted_provider_builds=0,accepted_provider_replays=0))
(P/'COMBINED_REVIEW.json').write_text(json.dumps(R,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=R['status'],checks_passed=R['checks_passed'],checks_failed=R['checks_failed'],failed=[c for c in checks if not c['pass_']],report=pin((P/'COMBINED_REVIEW.json').read_bytes())),indent=2))


