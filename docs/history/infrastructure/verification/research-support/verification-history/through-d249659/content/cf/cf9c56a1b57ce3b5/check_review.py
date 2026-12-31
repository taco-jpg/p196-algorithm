"""Pure source/API review checks. No Lean, checker, queries, object reads or provider replay."""
from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
AUTHOR=Path('/workspace/library-files/p196-root106-three-three-five-source-5c8c105226cc')
PARENT=Path('/workspace/library-files/p196-root105-six-two-one-peer-repair-5c8c105226cc')
OLDPEER=Path('/workspace/library-files/p196-root105-six-two-one-review-5c8c105226cc')
MODULE='P196.Direct196Overflow.BThreeThreeFiveObstruction'
NS='Direct196Overflow.BThreeThreeFiveObstruction'
PARENTMODULE='P196.Direct196Overflow.BSixTwoOneObstruction'
DONOR='P196.Direct196Overflow.BTenEighteenZeroNineReturn'
names=['actual_three_two_eight_impossible','actual_six_four_seventeen_impossible','actual_three_three_five_impossible','actual_six_six_eleven_impossible','actual_twelve_thirteen_three_impossible']
heads=['3,2,8','6,4,17','3,3,5','6,6,11','12,13,3']
checks=[]
def check(ok,label):
 checks.append(dict(check=label,passed=bool(ok)))
 if not ok:raise AssertionError(label)
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def copy(p,q):
 b=p.read_bytes();q.parent.mkdir(parents=True,exist_ok=True)
 if not q.exists():q.write_bytes(b)
 check(q.read_bytes()==b,'review copy literal '+str(q.relative_to(W)))
def write(name,j):
 p=W/name;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n');return rec(p)
source=(AUTHOR/'BThreeThreeFiveObstruction.lean').read_bytes()
audit=(AUTHOR/'BThreeThreeFiveObstruction.full5.audit.lean').read_bytes()
plan=json.loads((AUTHOR/'dependency_plan.json').read_bytes())
check(dig(source)['git_blob']=='92d5a2360e4a6c0c98270ff6ddb201256ad236eb','selected complete source identity')
check(dig(audit)['git_blob']=='ec1aad24fd0a5b289bdf7d6818b16f4730008c1c','complete full5 audit identity')
check(dig((AUTHOR/'dependency_plan.json').read_bytes())['git_blob']=='65cbef96e2bfc8f02f646ce51d3e533e00531e3d','complete selected plan identity')
amap=json.loads((AUTHOR/'remote_publication.json').read_bytes())
check(dig((AUTHOR/'remote_publication.json').read_bytes())['git_blob']=='2f51c28e04183a9a6b99094ed6eb720390755aec','complete eleven-body author map')
check(len(amap['files'])==11 and len({f['relative_path'] for f in amap['files']})==11,'author payload inventory exact')
for f in amap['files']:
 p=AUTHOR/f['relative_path'];check(dig(p.read_bytes())==norm(f),'author whole-body pin '+f['relative_path'])
 copy(p,W/'input/author'/f['relative_path'])
copy(AUTHOR/'remote_publication.json',W/'input/author/remote_publication.json')
src=source.decode();aud=audit.decode()
printed=''.join('#print axioms '+NS+'.'+n+'\n' for n in names)
rebuilt=''.join(p.read_text() for p in sorted((AUTHOR/'parts').glob('*.lean.txt')))+'\n'+printed+'end '+NS+'\n'
check(rebuilt.encode()==source,'whole source reconstructed from five frozen author parts')
check(re.findall(r'^import (\S+)$',src,re.M)==['Lean',PARENTMODULE],'only declared Lean/pending621 imports')
check(re.findall(r'^theorem (\w+)',src,re.M)==names,'exact five public declarations/order')
check(not re.findall(r'^def (\w+)',src,re.M),'no public predicate definition')
private_names=['three_two_scalar','mode_three_two_eight','mode_six_six_eleven','three_zero_small_impossible','six_zero_small_impossible','twelve_zero_nine_family_impossible']
check(re.findall(r'^private theorem (\w+)',src,re.M)==private_names,'exact six new private proof declarations')
check(not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b',src),'no source admission/custom axiom/native tactic')
check('by_contra' not in src,'no unavailable bare by_contra tactic')
for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 1000000']:
 check(src.count(option)==aud.count(option)==1,'source/audit option '+option)
check(re.findall(r'^#print axioms (\S+)$',src,re.M)==[NS+'.'+n for n in names],'complete source axiom-print inventory')
check(re.findall(r'^#print axioms (\S+)$',aud,re.M)==[NS+'.'+n for n in names],'complete audit axiom-print inventory')
contracts=json.loads((AUTHOR/'public_contracts.json').read_bytes())['full_public_headers']
examples=re.findall(r'^example\s*\n(.*?) :=\n\s*(.*?)\n(?=\n)',aud,re.M|re.S)
check(len(examples)==5,'five full audit examples')
types=[]
for (n,head),(atype,call) in zip(zip(names,heads),examples):
 header=re.search(r'^theorem '+n+r'(.*?) := by',src,re.M|re.S).group(1).strip()
 expected='(t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=['+head+']) : False'
 check(header==expected,'complete exact public type '+n)
 check(atype.strip()==expected and call==n+' t n d can head','complete audit type/application '+n)
 check(contracts[n]=='theorem '+n+'\n    '+header,'author declared public header literal '+n)
 types.append(dict(name=NS+'.'+n,complete_type=header,audit_type=atype.strip(),audit_call=call))
audit_header='import '+MODULE+'\nnamespace '+NS+'\n'+src.split('namespace '+NS+'\n',1)[1].split('open Lean in',1)[0]
expected_audit=audit_header+''.join('example\n    '+t['complete_type']+' :=\n  '+n+' t n d can head\n\n' for n,t in zip(names,types))+printed+'end '+NS+'\n'
check(expected_audit.encode()==audit,'whole audit rebuilt from all five complete headers')
oldplan=json.loads((PARENT/'dependency_plan.json').read_bytes())
check(dig((PARENT/'dependency_plan.json').read_bytes())==norm(plan['parent_source_plan']),'exact selected621 parent plan pin')
copy(PARENT/'dependency_plan.json',W/'input/parent/dependency_plan.json')
copy(PARENT/'BSixTwoOneObstruction.lean',W/'input/parent/BSixTwoOneObstruction.lean')
copy(PARENT/'BSixTwoOneObstruction.full4.audit.lean',W/'input/parent/BSixTwoOneObstruction.full4.audit.lean')
check(plan['accepted_providers']==oldplan['providers'],'whole old124 accepted table literal')
for n,r in oldplan['providers'].items():check(plan['accepted_providers'][n]==r,'unchanged qualified provider record '+n)
check(plan['pending_providers']=={PARENTMODULE:oldplan['target']},'only complete pending621 parent row')
check(plan['status']=='SOURCE_ONLY_UNCOMPILED_PENDING_621_PARENT','uncompiled/pending status retained')
check((plan['accepted_provider_count'],plan['pending_provider_count'],plan['total_predecessors'],plan['node_count'])==(124,1,125,126),'exact124+pending621+target graph counts')
check(plan['graph']==dict(oldplan['graph'],**{MODULE:['Lean',PARENTMODULE]}),'whole inherited graph plus only new target')
check(plan['topological_order']==oldplan['topological_order']+[MODULE],'whole inherited order plus new target')
seen=set();external=set()
for n in plan['topological_order']:
 deps=plan['graph'][n]
 check(n not in seen and all(d in seen or d in ['Lean','Std'] for d in deps),'acyclic exact topological position '+n)
 seen.add(n);external|={d for d in deps if d in ['Lean','Std']}
reachable=set()
def visit(n):
 if n in ['Lean','Std'] or n in reachable:return
 reachable.add(n)
 for d in plan['graph'][n]:visit(d)
visit(MODULE)
check(reachable==seen==set(plan['graph']) and len(seen)==126 and external=={'Lean','Std'},'minimal exact126-node reachability and external roots')
check(all(plan[k]==0 for k in ['native_actions','accepted_provider_rebuilds','accepted_provider_replays']),'no proof action claimed by source plan')
pm=json.loads((OLDPEER/'path_map.json').read_bytes());pr=json.loads((OLDPEER/'review.json').read_bytes())
check(dig((OLDPEER/'path_map.json').read_bytes())['git_blob']=='96693022a141480f0c3f796cb0ec3381e37071a5','exact independent old124/621 source peer')
check((pm['passed'],pm['failed'],pm['assessment_count'],pm['unresolved_findings'])==(961,0,24,0),'completed inherited independent peer scope')
check(norm(pm['source'])==norm(oldplan['target']['source']) and norm(pm['selected_source_plan'])==dig((PARENT/'dependency_plan.json').read_bytes()),'peer binds exact selected parent and table')
for f in pm['files']:
 p=OLDPEER/f['relative_path'];check(dig(p.read_bytes())==norm(f),'retained whole old peer payload '+f['relative_path'])
 copy(p,W/'reference/old124_peer'/f['relative_path'])
copy(OLDPEER/'path_map.json',W/'reference/old124_peer/path_map.json')
check(pr['provider_count']==124 and pr['graph_count']==125 and pr['original_authority_source_object_import_joins']==124,'inherited qualified124 authority join')
check(pr['historical_boundaries']['original_historical_gate_count']==3 and pr['historical_boundaries']['historical_wall_seconds']==1210,'original historical three-gate/1210 qualification')
check(pr['historical_boundaries']['new_fourth_historical_gate_imputed'] is False and pr['historical_boundaries']['canonical_adoption_imputed'] is False,'no historical gate/adoption upgrade')
check(pr['portable_recovery_qualification']['349_original_raw_records']=='LOST_NOT_RECONSTRUCTED','historical349 missing raw records remain qualified')
sources={};suppliers=[]
def getsource(module):
 if module not in sources:
  row=oldplan['target'] if module==PARENTMODULE else plan['accepted_providers'][module]
  p=Path(row['source']['path']);b=p.read_bytes();check(dig(b)==norm(row['source']),'actually used complete supplier source pin '+module)
  sources[module]=(row,b.decode())
 return sources[module]
def declaration(module,name,private,namespace):
 row,s=getsource(module)
 hits=list(re.finditer(r'^(private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M))
 check(len(hits)==1,'unique supplier declaration '+module+'.'+name)
 m=hits[0];check(bool(m.group(1))==private,'public/private supplier scope '+module+'.'+name)
 check('namespace '+namespace+'\n' in s[:m.start()],'defining namespace '+module+'.'+name)
 tail=s[m.start():];n=re.search(r'\n(?=(?:private )?(?:theorem|def|inductive|structure|macro|namespace)\b|end(?: |\n))',tail[1:])
 body=tail[:n.start()+1] if n else tail
 header=body.split(' := by',1)[0]
 suppliers.append(dict(module=module,name=namespace+'.'+name,private=private,complete_source=norm(row['source']),header=header,complete_declaration=body,new_mathematical_credit=0))
 return body
alias_names={'chainCell':'ng_cell','chainInverse':'ng_old_inverse','chainZeroZero':'ng_zero_zero_zero','chainZeroOne':'ng_zero_one_zero','chainNineBit':'ng_zero_zero_nine_bit','chainPrefixFour':'prefix_three_four','chainRoomFive':'actual_room_five_of_three','chainLowSecondMode':'low_second_nongrowing'}
aliases=re.findall(r'macro "(\w+)" : term => pure \(mkIdent \(mkPrivateNameCore\s+`([A-Za-z0-9_.]+)\s+`([A-Za-z0-9_.]+)\)\)',src)
check(len(aliases)==8,'eight direct official private-name aliases; no helper proof copies')
for alias,module,name in aliases:
 target_module=PARENTMODULE if alias=='chainLowSecondMode' else DONOR
 namespace=target_module.removeprefix('P196.')
 check(module==target_module and name==namespace+'.'+alias_names[alias],'exact private defining-module/name pair '+alias)
 declaration(module,alias_names[alias],True,namespace)
declaration(DONOR,'NgCell',True,'Direct196Overflow.BTenEighteenZeroNineReturn')
declaration(DONOR,'actual_width_at_least_three',True,'Direct196Overflow.BTenEighteenZeroNineReturn')
public_groups=[('P196.Actual196FourteenSourceNineReturnSlice01','Actual196FourteenSourceNineReturnSlice',['prefix_three','image_four','actual_width_four_positive','short_forward_nongrowing','growing_four_frame','actual_one_large_impossible']),('P196.Actual196FourteenSourceNineReturnSlice05','Actual196FourteenSourceNineReturnSlice',['growing_equal_balance']),('P196.Actual196FourteenSourceEighteenZeroReturnStructure','Actual196FourteenSourceEighteenZeroReturn',['overflow_uncons','overflow_three_view','actual_nongrowing_four_relation']),('P196.Actual196FourteenSourceEighteenZeroReturnSourceForms','Actual196FourteenSourceEighteenZeroReturn',['mode_twelve_four','mode_small_zero_four']),('P196.Actual196BSecondNongrowingRootOneGrowingRestriction','Actual196BSecondNongrowingRootOneGrowingRestriction',['growing_output_bounds','growing_source_balance']),('P196.Actual196FourteenSourceEighteenZeroRestriction','Actual196FourteenSourceEighteenZeroRestriction',['actual_one_ten_small_impossible']),('P196.Direct196Overflow.ZeroGapASecondActual','Direct196Overflow.ZeroGapASecondActual',['previous_columns'])]
for module,namespace,decls in public_groups:
 for name in decls:declaration(module,name,False,namespace)
oldcontracts=json.loads((OLDPEER/'supplier_contracts.json').read_bytes())
official=oldcontracts['official_source'].encode();check(dig(official)==norm(oldcontracts['official_private_name']),'exact official4.19 private-name source retained')
check('Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in official.decode(),'official private-name construction matches exact aliases')
check(src.count('actual_nongrowing_four_relation t n ')==7,'seven independent NG actual-row supplier applications')
check(src.count('ZeroGapASecondActual.previous_columns t n d positive can')==1,'335 selects one generic predecessor')
check(src.count('chainRoomFive t n ')==5,'all five public entries derive room internally')
check('(room : 5≤n)' in src.split('private theorem three_zero_small_impossible',1)[1].split(' := by',1)[0],'301/303 helper own-width premise explicit')
check('(room : 5≤n)' in src.split('private theorem six_zero_small_impossible',1)[1].split(' := by',1)[0],'602/607 helper own-width premise explicit')
check('show R-1-1=2 by omega' in src and '9*a' in src and '5+9*b' in src,'335 growing width4 reflection retained')
check('change (0+9*a+b)/10=a at sourceReverse' in src,'physical reverse carry supplies a<=b')
check('simpa only [Aeq,Nat.zero_add] using reverse1' in src and 'simpa only [Alow,Aeq,Nat.zero_add] using emission2' in src,'both zero-add API bridges explicit')
check('chainNineBit _ _ _ a abit cell1' in src,'zero/nine second cell uses exact dedicated accepted supplier')
check('by_cases zero : carry q R=0' in src,'335 both modes considered before actual exclusion')
check(src.count('fun xs : List Nat => xs.getD')==src.count('congrArg')==30,'all thirty direct getD projections explicitly typed')
check((AUTHOR/'BThreeThreeFiveObstruction.lean').read_bytes()==source and (AUTHOR/'BThreeThreeFiveObstruction.full5.audit.lean').read_bytes()==audit,'candidate source/audit unchanged after review reads')
write('public_types.json',dict(schema='p196.335.full5-types.v1',types=types))
write('supplier_contracts.json',dict(schema='p196.335.exact-used-supplier-contracts.v1',contracts=suppliers,official_private_name=oldcontracts['official_private_name'],official_source=oldcontracts['official_source'],complete_used_sources=len(sources),old124_source_graph_reused_from_peer='96693022a141480f0c3f796cb0ec3381e37071a5',accepted_proof_rechecks=0))
write('checks.json',dict(status='PASS',passed=len(checks),failed=0,checks=checks,native_actions=0,accepted_object_reads=0,accepted_provider_rebuilds=0,accepted_provider_replays=0))
print(json.dumps(dict(passed=len(checks),failed=0,supplier_declarations=len(suppliers),actually_used_complete_source_bodies=len(sources),public_types=5,predicates=0,native_actions=0)))
