from pathlib import Path
import hashlib,json,re

L=Path('/workspace/library-files')
ROOT=Path(__file__).parent
S=L/'p196-root106-three-three-eight-source-5c8c105226cc'
OLD=L/'p196-root106-three-three-five-source-5c8c105226cc'
plan=json.loads((S/'dependency_plan.json').read_text())
old=json.loads((OLD/'dependency_plan.json').read_text())
text=(S/'BThreeThreeEightObstruction.lean').read_text()
audit=(S/'BThreeThreeEightObstruction.full2.audit.lean').read_text()
checks=[]
def check(name,passed,details=None):
    checks.append({'name':name,'passed':bool(passed),'details':details})
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def same_pin(p,expected):
    actual=pin(Path(p).read_bytes())
    return all(actual[k]==expected[k] for k in actual),actual
def declaration(s,name):
    m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b',s,re.M)
    if not m: raise ValueError('Missing declaration '+name)
    nxt=re.search(r'^(?:private )?(?:theorem|def|macro)|^open Lean in|^#print|^end ',s[m.end():],re.M)
    return s[m.start():m.end()+nxt.start() if nxt else len(s)].rstrip()+'\n'
def norm(s):return re.sub(r'\s+','',s)
check('exact source25518',pin(text.encode())=={'bytes':25518,'sha256':'141b2fb4ea9641cf9a9faca6b13497c55d72b877498d90a4920bfe74ffd3749b','git_blob':'807748c9cdc64e86c6e63e0382f8f2a2a609f3e9'})
check('exact full2 audit',pin(audit.encode())['git_blob']=='93abf5f4da2de907522fa389ac6eab43b6ca8ddc')
check('exact dependency plan',pin((S/'dependency_plan.json').read_bytes())['git_blob']=='0f035c762c87e2a15eb26d7ec212f74e3aba0f54')
check('old124 rows literal',plan['accepted_providers']==old['accepted_providers'])
for k,row in plan['accepted_providers'].items():check('old124 record '+k,row==old['accepted_providers'].get(k))
check('pending621 literal',plan['pending_providers']['P196.Direct196Overflow.BSixTwoOneObstruction']==old['pending_providers']['P196.Direct196Overflow.BSixTwoOneObstruction'])
expected335={k:v for k,v in old['target'].items() if k!='axiom_endpoints'}
check('pending335 exact target',plan['pending_providers']['P196.Direct196Overflow.BThreeThreeFiveObstruction']==expected335)
check('counts124+2+1',len(plan['accepted_providers'])==124 and len(plan['pending_providers'])==2 and len(plan['graph'])==127)
rows={**plan['accepted_providers'],**plan['pending_providers'],plan['target']['module']:plan['target']}
order=plan['topological_order'];positions={m:i for i,m in enumerate(order)}
check('complete distinct topological order',len(order)==127 and len(set(order))==127 and set(order)==set(rows)==set(plan['graph']))
for m,row in rows.items():
    imports=row['imports']
    check('graph imports '+m,plan['graph'][m]==imports)
    check('topological predecessors '+m,all(not d.startswith('P196.') or d in positions and positions[d]<positions[m] for d in imports))
check('only intended source imports',re.findall(r'^import (.+)$',text,re.M)==plan['target']['imports'])
check('no holes/custom axiom',not re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S)))
check('official private constructor only','mkPrivateNameCore' in text and '_private.' not in text)
aliases=re.findall(r'macro "([^"]+)" : term => pure \(mkIdent \(mkPrivateNameCore\s+`([^\s]+)\s+`([^\s)]+)\)\)',text)
check('exact eleven private aliases',len(aliases)==11)
contracts=[];complete_sources={}
for alias,module,name in aliases:
    row=rows[module];p=Path(row['source']['path']);src=p.read_text();good,pinned=same_pin(p,row['source'])
    check('private supplier source '+alias,good,pinned)
    short=name.split('.')[-1];decl=declaration(src,short)
    check('private supplier declaration '+alias,decl.startswith('private theorem '+short))
    contracts.append({'alias':alias,'module':module,'name':name,'source':pinned,'header':decl.split(':=',1)[0].rstrip(),'complete_declaration':decl,'new_accepted_helper_credit':0})
    complete_sources[module]={'source':pinned,'content':src}
inherited=json.loads((L/'p196-root106-three-three-five-review-5c8c105226cc/supplier_contracts.json').read_text())
for c in inherited['contracts']:
    short=c['name'].split('.')[-1]
    if re.search(r'\b'+re.escape(short)+r'\b',text) and not any(x['name']==c['name'] for x in contracts):
        row=rows[c['module']];p=Path(row['source']['path']);src=p.read_text();decl=declaration(src,short)
        check('inherited full supplier '+c['name'],norm(decl)==norm(c['complete_declaration']))
        good,pinned=same_pin(p,row['source']);check('inherited source pin '+c['name'],good)
        contracts.append({**c,'native_replay':False})
        complete_sources[c['module']]={'source':pinned,'content':src}
pubs=[]
for name,prefix in [('actual_three_three_eight_impossible','[3,3,8]'),('actual_six_six_sixteen_impossible','[6,6,16]')]:
    decl=declaration(text,name);header=decl.split(':=',1)[0]
    wanted='theorem '+name+' (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3='+prefix+') : False '
    check('exact full public '+name,norm(header)==norm(wanted))
    audittype=wanted.removeprefix('theorem '+name)
    check('complete audit assertion '+name,norm('example '+audittype+' := BThreeThreeEightObstruction.'+name+' t n d can head') in norm(audit))
    check('source axiom endpoint '+name,'#print axioms Direct196Overflow.BThreeThreeEightObstruction.'+name in text)
    pubs.append({'name':'Direct196Overflow.BThreeThreeEightObstruction.'+name,'complete_header':header})
check('exact two public declarations',len(re.findall(r'^theorem ',text,re.M))==2)
check('exact two full audit assertions',len(re.findall(r'^example ',audit,re.M))==2)
for name,token in [
 ('neutral nine both arms','rcases alternatives with ⟨q2,_low3⟩ | ⟨q2,_low3⟩'),
 ('width5 center9 bridge','have room6 : 6≤n := by'),
 ('source width4 reflected corner','rw [show R-1-1=2 by omega,q1,q2] at reflected'),
 ('growing branch order','have order : a≤b := by'),
 ('eighteen inverse exact','obtain ⟨q2,_low3,_far3⟩ := eighteen338 _ _ _ cell2'),
 ('retained third reverse equation','reverse2,_emission3,_reverse3'),
 ('same1299 predecessor','exact twelve_nine_nine_impossible (t-1) R r roomR canR source'),
 ('same338 predecessor','exact actual_three_three_eight_impossible (t-1) R r canR source')]:check(name,token in text)
assessments=[
 ('public strength','Both public types have only t,n,d, actual Canonical and head3. No width, time, fourth coefficient or predecessor assumption is added.'),
 ('own widths','Both public prefixes differ from their third coefficient in positions0/1, so accepted actual_room_five_of_three applies. Private row guards are explicit.'),
 ('NG32/33','The first nongrowing inverse3 yields source1, low1=0/far1=1; second2 or3 yields source11, permitting the accepted actual-one-large contradiction on that same predecessor.'),
 ('G32small','The existing three_two_scalar determines first interior9 and both following physical bits0. Third output is at least9, contradicting v<9.'),
 ('649/6414','Both carry-zero incoming rows retain width5 and invert to324/327. Ordinary inverse bounds cover14; the9 inverse uses the exact accepted neutral-nine helper.'),
 ('1299 neutral branching','After12→6 and zero-zero9→4 with far2=1, zero-one9 permits9 or14. Both alternatives are retained and excluded separately as649/6414; neither is silently discarded.'),
 ('329 boundary','Ownwidth5 with center9 violates central parity. Thus ownwidth6 and growing predecessorwidth5 are derived before applying1299 exclusion. Nongrowth is excluded by accepted head1 large.'),
 ('329 growing tail','Existing three_two_scalar forces predecessorsecond9; third emission9 then forces third9. The full tail contains the next reverse equation used by the scalar supplier.'),
 ('6418 boundary inverse','After64→32, the output18 cell uses ng_zero_zero_eighteen, whose domain includes18. The ordinary inverse capped at17 is not applied to that cell.'),
 ('302/304','The nongrowing actual predecessor is1100/1101 after the zero-one-zero cell. Its same width meets accepted one-ten-small exclusion; the third ordinary inverse has lower carry1.'),
 ('604/608','Zero-zero-zero retains lower/far0, yielding302/304 on the same actual predecessor with unchanged nongrowing width.'),
 ('338 growing equations','Accepted equal/source balances give actual source[12,9a,8+9b] with a,b bits and a≤b. R4 reflection would require9a=8+9b and is impossible.'),
 ('338 exhaustive source cases','With a=0, b=0/1 the incoming row is604/608. With a=1, order forces b=1 and incoming row6418. All branches preserve canonical actual status and width.'),
 ('6616 nongrowth','A growing equal6/6 tail gives predecessorinterior9p, so accepted output bound implies third≤10, contradicting16. Nongrowth then inverts uniquely to same actual338.'),
 ('supplier reuse','Eleven private aliases use exact defining modules and mkPrivateNameCore. Accepted proofs are read as interfaces and never rebuilt, replayed or independently reproved in this peer.'),
 ('pending lineage and provenance','The author is the retained-scope child. Root supplied the reduction outline and now performs a distinct source/API review, not an independent research-origin claim. The frozen plan still contains c3c669cf621 and pending335. Later99-byte621 repair8f6a0ea6 requires an explicit additive acceptance join; no pending source is imputed accepted.')]
assessments=[{'name':n,'assessment':a,'verification':'source/API review; native pending'} for n,a in assessments]
failed=[c for c in checks if not c['passed']]
report={'schema':'p196.three-three-eight.distinct-source-api-peer.v1','status':'SOURCE_ONLY_REVIEW_COMPLETE' if not failed else 'SOURCE_REVIEW_FINDINGS','source':pin(text.encode()),'audit':pin(audit.encode()),'plan':pin((S/'dependency_plan.json').read_bytes()),'checks':len(checks),'passed':len(checks)-len(failed),'failed':len(failed),'mathematical_assessments':len(assessments),'unresolved_findings':failed,'native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0,'accepted_boundary_unchanged':[31,73,39,124],'author':'retained169_scope_check','reviewer':'Root','reviewer_outline_contribution_disclosed':True,'pending621_repair':'8f6a0ea611aa8f4640d0ba7a6fb641520bc100db, source only; frozen c3 plan preserved','p196_status':'UNDECIDED'}
outputs={'checks.json':checks,'supplier_contracts.json':contracts,'complete_used_sources.json':complete_sources,'public_types.json':pubs,'mathematical_assessments.json':assessments,'review.json':report}
for name,value in outputs.items():(ROOT/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
rows=[]
for p in sorted(ROOT.iterdir()):
    if p.name=='publication_rows.json' or not p.is_file():continue
    rows.append({'relative_path':p.name,'path':str(p),**pin(p.read_bytes())})
(ROOT/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(report,ensure_ascii=False))
if failed:raise SystemExit(1)
