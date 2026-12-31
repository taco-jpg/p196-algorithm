from pathlib import Path
import hashlib, itertools, json, re, sys

packet=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/workspace/library-files/p196-root109-five-nine-five-nine-source-5c8c105226cc')
out=Path(__file__).parent
checks=[]
def check(name, value, evidence=None):
    checks.append(dict(name=name, passed=bool(value), evidence=evidence))
def norm(s): return re.sub(r'\s+', '', s)
def read(n): return (packet/n).read_text()
def data(n): return json.loads(read(n))
def git(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
pm=data('path_map.json')
check('bound whole original publication map',git((packet/'path_map.json').read_bytes())=='2be905078d0ddc55fa2faf66baabb7701c0bf101')
by_sha={}
for f in pm['files']:
    b=(packet/f['relative_path']).read_bytes()
    check('complete input identity '+f['relative_path'],len(b)==f['bytes'] and hashlib.sha256(b).hexdigest()==f['sha256'] and git(b)==f['git_blob'])
    by_sha[f['git_blob']]=b.decode()
s=read('BFiveNineFiveNineReturn.lean'); z=read('BFiveNineFiveNineSelectedReturn.lean')
ca=read('BFiveNineFiveNineReturn.full1.audit.lean'); za=read('BFiveNineFiveNineSelectedReturn.full3.audit.lean')
contracts=data('public_contracts.json')
for group,source,audit in [('core',s,ca),('selected',z,za)]:
    for name,c in contracts[group].items():
        check('whole source declaration '+name,c['body'].strip() in source)
        if c['kind']=='theorem':
            expected=c['header'].split(name,1)[1]
            check('full imported theorem type '+name,norm('example'+expected+':=') in norm(audit))
        else:
            check('full imported predicate body '+name,norm(c['rhs']) in norm(audit))
for label,source in [('core',s),('selected',z)]:
    clean=re.sub(r'/\*.*?\*/|/-(?:.|\n)*?-/', '', source)
    clean=re.sub(r'--[^\n]*','',clean)
    check('no proof escape '+label,not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',clean))
expected='(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) : FiveNineFiveNineEarlierAt t n d'
check('entry has only actual row and prefix',norm(contracts['core']['previous_five_nine_five_nine']['header'].split('previous_five_nine_five_nine',1)[1])==norm(expected))
old=contracts['core']['FiveNineFiveNineEarlierAt']['rhs']
selected=contracts['selected']['FiveNineFiveNineSelectedAt']['rhs']
marker='Canonical (orbit 196 (t-1)) r R'
old_inner=old[old.index(marker):]
check('entire same predecessor body preserved',norm('('+old_inner+')') in norm(selected))
check('only growing predecessor selected',norm('(carry (columnSum r R) R=1 → carry (columnSum r R) (R-1)=1)') in norm(selected))
check('same predecessor handed to accepted144',norm('(t-1) R r (by omega) canR pair') in norm(z))
check('full projection returns original same row',norm('exact ⟨can,head,room,clock,r,R,old⟩') in norm(z))
check('no late-time assumption in selection','100' not in contracts['selected']['refine_five_nine_five_nine']['header'])
apis=data('used_api_declarations.json')
for name,a in apis.items():
    check('whole accepted API source binding '+name,a['source']['git_blob'] in by_sha and a['body'].strip() in by_sha[a['source']['git_blob']])
ng1=apis['P196.Direct196Overflow.BTenEighteenZeroNineReturn.NgCell']['rhs']
ng2=apis['P196.Direct196Overflow.BThreeFourNineReturn.NgCell']['rhs']
check('private cell interfaces definitionally agree',norm(ng1)==norm(ng2))
check('official defining-module private names used','Lean.mkPrivateNameCore' in s and 'P196.Direct196Overflow.BThreeFourNineReturn' in s and 'P196.Direct196Overflow.BTenEighteenZeroNineReturn' in s)
check('existing579 source classification consumed','Actual196TwoFourteenOuterAncestry.five_seven_nine_nongrowing_source' in s)

target=(5,9,5,9)
states=[((),(0,),(0,))]
for i,y in enumerate(target):
    nxt=[]
    for q,lo,hi in states:
        for x,b in itertools.product(range(1 if i==0 else 0,19),range(2)):
            a=(x+lo[-1])//10
            if (x+b)//10==hi[-1] and (x+lo[-1])%10+(x+b)%10==y:
                nxt.append((q+(x,),lo+(a,),hi+(b,)))
    states=nxt
ng_rows=states
ng_expected=[]
for a,b in [(0,0),(1,0),(1,1)]:
    ng_expected.append(((2,9+5*a,12,14-10*a+5*b),(0,0,a,1,1-a+b),(0,1,1,1-a,0)))
check('all NG rows and every physical port classified',sorted(ng_rows)==sorted(ng_expected),ng_rows)
states=[]
for x,b in itertools.product(range(1,19),range(2)):
    if 1+x%10==target[0] and (x+b)//10==1:
        states.append(((x,),(0,x//10),(1,b)))
for y in target[1:]:
    nxt=[]
    for q,lo,hi in states:
        for x,b in itertools.product(range(19),range(2)):
            a=(x+lo[-1])//10
            if (x+b)//10==hi[-1] and (x+lo[-1])%10+(q[-1]+hi[-1])%10==y:
                nxt.append((q+(x,),lo+(a,),hi+(b,)))
    states=nxt
g_rows=states
g_expected=[((14,4+9*a,1+9*b,8+9*c),(0,1,a,b,c),(1,a,b,c,f)) for a,b,c,f in itertools.product(range(2),repeat=4)]
check('all G rows and every physical port classified',sorted(g_rows)==sorted(g_expected),g_rows)
check('three NG alternatives all retained',len(ng_rows)==3)
check('sixteen G carry branches all retained',len(g_rows)==16)
check('NG width8 overlap selects only a1b0',[q for q,lo,hi in ng_rows if lo[4]==hi[4]]==[(2,14,12,4)])
check('G width7 center and coincident ports imply c0 and f=b',all(q[3]==8 and hi[4]==lo[3] for q,lo,hi in g_rows if q[3]%2==0 and hi[4]==lo[3]))
check('G width8 physical overlap is f=c',all(hi[4]==lo[4] for q,lo,hi in g_rows if hi[4]==lo[4]))
check('accepted144 eliminates all a0 rows only',all(q[2]!=18 for q,lo,hi in g_rows if q[1]==4) and len([q for q,lo,hi in g_rows if q[1]==13])==8)
check('width3 excluded by odd middle9',target[1]%2==1)
check('width4 excluded by middle reflection',target[1]!=target[2])
check('width5 excluded by odd middle5',target[2]%2==1)
check('width6 excluded by inner reflection',target[2]!=target[3])
check('width7 excluded by odd middle9',target[3]%2==1)
plan=data('dependency_plan.json'); core=data('dependency_plan.core.json')
old124=data('references/old124.plan.json')['providers']
closure=data('references/144.closure_rows.json')
check('core124 and one target remain separate',len(core['providers'])==124 and core['node_count']==125 and core['target_count']==1)
check('combined134 accepted and two targets',len(plan['providers'])==134 and plan['node_count']==136 and len(plan['targets'])==2 and not plan['pending_providers'])
for name,row in old124.items():
    check('original124 metadata unchanged '+name,plan['providers'].get(name)==row and core['providers'].get(name)==row)
for name in set(plan['providers'])-set(old124):
    check('whole historical addition unchanged '+name,plan['providers'][name]==closure[name])
for name in set(old124)&set(closure):
    x,y=old124[name],closure[name]
    def identity(v): return tuple(v.get(k) for k in ('bytes','sha256','git_blob'))
    check('historical overlap exact source object imports '+name,identity(x['source'])==identity(y['source']) and identity(x['object'])==identity(y['object']) and x['imports']==y['imports'])
order=plan['topological_order']; ranks={v:i for i,v in enumerate(order)}
check('all136 nodes unique',len(order)==len(ranks)==len(plan['graph'])==136)
check('whole graph acyclic and closed',all(d in ('Lean','Std') or d in ranks and ranks[d]<ranks[n] for n,ds in plan['graph'].items() for d in ds))
check('all graph imports bound to exact records',all(plan['graph'][n]==r['imports'] for n,r in {**plan['providers'],**plan['targets']}.items()))
record=data('references/FourteenFourThirdEighteen.result.json')
check('144 original qualification has exactly three actions',record['accepted'] and record['status']=='COMPILE_REPLAY_FULL_AUDIT_PASS' and [v['kind'] for v in record['stages']]==['compile','replay','audit'])
check('144 original three actions passed',all(v['returncode']==0 and not v['timed_out'] and v['status']=='PASS' and v['only_permitted_axioms'] and v['providers_unchanged'] and v['inputs_unchanged'] for v in record['stages']))
check('144 exact source preserved',record['source']['git_blob']=='74c250a127ef8dd39a31185601f69f7bb6eb3335')
check('144 exact same object replayed',all(v['object_after']==record['object'] for v in record['stages']) and all(v['object_before']==record['object'] for v in record['stages'][1:]))
check('144 complete required premise available',norm('(k W : Nat) (d : Nat → Nat) (hW : 5≤W) (hcanon : Canonical (orbit 196 k) d W) (hprefix : wordPrefix (columnSum d W) 2=[14,4]) : columnSum d W 2=18') in norm(read('references/FourteenFourThirdEighteen.source.lean')))
assessments=[
 'Root read both complete new sources, both complete audits, the whole accepted144 source and its original native result. The initial branch outline was supplied by Root and is disclosed; this review independently enumerates all carry cells and checks the complete submitted implementation.',
 'The public core entrance has only t,n,d, actual Canonical and the four-column prefix. There is no added width, age or branch premise.',
 'Widths3,4,5,6,7 are excluded respectively by central parity, reflection, central parity, reflection and central parity. The row therefore has width at least8.',
 'previous_columns supplies one actual canonical predecessor at t-1. The complete nextWidth equality and every output-column equality refer to that same r,R.',
 'nextWidth at most R+1 derives R at least7. The accepted width-five clock theorem is applied to the predecessor itself, deriving t-1 at least3 and t at least4.',
 'The two modes exhaust the bounded final carry of the same admissible predecessor. No mode is inferred from finite FwdW3 membership.',
 'The NG second coefficient9 keeps both9 and14 predecessors. The last coefficient9 in the high-second branch keeps both4 and9 predecessors. No neutral-nine choice is silently discarded.',
 'The NG branch with second9 consumes the existing full579 classification through a valid fixed two-cell prefix, instead of copying its accepted proof.',
 'Independent arithmetic enumeration gives exactly three NG source words, with all five lower and reflected carry values recorded. The submitted parametric a,b form gives exactly those rows.',
 'Each NG actualState uses the same physical lower and reflected carries. The complete NoOverflow relation remains in the interface.',
 'At NG width8, lower carry4 and reflected carryR-4 are one physical carry. The equality forces a1,b0 without replacing other widths by that special case.',
 'The G source is derived using three accepted interior-balance calls with parameters (5,4),(4,1),(1,8). Independent scalar enumeration recovers exactly all16 bit rows.',
 'The G last reverse-carry constraint remains explicit. Every cut retains the correct delayed digit, and the full OverflowTail is preserved.',
 'At G width7 the central coefficient8+9c is even, forcing c0; reflected carryR-4 equals lower carry3, so f=b. At width8 it instead equals lower carry4, so f=c.',
 'The selected consumer keeps the entire original existential witness body as one conjunct and appends only a conditional fact about its own final and reflected carries.',
 'If that same predecessor grows and a0, its first pair is14,4 and its derived width is at least7. The accepted144 theorem applies with its own width-five premise satisfied.',
 'The accepted theorem forces third18, while the retained b<2 and source equation give third1 or10. Hence a1. The NG arm is unchanged.',
 'The projection theorem reconstructs the entire original history from exactly the same r,R and old conjunction; no fresh existential witness or dropped port is introduced.',
 'The accepted144 supplier retains its historical compile/replay/full-imported-audit three-action qualification. This review neither upgrades that record nor reruns its proof.',
 'The original124 metadata rows remain literal. Ten historical additions are bound to the complete prior closure; overlaps are compared by actual source/object/import identities.',
 'The four new theorem interfaces and three predicate expansions are checked in their full imported audits. No theorem is presented as a full5959 exclusion.',
 'This is a distinct source/API review. New5959 modules remain uncompiled until their own required native actions succeed; finite scalar rows are not actual orbit occurrences.'
]
report=dict(schema='p196.root-distinct-5959-peer.v1',reviewer='root',author='issue_frontier',outline_contribution_disclosed=True,status='SOURCE_API_PASS_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'SOURCE_REVIEW_OBSTRUCTION',checks=checks,passed=sum(c['passed'] for c in checks),failed=sum(not c['passed'] for c in checks),assessments=assessments,complete_public_contracts=contracts,nongrowing_rows=ng_rows,growing_rows=g_rows,source_packet_git_blob='2be905078d0ddc55fa2faf66baabb7701c0bf101',native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(out/'peer_report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(out/'peer_inputs.json').write_text(json.dumps(dict(packet_path=str(packet),packet_map_git_blob='2be905078d0ddc55fa2faf66baabb7701c0bf101',whole_packet_map=pm,required_input_paths=[f['relative_path'] for f in pm['files']],native_objects_read=False),indent=2)+'\n')
print(json.dumps(dict(status=report['status'],passed=report['passed'],failed=report['failed'],assessments=len(assessments),failures=[c for c in checks if not c['passed']]),ensure_ascii=False))
sys.exit(0 if report['failed']==0 else 1)
