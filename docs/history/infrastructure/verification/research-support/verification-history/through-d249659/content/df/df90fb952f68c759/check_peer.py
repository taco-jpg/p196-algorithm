from pathlib import Path
import hashlib, itertools, json, re

ROOT = Path('/workspace/library-files/p196-root108-ten-eighteen-eleven-nine-peer-5c8c105226cc')
SRC = Path('/workspace/library-files/p196-root107-ten-eighteen-eleven-nine-source-5c8c105226cc')
ROOT.mkdir(parents=True, exist_ok=True)

def pin(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

inputs = {n: (SRC/n).read_text() for n in [
    'BTenEighteenElevenNineReturn.lean',
    'BTenEighteenElevenNineReturn.full1.audit.lean',
    'public_contracts.json', 'dependency_plan.json', 'supplier_contracts.json']}
source = inputs['BTenEighteenElevenNineReturn.lean']
audit = inputs['BTenEighteenElevenNineReturn.full1.audit.lean']
contracts = json.loads(inputs['public_contracts.json'])
plan = json.loads(inputs['dependency_plan.json'])
suppliers = json.loads(inputs['supplier_contracts.json'])['contracts']
checks = []

def check(name, truth, evidence=None):
    checks.append({'name': name, 'pass': bool(truth), 'evidence': evidence})

check('exact source binding', pin(source.encode())['git_blob'] == 'b1e13f72bda4e9191874ae26100a989f54c6678c')
check('exact audit binding', pin(audit.encode())['git_blob'] == '6710339e56f03a3268585f709789b872cc89ff08')
check('exact frozen plan binding', pin(inputs['dependency_plan.json'].encode())['git_blob'] == 'f122685048b1197f1b3c75e0335baf4870a8c1d1')
check('no hole or custom axiom declaration', not re.search(r'\b(sorry|admit|axiom|unsafe)\b', source+'\n'+audit))
header = next(iter(contracts['full_public_headers'].values()))
check('full public header is literal in source', header+' := by' in source)
check('full public header is literal in audit', header.replace('theorem previous_ten_eighteen_eleven_nine', 'example')+' :=' in audit)
body = contracts['complete_predicate_body']
check('whole predicate body is literal in source', ': Prop :=\n'+body+'\n' in source)
check('whole predicate body is literal in definitional audit', '= (\n'+body+') := rfl' in audit)
check('own width5 is the only additional public numeric premise', '(room : 5≤n)' in header and not re.search(r'\((?:clock|time|age|wide|source)', header))
check('one same predecessor acquisition', source.count('actual_nongrowing_four_relation t n') == 1)
check('complete pointwise join retained', '(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)' in body)
check('complete original NoOverflow retained', 'NoOverflow [10,18,11,9] (wordPrefix (columnSum r R) 4) 0 0' in body)
check('both neutral-nine branches retained', '∃ (r : Nat → Nat) (R a : Nat)' in body and 'a<2' in body and '[5,9,5,9+5*a]' in body)
check('only conditional stronger width', '(a=0 → 9≤R)' in body and 'R=n ∧ 8≤R' in body)
check('one actual predecessor clock feeds current clock', 'actual_width_five_three (t-1) R r' in source and 'have clock : 4≤t := by omega' in source)
check('all four cuts constructed from same q/R', all(f'have cut{i} := tenEighteenElevenNineCut q R {i-1}' in source for i in range(1,5)))
check('all eight physical carry ports retained', all(f'carry (columnSum r R) {i}=' in body and f'carry (columnSum r R) (R-{i})=' in body for i in range(1,5)))
check('all four full cut values retained', all(f'actualState R (columnSum r R) {i}=⟨0,' in body for i in range(1,5)))
check('both theorem and predicate axiom print retained', source.count('#print axioms ') == 2 and audit.count('#print axioms ') == 2)
check('old accepted124 only, no pending providers', plan['accepted_provider_count'] == 124 and plan['pending_provider_count'] == 0 and len(plan['providers']) == 124 and plan['node_count'] == 125)
check('target full audit counts', [plan['target'][k] for k in ['full_theorem_assertions','definition_signatures','definition_body_assertions']] == [1,1,1])
order = plan['topological_order']; position = {m:i for i,m in enumerate(order)}
check('exact acyclic closure', len(position) == 125 and set(position) == set(plan['graph']) and all(d in position and position[d] < position[m] for m,ds in plan['graph'].items() for d in ds if d.startswith('P196.')))
check('no unaccepted continuation imported', all(not any(s in m for s in ['BSixTwoOneObstruction','BThreeThreeFive','BOneTenElevenOneReturn']) for m in plan['graph']))

used = ['ng_cell','ng_old_inverse','ng_zero_zero_eighteen','ng_zero_one_nine','nongrowing_next_cut']
complete_used_sources = {}
for name in used:
    rows = [s for s in suppliers if s['name'] == name]
    check('unique accepted supplier '+name, len(rows) == 1)
    s=rows[0]; raw=Path(s['source']['path']).read_bytes(); text=raw.decode()
    check('original exact supplier source '+name, all(pin(raw)[k] == s['source'][k] for k in ['bytes','sha256','git_blob']) and s['body'] in text)
    check('official private alias '+name, '`Direct196Overflow.BTenEighteenZeroNineReturn.'+name+'))' in source)
    check('supplier proof not copied '+name, s['body'] not in source)
    complete_used_sources[s['module']] = {'pin':pin(raw),'text':text}

def cells(y, lo, hi):
    return [(x,a,b) for x in range(19) for a in range(2) for b in range(2)
            if a == (x+lo)//10 and hi == (x+b)//10
            and y+10*(a+hi) == 2*x+lo+b]

expected = [(10,0,0,[(5,0,0)]), (18,0,0,[(9,0,0)]),
            (11,0,0,[(5,0,1)]), (9,0,1,[(9,0,1),(14,1,1)])]
for y,lo,hi,want in expected:
    got=cells(y,lo,hi)
    check(f'exhaustive scalar cell {y}/{lo}/{hi}',got == want,got)

# Independently enumerate physical symmetric completions; these are diagnostics,
# not assertions that these rows occur in the orbit of196.
def run_columns(q):
    c=[0]
    for x in q:c.append((x+c[-1])//10)
    k=len(q)
    return c, [(q[i]+c[i])%10+(q[i]+c[k-1-i])%10 for i in range(k)]

witnesses=[]
for a in [0,1]:
    for width in [8,9,10]:
        for center in ([None] if width==8 else range(19)):
            front=[5,9,5,9+5*a]
            if width==8:q=front+front[::-1]
            elif width==9:
                if center%2:continue
                q=front+[center]+front[::-1]
            else:q=front+[center,center]+front[::-1]
            c,y=run_columns(q)
            if c[-1] == 0 and y[:4] == [10,18,11,9]:
                witnesses.append({'a':a,'width':width,'source':q,'carry':c,'output':y})
check('a0 width8 physical collision excludes every completion',not any(w['a']==0 and w['width']==8 for w in witnesses))
check('a1 width8 must remain in the generic interface',any(w['a']==1 and w['width']==8 for w in witnesses))
check('a0 width9 locally possible; cannot discard that alternative',any(w['a']==0 and w['width']==9 for w in witnesses))
check('all enumerated matching rows have every advertised port',all([w['carry'][i] for i in range(1,5)] == [0,0,0,w['a']] and [w['carry'][w['width']-i] for i in range(1,5)] == [0,0,1,1] for w in witnesses))

assessment = [
    'The own-width5 premise is explicitly present; this review does not silently strengthen the theorem to all widths.',
    'Current widths5 and7 fail odd central coefficients11 and9. Width6 fails the required equality of coefficients11 and9.',
    'The accepted mode-ten-eighteen supplier selects nongrowth; the accepted actual relation supplies one canonical predecessor at t-1.',
    'All predecessor columns are joined to the supplied current canonical row through the same full pointwise map.',
    'The first three finite inversions give source5,9,5, lower ports0,0,0, and upper ports0,0,1.',
    'The neutral fourth output9 with incoming ports0/1 has exactly source9/lower0/upper1 or source14/lower1/upper1.',
    'The existential a is selected directly from these two actual cases. Neither branch is claimed to occur on the196 orbit.',
    'Source width is the same as current width and is at least8; the predecessor width-age supplier therefore gives t-1>=3 and t>=4.',
    'At R8 and a0, physical lower4 and upper(R-4) are the same carry and disagree. The stronger width9 remains conditional.',
    'The four cut constructors consume the same zero, low and far equations; no independent existential witness is substituted.',
    'The complete source predicate and imported definitional rfl assertion agree literally, including every port and conditional.',
    'The original accepted124 suppliers are reused; their proofs are not rebuilt or replayed by this review.',
    'Root supplied the original four-cell outline; issue_frontier authored the Lean integration. This is a distinct implementation/source review with disclosed outline contribution.',
    'The local symmetric examples demonstrate why removing either fourth alternative would be an unsupported strengthening.',
    'No native acceptance is asserted. Strict compilation, unchanged-object replay and imported full audit remain required.'
]

report={'schema':'p196.1018119.distinct-peer.v1','status':'SOURCE_API_PASS_NATIVE_PENDING',
        'reviewer':'root','source_author':'issue_frontier','outline_contributor':'root',
        'inputs':{n:pin(t.encode()) for n,t in inputs.items()},
        'checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),
        'assessments':assessment,'physical_symmetric_diagnostics':witnesses,
        'native_actions':0,'accepted_supplier_rebuilds':0,'accepted_supplier_replays':0}
if report['failed']:report['status']='SOURCE_REVIEW_FAILED'
(ROOT/'peer_report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(ROOT/'peer_inputs.json').write_text(json.dumps({'complete_inputs':inputs,'complete_used_sources':complete_used_sources},indent=2,ensure_ascii=False)+'\n')
(ROOT/'README.md').write_text('# Distinct source review: [10,18,11,9]\n\nStatus: '+report['status']+'.\n\nThe complete source, audit, dependency plan and used supplier definitions are preserved in peer_inputs.json. The checker independently enumerates the four scalar inverse cells and physical short symmetric completions. The same actual predecessor, both neutral-nine cases, all eight carries, four cuts, full pointwise map, original NoOverflow relation and conditional width are retained. No orbit reachability follows from the diagnostic rows. No native run is claimed.\n\nRoot contributed the original outline; issue_frontier wrote the Lean source. Root performed this separate implementation and contract review.\n')
rows=[]
for p in sorted(ROOT.iterdir()):
    if p.is_file() and p.name!='publication_rows.json':rows.append({'path':str(p),'relative_path':p.name,**pin(p.read_bytes())})
(ROOT/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'passed':report['passed'],'failed':report['failed'],'assessments':len(assessment),'diagnostic_rows':len(witnesses),'payloads':len(rows),'report':pin((ROOT/'peer_report.json').read_bytes())}))
if report['failed']:raise SystemExit(1)
