"""Read-only literal/source binding review for the single saved action20279."""
from pathlib import Path
import ast,collections,hashlib,json,re
ROOT=Path('/workspace/scratch/41adaf5a294f')
BASE=ROOT/'post_v13_defect_delta/saved20279_binding'
OUT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def need(v,m):
    if not v:raise ValueError(m)
def cnf(s):return ast.literal_eval(re.sub(r'\btrue\b','True',re.sub(r'\bfalse\b','False',s)))
def row(lits):return [(abs(v)-1,v>0) for v in lits]
def key(c):return tuple(c)
manifest=json.loads((BASE/'source_manifest.json').read_bytes())
data=json.loads((BASE/'original_intake.json').read_bytes())
need(sha((BASE/'original_intake.json').read_bytes())==manifest['original_intake_sha256'],'intake pin')
need(sha((BASE/'generate_exact20279.py').read_bytes())==manifest['generator_sha256'],'generator pin')
originals={}
for name,pin in data['inputs'].items():
    raw=(ROOT/pin['path']).read_bytes();need(sha(raw)==pin['sha256'],'original '+name)
    originals[name]=raw.decode('ascii')
records=[x for x in originals['lrat'].splitlines() if x.startswith('20279 ')]
need(records==data['records'] and len(records)==2 and records[1]=='20279 d 18208 0','saved records')
terms=list(map(int,records[0].split()));cut=terms.index(0)
need(terms[1:cut]==[-3771,5020] and terms[-1]==0,'learned clause')
hints=terms[cut+1:-1]
need(hints==data['hint_ids']==manifest['ordered_hints'] and len(hints)==len(set(hints))==185,'ordered hints')
need(all(1<=i<=19462 for i in hints),'initial-only scope')
core=[x for x in originals['core'].splitlines() if x and x[0] not in 'cp']
need(len(core)==19462 and '20279,20279' in originals['projection'].splitlines(),'original data scope')
clauses={i:list(map(int,core[i-1].split()))[:-1] for i in hints}
need(all(core[i-1]==data['initial_clauses'][str(i)] for i in hints),'exact core slices')
sources={}
for pin in manifest['modules']:
    b=(BASE/pin['path']).read_bytes();need(len(b)==pin['bytes'] and sha(b)==pin['sha256'],'source pin')
    sources[pin['module'].split('.')[-1]]=b.decode()
literal=sources['SavedRup20279Literal'];binding=sources['SavedRup20279Original']
start=literal.index(':=',literal.index('def literalFormula'))+2
stop=literal.index('\ntheorem literal_unsat',start)
formula=cnf(literal[start:stop].strip())
expected=[row(clauses[i]) for i in hints]+[row([3771]),row([-5020])]
need(formula==expected,'all original literals/order')
calls=[cnf(s) for s in re.findall(r'hh (\[.*?\]) \(by decide \+kernel\)',literal)]
need(collections.Counter(map(key,calls))==collections.Counter(map(key,expected)),'every exact hint/unit used')
used=[]
for r in manifest['positive_rows']:
    vals=clauses[r['positive_clause']]
    need(len(vals)==22 and r['survivor'] in vals,'22-way source row')
    need([a['variable'] for a in r['alternatives']]==[v for v in vals if v!=r['survivor']],'exact 21 alternatives')
    for a in r['alternatives']:
        pair=clauses[a['pair_clause']];edge=clauses[a['transition_clause']]
        need(len(pair)==2 and all(v<0 for v in pair) and -a['output'] in pair,'exact pair')
        need(len(edge)==3 and edge[1]==-a['variable'] and edge[2]==a['output'],'exact transition')
        used.extend([a['pair_clause'],a['transition_clause']])
    used.append(r['positive_clause'])
for cid,target,premises in manifest['fixed_final_links']:
    need(clauses[cid]==[-premises[0],-premises[1],target],'five fixed links')
    used.append(cid)
need(clauses[18208]==[-11165,-5284,-3771,5020],'original closing clause')
used += [272,982,9583,9585,9586,9593,10606,18208]
need(collections.Counter(used)==collections.Counter(hints),'complete hint coverage')
indices=ast.literal_eval(re.search(r'savedHintIndices savedIndex = (\[.*?\]) :=',binding).group(1))
need(indices==[i-1 for i in hints] and '⟨816, by decide⟩' in binding,'original index convention')
need('savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩' in binding and
     'SavedLocalBindings.localFormula savedIndex' in binding and
     'EntailsClause compactCore (learnedClause savedIndex)' in binding,'existing accepted entailment interface')
need(re.findall(r'^#print axioms (.+)$',literal,re.M)==['literal_unsat'],'literal audit')
need(re.findall(r'^#print axioms (.+)$',binding,re.M)==['formula_exact','local_unsat','hint_indices_exact','hint_indices_initial','compactCore_entails'],'binding audits')
for text in sources.values():need(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),'forbidden source token')
report={
 'schema':'p196-saved20279-independent-source-review-v1',
 'status':'PASS_SAVED20279_APPLICATION_SPECIFIC_SOURCE_REVIEW',
 'reviewed_commit':'aa1890b4de431c58c0705940c01cc0e57a38a7e9',
 'source_manifest_sha256':sha((BASE/'source_manifest.json').read_bytes()),
 'original_intake_sha256':manifest['original_intake_sha256'],
 'generator_sha256':manifest['generator_sha256'],'review_script_sha256':sha(Path(__file__).read_bytes()),
 'modules':manifest['modules'],'module_count':2,'endpoint_count':6,'saved_id':20279,'learned_index':816,
 'original_hints':185,'negated_learned_units':2,'ordered_literal_formula_matches':True,
 'all_hints_used_exactly_once':True,'original_deletion_preserved':records[1],
 'semantic_review':[
   'Seven fixed original positive units and the two negated learned literals are taken from the exact formula.',
   'Four fixed 22-way rows eliminate their 21 alternatives with the saved negative-pair and transition clauses.',
   'Five original implication clauses connect the surviving labels to the original four-literal closing contradiction.',
   'The original binding retains exact localFormula equality and all initial-only hint identities as kernel obligations; the accepted entailment API is reused unchanged.'
 ],
 'compilation_status':'UNCOMPILED','complete_saved22_refutation_claimed':False,
 'execution':{'compiler_calls':0,'checker_calls':0,'solver_calls':0,'rup_calls':0,'new_census':0,'accepted_replays':0,'trajectory_calls':0}}
with (OUT/'independent_review.json').open('x') as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'status':report['status'],'review_sha256':sha((OUT/'independent_review.json').read_bytes())}))
