"""Independent three-region proof repair review. No native or generated-control execution."""
from pathlib import Path
import hashlib, json, re, difflib
R=Path('/workspace/scratch/ab208c869d0b/research_cache/five_four_center')
D=R/'revisions/r1';N='ElevenSixFourteenSwappedRFiveFourCenterGap.lean.txt';checks=[]
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,v,d=None):
 if not v:raise AssertionError(n)
 checks.append({'name':n,'pass':True,'detail':d})
def read(p,n,s):
 b=p.read_bytes();check('length '+str(p),len(b)==n);check('hash '+str(p),pin(b)['sha256']==s);return b
ob=read(R/N,13444,'ff037bbf6da161b3c08356c5d32b7681d4cac8cbd32d5d68ed339ce3da0d82cb')
nb=read(D/N,13567,'3f158105954d20de1fecadd145d463d64f192d5c2fc18b6efc8d5a23f94405fc')
o,n=ob.decode(),nb.decode()
oa=read(R/'ImportedAudit.lean.txt',8554,'54a19767c0dcc86390dba3d3e46f50d35ee3c968f584f4f3ec47581016fcd365')
na=read(D/'ImportedAudit.lean.txt',8554,'54a19767c0dcc86390dba3d3e46f50d35ee3c968f584f4f3ec47581016fcd365')
check('audit complete byte identity',oa==na)
pr=read(R/'support_full_source_review.json',25417,'e49c7ce8fb5f38725fabebff6c615ab418aaf90105d472b22194ef49e7851da0')
prior=json.loads(pr);check('prior full139 source binding',prior['check_count']==139 and prior['source']==pin(ob) and prior['audit']==pin(oa))
lp=R.parent/'five_four_center_diagnostic/compile.log'
lb=read(lp,8705,'4e3c35dd7545139fbcfda94e862fbcabb30336943e43d8bb495f783b28771a7e');log=lb.decode()
for line in [136,137,139,140]:check('observed original omega '+str(line),f'.lean:{line}:6: error: omega could not prove the goal:' in log)
check('observed first unsupported tactic','.lean:246:5: error: unknown tactic' in log)
check('original resulting unsolved goal','.lean:209:23: error: unsolved goals' in log)
a='    all_goals rcases h with ⟨huAt,hTAt,hRAt,hQAt,hEtaAt,hThetaAt,hPhiAt⟩\n'
ins='    all_goals change carry T ((2*k+1)-(m+1)) = _ at hThetaAt\n'
recipes=[(a,a+ins),('    by_contra hn\n','    apply Classical.byContradiction\n    intro hn\n'),('  by_contra hn\n','  apply Classical.byContradiction\n  intro hn\n')]
w=o
for i,(a,b) in enumerate(recipes):
 p=re.compile('^'+re.escape(a),re.M);check('one forward site '+str(i),len(p.findall(w))==1);w=p.sub(lambda _:b,w)
check('complete forward delta',w==n)
w=n
for i,(a,b) in reversed(list(enumerate(recipes))):
 p=re.compile('^'+re.escape(b),re.M);check('one reverse site '+str(i),len(p.findall(w))==1);w=p.sub(lambda _:a,w)
check('complete reverse delta',w==o)
check('only three regions',sum(x[0]!='equal' for x in difflib.SequenceMatcher(None,o.splitlines(True),n.splitlines(True)).get_opcodes())==3)
check('source delta123',len(nb)-len(ob)==123)
decl=r'(?m)^(?:private )?theorem (\w+)'
names=re.findall(decl,n);check('all four declarations retained',names==re.findall(decl,o) and len(names)==4)
for name in names:
 p=re.compile(r'(?m)^(?:private )?theorem '+name+r'\b');i=p.search(o).start();j=p.search(n).start()
 oh=o[i:o.index(':= by',i)];nh=n[j:n.index(':= by',j)];check('full signature '+name,oh==nh,pin(nh.encode()))
pub='theorem same_rows_five_following_strict_next_center_gap'
suffix=n[n.index(pub):];check('whole public theorem body and suffix',suffix==o[o.index(pub):],pin(suffix.encode()))
e='private theorem even_six_boundary_impossible';d='private theorem odd_five_boundary_impossible'
check('whole even helper unchanged',o[o.index(e):o.index(d)]==n[n.index(e):n.index(d)])
for p,label in [(r'^import .*$','imports'),(r'^open .*$','opens'),(r'^set_option .*$','options'),(r'^#print axioms .*$','axiom print inventory')]:check(label+' unchanged',re.findall(p,o,re.M)==re.findall(p,n,re.M))
check('exact actual T definition','  let T := nextColumns u (2*k+1)\n' in n)
check('same theta zero statement','have hTheta : carry T ((2*k+1)-(m+1))=0 := by' in n)
check('same reflected successor identity','have hIndex : (2*k+1)-(m+1)=k+1 := by omega' in n)
check('seven alternatives unchanged','rcases hRows with h | h | h | h | h | h | h' in n and n.count(ins)==1)
check('no unavailable tactic remains',re.search(r'\bby_contra\b',n) is None)
check('two explicit contradiction theorem uses',n.count('apply Classical.byContradiction')==2)
om=json.loads((R/'ENDPOINTS.json').read_text());mb=(D/'ENDPOINTS.json').read_bytes();m=json.loads(mb)
for k in ['module','endpoints','audit_layout','audit_header','type_examples','audit']:check('metadata unchanged '+k,om[k]==m[k])
check('metadata revised source',m['source']['bytes']==len(nb) and m['source']['sha256']==pin(nb)['sha256'])
check('full1 retained',len(m['endpoints'])==len(m['type_examples'])==1)
prints=''.join('#print axioms '+v+'\n' for v in m['endpoints'])
check('native renderer exact',(m['audit_header']+'\n'.join(m['type_examples'])+'\n'+prints).encode()==na)
check('canonical renderer exact',(m['audit_header']+'\n\n'.join(v.rstrip('\n') for v in m['type_examples'])+'\n\n'+prints).encode()==na)
for t in ['sorry','admit','axiom','unsafe','native_decide','run_tac','elab','elab_rules','macro','macro_rules']:check('guard no '+t,re.search(r'\b'+re.escape(t)+r'\b',n) is None)
findings=[
 'All four private/public declaration signatures and the complete public theorem body are unchanged; only three proof regions differ.',
 'T is definitionally nextColumns u (2*k+1). The inserted change names that same row and reflected index in hThetaAt, retaining its literal right-hand value.',
 'The preceding hTheta proves zero at that identical normalized carry. The four theta-one branches therefore contradict the held fact; the existing eta-one contradictions remain unchanged.',
 'All seven same-row alternatives survive in the statement. The first row supplies u m=5 and Q m=5, and the other six branches retain their original omega proof steps.',
 'Classical.byContradiction followed by intro hn creates precisely the same negated inequality used by each existing Nat argument. It adds no premise and requires no unavailable tactic syntax.',
 'The previously reviewed even-center E parity exclusion of row5 and the remainder of both center calculations are unchanged. No Q4 parity assumption or replacement witness is introduced.',
 'The expanded full1 audit and metadata type examples are unchanged. Both renderers reproduce the exact frozen audit; imports, options and endpoint inventory are retained.',
 'The original log records four omega failures and the first unknown tactic with resulting unsolved goals. This is a static source repair review, with no new native or canonical success inferred.'
]
out={'schema':'serotine91-five-four-center-r1-independent-delta-review-v1','status':'PASS_EXACT_THREE_REGION_PROOF_REPAIR_FULL1_API_NO_NATIVE','reviewer':'support_witness_lean','source_author':'root','original_source':pin(ob),'revised_source':pin(nb),'audit':pin(na),'metadata':pin(mb),'prior_full_review':{'blob':'fc9c41201fe8b08fa49eafab7e27e73a65e14013',**pin(pr),'checks':139,'findings':20},'original_diagnostic_log':{'path':str(lp),**pin(lb)},'recipes':[{'old':a,'new':b,'count':1} for a,b in recipes],'unified_diff':''.join(difflib.unified_diff(o.splitlines(True),n.splitlines(True),fromfile='v0',tofile='r1')),'declaration_names':names,'public_suffix':pin(suffix.encode()),'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'executions':{'static_program':True,'source_builder':False,'lean':False,'checker':False,'generated_controller':False,'old_native':0,'ref_mutations':0},'canonical_acceptance_claimed':False,'new_native_result_claimed':False,'program':pin(Path(__file__).read_bytes())}
p=D/'support_source_delta_review.json';p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'checks':len(checks),'findings':len(findings),'report':{'path':str(p),**pin(p.read_bytes())},'program':out['program']},indent=2))
