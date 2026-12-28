from pathlib import Path
import json,hashlib,re,shutil
R=Path('/workspace/scratch/audit-original17-compact-review-0001');P=Path('/workspace/scratch/uniform-original17-compact-recovery-0001/packet');O=R/'review_packet';O.mkdir(exist_ok=True)
def dump(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
ns={};exec((R/'REVIEW_COMPACT.py').read_text().split('records=[]')[0],ns)
def norm(x):
 if not isinstance(x,tuple):return x
 x=tuple(norm(y) for y in x)
 if len(x)==3 and x[0]=='app' and isinstance(x[1],tuple) and x[1][0]=='app':return norm(('app',x[1][1],x[1][2]+x[2]))
 return x
def tuplify(x):return tuple(tuplify(y) for y in x) if isinstance(x,list) else x
def map_aliases(x):
 if not isinstance(x,tuple):return x
 for row in aliases:
  if x==row['source']:return row['expanded']
 return tuple(map_aliases(y) for y in x)
aliases=json.loads((R/'EXACT_PARENT_ALIAS_EXPANSIONS.json').read_text())
for x in aliases:x['source']=tuplify(x['source']);x['expanded']=tuplify(x['expanded'])
records=[]
def check(k,v,detail=None):records.append({'id':k,'pass':bool(v),'detail':detail})
initial=json.loads((R/'STRUCTURAL_REVIEW.json').read_text())
for x in initial['records']:
 if x['pass_']:check(x['id'],True,'Reused exact current independent check; source bytes unchanged.')
parse,expand=ns['parse'],ns['expand']
oldgoal=ns['strip_arrows'](parse(ns['main_type'](ns['read']('reference/Failed3629Source.lean.txt'))[1]),5)
check('whole-failed3629-statement-retained',norm(oldgoal)==norm(expand(parse('RecoveredOriginalConclusion t d L'))))
for name,expression in [('packed_witness_exact_iff','PackedWitness t d a p L V W'),('extended_witness_exact_iff','ExtendedWitness t d a p L V W')]:
 rhs=ns['DB'][name].split(':=',1)[0].split('↔',1)[1]
 check(name+'-complete-definitional-expansion',norm(parse(rhs))==norm(expand(parse(expression))))
rhs=ns['DA']['full_quantified_exact_iff'].split(':=',1)[0].split('↔',1)[1]
check('whole-expanded-literal-goal',norm(parse(rhs))==map_aliases(norm(expand(parse('FullSixRowConclusion t d L')))))
expansion=json.loads((R/'EXPANSION_DIAGNOSTIC_RESULT.json').read_text())
check('all-parent-alias-expansions-resolved',expansion['alias_count']==12 and not expansion['parent_unmapped_mismatches'] and expansion['full_current_literal_matches'])
local=json.loads((R/'ACTUAL_LOCAL_ROWS.json').read_text());tree=json.loads((R/'ACTUAL_GIT_TREE.json').read_text());by={x['path']:x for x in tree['tree'] if x['type']=='blob'}
check('whole-current-packet-count-and-no-truncation',len(local)==len(by)==37 and tree['truncated'] is False)
for x in local:check('actual-git-body:'+x['path'],x['path'] in by and all(x[k]==by[x['path']][k] for k in ['mode','type','size','sha']))
supplier=json.loads((R/'SUPPLIER_INTERFACE_COMPARISON_FINAL.json').read_text())
check('both-51-argument-interfaces',supplier['common49']==49 and supplier['Cap51']==51 and supplier['Uniform51']==51)
for x in supplier['rows']:check('supplier-port:'+x['supplier']+':'+str(x['index']),x['same_name'] and x['same_type'])
check('Cap-full-expanded-result',supplier['cap_literal_goal_matches_FullNineResult'])
check('Uniform-full-expanded-result',supplier['uniform_literal_goal_matches_FullFourteenResult'])
check('exact-author-readback',pin(R/'AUTHOR_SOURCE_READBACK.json')['sha256']=='43d47a7235b300aa9d8e0b95a35912cf6f95de635e8cdaafa6bcb1075188c833')
raw=json.loads((R/'RAW_CANDIDATE_COMMIT.json').read_text())
check('exact-current-raw-commit',raw['sha']=='e252c346652c4aba23de979da54ba6b0e04a3c6e' and raw['tree']['sha']=='11c861770f74c20ca3da657e7d67dbdac6fa827e' and [x['sha'] for x in raw['parents']]==['4a5c08439562a2a5625bac307deb1397e5e0678e'])
check('source-type-has17-original-binders',ns['boundary']['original_binders']==17)
check('source-type-has14-original-premises',ns['boundary']['original_premises']==14)
check('source-type-has5-conclusion-implications',ns['boundary']['conclusion_implications']==5)
check('new-caller-premises-empty',ns['boundary']['new_public_premises']==[])
check('only-new-namespace-scope-line',all((P/('history/'+name)).read_text().replace('open DecimalDigits FoldedDecimal Lychrel196','open P196.Actual196NongrowthAdjacency\nopen DecimalDigits FoldedDecimal Lychrel196',1)==(P/('draft/'+name)).read_text() for name in ['Original17CheckedExitWitnessPorts.lean','Original17CheckedExitWitnessPortsLiteralBridge.lean']))
result={'schema':1,'status':'PASS_SOURCE_ONLY' if all(x['pass'] for x in records) else 'FAIL_SOURCE_ONLY','total':len(records),'passed':sum(x['pass'] for x in records),'failed':sum(not x['pass'] for x in records),'records':records,'scope':'Current independent source/whole-body checks only. No Lean, author checker, finite enumeration or historical suite executed.'}
dump(O/'INDEPENDENT_DATA_REPORT.json',result)
assert result['failed']==0,[x for x in records if not x['pass']]
b=ns['boundary'];types={'schema':1,'complete_source_type':b['source_type'],'complete_literal_audit_type':b['full_expanded_literal_type'],'original_telescope':b['original_telescope'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'new_public_premises':[]}
dump(O/'COMPLETE_TYPE_BINDINGS.json',types)
manual=[
 {'area':'checked parent','finding':'The public proof directly invokes the exact checked151 endpoint under the original 17 binders and five conclusion guards. It does not import or call the failed3629 endpoint.'},
 {'area':'SAME witnesses','finding':'The existential a,p,V,W are unpacked once from checked151 hPrevious.2. The compact helper receives exactly those functions and widths, returns hParent unchanged, and appends guarded consequences in that same existential scope.'},
 {'area':'49-port derivation','finding':'Forward26Witness is exactly ParentWitness.1.1.1.1. Canonical a,p and the retained growth/transition equalities derive hA/hP and SAME row emissions; the existing canonical U and nongrowth hypotheses derive admissible U/T/R/Q.'},
 {'area':'future hypotheses','finding':'The exact retained actual_growing_data proof derives B admissibility and the small-D condition from hcan, hcU/hcT/hcR, hg, h0/h1/h2 and hpal. No future condition is added to the original telescope.'},
 {'area':'row23','finding':'The eleven retained correlated rows give R23=0 under Q23=1. Each of the other ten cases is discharged by its explicit incompatible Nat equality.'},
 {'area':'row25','finding':'The second retained row25 branch contradicts Q25=9 using the admissible R carry bound ≤1, so the SAME first branch supplies P24=7, P25=2 or11, U/T/R25=9 and reflected cuts001.'},
 {'area':'row24','finding':'P24=7 selects the first of the three retained correlated rows; the other two have P24=8. This supplies U24=17,T24=14,R24=9 without replacing a,p.'},
 {'area':'matched A24','finding':'h25 supplies V≥26, A24=P24-6+9·backA24, lowA25=backA24 and lowP25=0. Rewriting P24=7 and Nat.reduceSub yields the required matched base1 interface.'},
 {'area':'supplier calls','finding':'Both exact checked51 interfaces have the same 49-name/type prefix as same_checked_actual49_exit_ports. U28=1 and U29=9 or14 remain guarded conclusions. The full expanded supplier results match FullNineResult and FullFourteenResult.'},
 {'area':'legacy retention','finding':'FullNineResult.1.1 is exactly LegacyNineResult. StrongPorts retains both old guarded exits, and PackedWitness retains the complete checked151 witness. RecoveredOriginalConclusion expands to the complete failed3629 statement as a specification, not as a proof dependency.'},
 {'area':'literal equivalence','finding':'Both witness Iff.rfl right-hand sides equal complete current abbreviation expansion after application flattening. The original full audit additionally uses the twelve exact inherited expansions present in the saved successful151 literal audit; the entire final AST matches.'},
 {'area':'namespace','finding':'The only witness-source/literal-bridge delta from the archived bodies is the explicit open P196.Actual196NongrowthAdjacency line. The current consumer and audit have the required namespace visibility. This is source inspection, not an elaboration run.'}
]
main={'schema':1,'status':'PASS_UNCOMPILED','verdict':'PASS_FOCUSED_ORIGINAL17_COMPACT_SOURCE_REVIEW','reviewer':'audit_existing','author':'uniform_gluing','candidate':{'commit':'e252c346652c4aba23de979da54ba6b0e04a3c6e','tree':'11c861770f74c20ca3da657e7d67dbdac6fa827e','packet_tree':'735c8688dea9d6572af379f78ca4daa5a3abfb7f','root':'research/checkpoints/f86-original-seventeen-upper-four-sixrows-compact-source'},'author_readback':{'commit':'ba5839cd8f348f20d0000e6df33a4f81a51f0147','root':'research/checkpoints/f86-original-seventeen-upper-four-sixrows-compact-source-readback','file':'SOURCE_READBACK.json',**pin(R/'AUTHOR_SOURCE_READBACK.json')},'source':b['source'],'audit':b['audit'],'core':b['core'],'witness_literal_bridge':b['witness_literal_bridge'],'module':b['module'],'endpoint':b['endpoint'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'new_public_premises':[],'type_bindings':{'file':'COMPLETE_TYPE_BINDINGS.json',**pin(O/'COMPLETE_TYPE_BINDINGS.json')},'independent_checks':{'file':'INDEPENDENT_DATA_REPORT.json',**pin(O/'INDEPENDENT_DATA_REPORT.json'),'total':result['total'],'failed':0},'body_coverage':{'current_candidate_actual_leaves':37,'complete_local_bodies_matched_actual_git_rows':37,'uniform_supplier_source_and_expanded_audit':'Complete fresh immutable reads; source24690/d2881fa3, audit51958/cba10314.','author_recipe_execution':0},'proof_findings':manual,'concrete_source_corrections_requested':[],'native_acceptance':False,'control_approval':False,'new_object':None,'execution':{'Lean':0,'official_replay':0,'literal_audit':0,'native_controller':0,'original_provider':0,'author_recipe':0,'finite_enumeration':0,'historical_suite':0},'qualifications':['SOURCE_ONLY. Static parsing, exact saved inputs and explicit proof reading do not establish Lean elaboration or kernel acceptance of the new compact module or audit.','All compact predicates remain reducible abbreviations; no runtime/performance improvement is established.','The source claim is the explicit Root468 parent handoff, not a new live-lease query or native permission.','Audit authored some earlier original17 wrappers and reviewed shared suppliers. Those exact scopes are disclosed reuse; Audit did not author the current Uniform compact composition.','The initial four independent AST mismatches were reviewer normalization gaps (nested applications and inherited aliases), not candidate defects; original report and parser are preserved. A later source-vs-literal comparison used source aliases Matched and related predicates; exact saved expanded audit headers resolve it. One Uniform audit selector assumed a theorem name where the actual body is an example; that reviewer selector was corrected without a source edit. The first sealing check expected an extra blank line in the exact namespace insertion; the saved author inverse showed one newline, and only that reviewer selector changed.','Failed3629 is retained only as the complete statement specification. Its failed native evidence remains failure history.','Original153 cumulative charge and remaining ceiling are retained exactly; this review authorizes no cost reset or new process.'],'original153_cost':b['original153_cost'],'P196':'UNDECIDED'}
dump(O/'INDEPENDENT_SOURCE_REVIEW.json',main)
for f in ['ACTUAL_LOCAL_ROWS.json','ACTUAL_GIT_TREE.json','RAW_CANDIDATE_COMMIT.json','AUTHOR_SOURCE_READBACK.json','SUPPLIER_INTERFACE_COMPARISON_FINAL.json','EXPANSION_DIAGNOSTIC_RESULT.json','EXACT_PARENT_ALIAS_EXPANSIONS.json']:(O/f).write_bytes((R/f).read_bytes())
(O/'history').mkdir(exist_ok=True)
for f in ['REVIEW_COMPACT.py','STRUCTURAL_REVIEW.json','SUPPLIER_INTERFACE_COMPARISON.json']:(O/'history'/f).write_bytes((R/f).read_bytes())
for f in ['REVIEW_COMPACT.py','REVIEW_EXPANSION_DIAGNOSTIC.py','SEAL_SOURCE_REVIEW.py']:(O/f).write_bytes((R/f).read_bytes())
(O/'reference').mkdir(exist_ok=True)
for f in ['UniformLowerReturnInterior.lean','UniformLowerReturnInteriorAudit.lean','CapSixteenExclusionAudit.lean']:(O/'reference'/f).write_bytes((R/'reference'/f).read_bytes())
print(json.dumps({'status':main['status'],'checks':result['total'],'main':pin(O/'INDEPENDENT_SOURCE_REVIEW.json'),'type_bindings':pin(O/'COMPLETE_TYPE_BINDINGS.json'),'files':len(list(O.rglob('*')))}))
