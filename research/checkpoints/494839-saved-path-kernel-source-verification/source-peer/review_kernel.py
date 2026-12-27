from pathlib import Path
import hashlib,json,re,shutil
BASE=Path('/workspace/scratch/494839441414')
AUTHOR=BASE/'root_fourth_chosen_lift/finite_certificate/packet01'
OUT=BASE/'frontier_saved189_kernel_review'
def pin(v):
 b=v.encode() if isinstance(v,str) else v
 return {'git_blob':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True);s=json.dumps(v,ensure_ascii=False,indent=2)+'\n';p.write_text(s);return pin(s)
def cp(s,d):
 d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(s,d)
checks=[]
def check(n,c,e=None):
 checks.append({'name':n,'pass':bool(c),**({'evidence':e} if e is not None else {})});assert c,n
source_path='source/P196/W20ScalarT240/SavedPathLiftCertificate.lean.txt'
source=(AUTHOR/source_path).read_text();forward=(AUTHOR/'reference/ActualPrefixForward.lean.txt').read_text()
called=json.loads((AUTHOR/'CALLED_API.json').read_text())
manifest=json.loads((AUTHOR/'MANIFEST.json').read_text());index=json.loads((AUTHOR/'INDEX.json').read_text())
kernel_pin=next({k:x[k] for k in ['git_blob','bytes','sha256']} for x in manifest['sources'] if x['path']==source_path)
check('exact-source-pin',pin(source)==kernel_pin and kernel_pin['git_blob']=='98b016883f93874054a38d0fa1431f89b122a1bf')
check('exact-forward-source-pin',pin(forward)==called['source'])
check('full-called-forward-declaration',forward.count(called['full_declaration'])==1)
check('only-original-forward-import',re.findall(r'^import (.+)$',source,re.M)==['P196.W20ScalarT240.ActualPrefixForward'])
check('namespace-and-opens','namespace W20ScalarT240.SavedPathLiftCertificate' in source and 'open ExceptionalPrefix ActualPrefixForward' in source)
check('two-print-commands',re.findall(r'^#print axioms (.+)$',source,re.M)==['step_mem','check_excludes'])
tokens=re.sub(r'--[^\n]*','',re.sub(r'/\-.*?\-/','',source,flags=re.S))
check('no-proof-escape',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',tokens,re.M))
author_decls=[x for x in json.loads((AUTHOR/'COMPLETE_DECLARATIONS.json').read_text())['declarations'] if x['path']==source_path]
check('complete-seven-declaration-names',[x['name'] for x in author_decls]==['Frame','stepB','checkB','initialDomain','Realizes','step_mem','check_excludes'])
check('independent-top-level-declaration-list',re.findall(r'^(?:structure|def|theorem)\s+(\w+)',source,re.M)==[x['name'] for x in author_decls])
own=[]
for row in author_decls:
 full=row['full'];check(row['name']+':whole-author-slice',source.count(full)==1)
 decl=full.split('\n\n/--',1)[0].rstrip()+'\n'
 if row['kind']=='structure':typ,body=decl.split('where',1);sep='where'
 elif ':=' in decl:typ,body=decl.split(':=',1);sep=':='
 else:typ,body=decl.split('\n',1);sep='\n'
 check(row['name']+':type-body-reconstruct',typ+sep+body==decl)
 check(row['name']+':whole-declaration-substring',source.count(decl)==1)
 start=len(source[:source.index(decl)].encode());end=start+len(decl.encode())
 own.append({'name':row['name'],'kind':row['kind'],'source':kernel_pin,'start_byte':start,'end_byte':end,'full':decl,'type':typ,'separator':sep,'body':body,'full_pin':pin(decl),'type_pin':pin(typ),'body_pin':pin(body)})
by_name={x['name']:x for x in own}
check('frame-all-fields',all(x in by_name['Frame']['body'] for x in ['phase : Nat','observed : List Nat','inward : Nat','domain : List Nat','deriving Repr, DecidableEq']))
check('step-all-domain-members-and-both-bits','a.domain.all fun x => [0,1].all fun eta =>' in by_name['stepB']['body'])
check('step-preserves-old-inward','if (x+eta)/10=a.inward then' in by_name['stepB']['body'])
check('step-target-extra-index','(a.observed.length-advance a.phase)' in by_name['stepB']['body'])
check('step-has-no-unstated-physical-filter','partialEdgeB' not in by_name['stepB']['body'])
check('check-rejects-empty-frame-list','| [] => false' in by_name['checkB']['body'])
check('check-last-domain-empty','| [a] => a.domain.isEmpty' in by_name['checkB']['body'])
check('check-consecutive-phase-and-depth','b.phase=a.phase+1 ∧\n        b.observed.length=a.observed.length-advance a.phase' in by_name['checkB']['body'])
check('check-bool-association-source','stepB a b && checkB (b::rest)' in by_name['checkB']['body'])
check('realizes-shared-next-coefficient','∃ y eta : Nat, eta≤1 ∧ (x+eta)/10=a.inward ∧' in by_name['Realizes']['body'] and 'Realizes (b::rest) y' in by_name['Realizes']['body'])
check('realizes-full-partial-edge','partialEdgeB a.phase (a.observed++[x]) (b.observed++[y]) eta=true' in by_name['Realizes']['body'])
check('step-mem-public-premises',all(s in by_name['step_mem']['type'] for s in ['b.observed.length=a.observed.length-advance a.phase','stepB a b=true','x∈a.domain','eta≤1','(x+eta)/10=a.inward','partialEdgeB a.phase (a.observed++[x]) (b.observed++[y]) eta=true']))
check('step-mem-both-bit-membership','have hm : eta∈[0,1]' in by_name['step_mem']['body'])
check('step-mem-accepted-output-equation','(partial_edge_forward a.phase _ _ eta he).2' in by_name['step_mem']['body'])
check('step-mem-exact-rewrite-directions','rw [← hout,← hlen] at h' in by_name['step_mem']['body'])
check('step-mem-final-append-coordinate','simpa [List.getD_eq_getElem?_getD] using h' in by_name['step_mem']['body'])
check('induction-generalizes-check','revert hc\n  induction frames' in by_name['check_excludes']['body'])
check('single-final-empty-domain','have hd : a.domain=[]' in by_name['check_excludes']['body'])
check('correct-left-associated-projections','step_mem a b x y eta hc.1.1.2 hc.1.2 hx heta hcarry he' in by_name['check_excludes']['body'])
check('correct-tail-induction','exact ih hc.2 y hy hr' in by_name['check_excludes']['body'])
check('exact-conditional-public-endpoint','∀ x : Nat, x∈initialDomain frames → ¬Realizes frames x' in by_name['check_excludes']['type'])
check('no-cap-or-global-cover-premise',not any(x in by_name['check_excludes']['type'] for x in ['capsB','rows','width','saved_paths']))
exceptional_path=BASE/'frontier_persistent_one_lift_review/reference/ExceptionalPrefix.lean.txt'
spec_path=BASE/'frontier_persistent_one_lift_review/reference/Spec.lean.txt'
exceptional=exceptional_path.read_text();spec=spec_path.read_text()
check('partial-definitions-exported-namespace','namespace W20ScalarT240.ExceptionalPrefix' in exceptional)
primitive_records=[]
for name,text in [('partialRaw',exceptional),('partialEdgeB',exceptional),('advance',spec)]:
 m=re.search(r'^def '+name+r'\b',text,re.M);next_decl=re.search(r'^(?:def|theorem|private theorem)\b',text[m.end():],re.M)
 full=text[m.start():m.end()+next_decl.start() if next_decl else len(text)].split('\n\n/--',1)[0].rstrip()+'\n'
 typ,body=full.split(':=',1)
 check(name+':full-type-body',typ+':='+body==full)
 primitive_records.append({'name':name,'source':pin(text),'full':full,'type':typ,'separator':':=','body':body,'full_pin':pin(full)})
list_path=Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/src/lean/Init/Data/List/Lemmas.lean')
list_text=list_path.read_text();std=[]
for needle in ['@[simp] theorem all_eq_true ','@[simp] theorem getD_eq_getElem?_getD ','theorem getElem?_concat_length ']:
 start=list_text.index(needle);end=list_text.index('\n\n',start);full=list_text[start:end]
 std.append({'source':pin(list_text),'full':full,'full_pin':pin(full)})
check('append-last-simplification-established','(l ++ [a])[l.length]? = some a := by\n  simp' in std[-1]['full'])
check('all-eq-true-standard-API','∀ x, x ∈ l → p x' in std[0]['full'])
for src,dst in [(AUTHOR/source_path,OUT/'source/SavedPathLiftCertificate.lean.txt'),(AUTHOR/'reference/ActualPrefixForward.lean.txt',OUT/'reference/ActualPrefixForward.lean.txt'),(exceptional_path,OUT/'reference/ExceptionalPrefix.lean.txt'),(spec_path,OUT/'reference/Spec.lean.txt'),(AUTHOR/'CALLED_API.json',OUT/'history/AUTHOR_CALLED_API.json'),(AUTHOR/'INDEX.json',OUT/'history/AUTHOR_INDEX.json'),(AUTHOR/'MANIFEST.json',OUT/'history/AUTHOR_MANIFEST.json')]:cp(src,dst)
api_pin=save(OUT/'COMPLETE_API.json',{'schema':'p196-saved-path-kernel-complete-independent-api-v1','own':own,'called_forward':called,'primitive_definitions':primitive_records,'standard_source_records':std,'native_dependency_qualification':called['native_dependency_qualification']})
comparison_pin=save(OUT/'COMPARISON.json',{'schema':'p196-saved-path-kernel-independent-comparison-v1','checks':checks,'check_count':len(checks),'all_pass':all(x['pass'] for x in checks),'source':kernel_pin,'full_source':source,'complete_author_kernel_blocks':author_decls,'complete_api':api_pin,'native_invocations':0,'transition_or_query_invocations':0})
review_pin=save(OUT/'REVIEW.json',{'schema':'p196-saved-path-kernel-independent-review-v1','status':'CLOSED_FULL_SOURCE_MATH_API_PEER_NATIVE_PENDING','source':kernel_pin,'api':api_pin,'comparison':comparison_pin,'checks':len(checks),'declarations':7,'public_theorems':2,'prints':2,'findings':[
 'stepB quantifies every member of the listed source domain and both inward bits, retaining the exact old carry equation. Its successor test is deliberately necessary-only and has no hidden physical-edge or target-prefix assumption.',
 'A Realizes edge supplies the full partialEdgeB. The unchanged partial_edge_forward theorem identifies its output. Rewriting the recorded depth equality then reads exactly the appended target coefficient; the standard concat endpoint simplification is available.',
 'The Boolean conjunction is left-associated. Its length, step, and tail-check projections are precisely hc.1.1.2, hc.1.2, and hc.2. Induction threads the identical intermediate coefficient through the whole chain.',
 'The empty final domain excludes only this frame sequence and its listed initial domain. No complete cover of alternative saved or unsaved trajectories, original-root exclusion, or cap-existence statement is claimed.',
 'The complete accepted-primitives source/API is reused without reproof. Actual object/dependency custody remains with the runtime owner; this peer does not promote a pending import or claim native compilation.'
 ],'blockers':[],'actions':{'Lean':0,'query':0,'model':0,'old_proof_replay':0}})
entries=[]
for p in sorted(OUT.rglob('*')):
 rel=str(p.relative_to(OUT))
 if p.is_file() and rel not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']:entries.append({'path':rel,**pin(p.read_bytes())})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-saved-path-kernel-independent-index-v1','files':entries,'review':review_pin})
handoff_pin=save(OUT/'HANDOFF.json',{'status':'KERNEL_SOURCE_PEER_CLOSED_NATIVE_PENDING','source':kernel_pin,'review':review_pin,'api':api_pin,'comparison':comparison_pin,'index':index_pin,'files':len(entries),'checks':len(checks),'source_invocations':0})
print(json.dumps({'review':review_pin,'api':api_pin,'comparison':comparison_pin,'index':index_pin,'handoff':handoff_pin,'checks':len(checks),'files':len(entries)}))
