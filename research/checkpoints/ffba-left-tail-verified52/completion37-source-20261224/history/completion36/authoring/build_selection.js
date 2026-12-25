const fs=require('fs'),path=require('path'),crypto=require('crypto');
const base='/workspace/scratch/ffba608bf883', out=path.join(base,'provenance/completion36_assembly/draft');
const read=p=>fs.readFileSync(path.join(base,p),'utf8'), H=s=>crypto.createHash('sha256').update(s).digest('hex'),J=x=>JSON.stringify(x,null,2)+'\n';
const scan=eval('('+read('provenance/completion35_assembly/scan_complete_headers.js')+')');
const oldRoot='provenance/completion35_assembly/frozen', old=JSON.parse(read(oldRoot+'/manifest.json'));
const gateText=read('p196-runtime/root35/original35_receipts/new_target_gate/receipt.json'),gate=JSON.parse(gateText);
const coreText=read('p196-runtime/accepted501-preparation/accepted501_core.json'),core=JSON.parse(coreText);
const accepted=new Map(core.pairs.map(r=>[r.module,r])), original=new Map(gate.targets.map(r=>[r.module,r]));
const checks=[], check=(name,p,detail)=>{checks.push({name,status:p?'PASS':'FAIL',detail});if(!p)throw Error(name)};
const write=(p,s)=>{const f=path.join(out,p);fs.mkdirSync(path.dirname(f),{recursive:true});fs.writeFileSync(f,s);};
const copyTree=(from,to)=>{for(const e of fs.readdirSync(path.join(base,from),{withFileTypes:true})){const p=from+'/'+e.name,q=to+'/'+e.name;if(e.isDirectory())copyTree(p,q);else if(e.isFile())write(q,read(p));else throw Error('Nonregular input '+p);}};
const repairConfigs=[
['RootEightPhaseTenTwoSevenPhaseEight','provenance/completion35_phase8_nil_repair/RootEightPhaseTenTwoSevenPhaseEight.lean','provenance/completion35_phase8_nil_repair/independent_review/review.json','067c6274','phase8'],
['RootEightPhaseSevenTwelveOneEdges','p196-runtime/root35/repair35_edges/RootEightPhaseSevenTwelveOneEdges.lean','p196-runtime/cap35/edges_static_review_c58ec224/review.json','c58ec224','edges'],
['RootEightPhaseZeroOneTwoComplete','p196-runtime/cap35/opening_constructor_repair/RootEightPhaseZeroOneTwoComplete.lean','p196-runtime/root35/opening35_repair_root_review/review.json','72b','opening']
];
const additions=[
['opening85','p196-runtime/root35/RootEightOpeningThirteenTwelveFront.lean','provenance/phase6_thirteen_twelve_fourth_pullback_candidate/adopted_reviews/opening_env_review.json','85f36831'],
['late18','p196-runtime/root35/RootEightThirteenTwelveFourthHeads.lean','p196-runtime/cap35/late_join_18ae_review/review.json','18ae2bf5'],
['b10_fourth','p196-runtime/b10_fourth_bounds_candidate/RootEightPhaseSevenTwoSevenFourthBounds.lean','p196-runtime/cap35/b10_fourth_bounds_review_461b/review.json','461b5207'],
['opening_phase4','p196-runtime/cap35/opening_phase4_candidate/RootEightOpeningThirteenTwelvePhaseFour.lean','p196-runtime/opening_phase4_d755_independent_review/review.json','d7558654'],
['phase6_fourth','provenance/phase6_thirteen_twelve_fourth_pullback_candidate/RootEightPhaseSixThirteenTwelveFourthPullback.lean','p196-runtime/phase6_thirteen_twelve_95fb_independent_review/review.json','95fb7584'],
['eleven_lower','p196-runtime/root35/eleven_next_lower_candidate/RootEightPhaseSevenElevenNextLower.lean','provenance/phase7_eleven_next_lower_tail_review/review.json','a89766be'],
['eleven_twelve_exclusion','p196-runtime/root35/eleven_twelve_exclusion_candidate/RootEightPhaseTenTwelveOneElevenTwelveExclusion.lean','p196-runtime/cap35/eleven_twelve_exclusion_review_5ba90/review.json','5ba90'],
['unique_b12','p196-runtime/root35/b12_unique_front_candidate/RootEightPhaseTenTwelveOneUniqueFront.lean','p196-runtime/cap35/b12_unique_front_review_2bd23/review.json','2bd23']
];
const rows=[],sources=new Map(),reviewBindings=[];
check('Exact501core',H(coreText)==='794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77'&&accepted.size===501);
check('Original35partition',gate.targets.filter(r=>r.status==='PASSED').length===13&&gate.failed_modules.length===3&&gate.blocked_modules.length===13);
copyTree(oldRoot,'history/completion35');
write('lineage/original35/gate.json',gateText);write('lineage/original35/accepted501_core.json',coreText);
write('lineage/original35/root_acceptance_review.json',read('p196-runtime/root35/original35_acceptance/root_acceptance.json'));
function addReview(key,mod,p){
 const txt=read(p),o=JSON.parse(txt),rp='reviews/current/'+key+'.json';write(rp,txt);
 check('Review PASS '+key,String(o.status).startsWith('PASS'),o.status);
 const r={key,path:rp,sha256:H(txt),utf8_bytes:Buffer.byteLength(txt),status:o.status,modules:[mod],origin:{local_path:path.join(base,p),remote_publication:'PENDING_RATE_LIMITED_QUEUE'}};
 reviewBindings.push(r);return r;
}
for(const r0 of old.targets){
 const actual=original.get(r0.module);check('Original35row '+r0.module,!!actual&&actual.source_sha256===r0.source_sha256);
 if(actual.status==='PASSED')continue;
 const cfg=repairConfigs.find(x=>r0.module.endsWith('.'+x[0]));
 const before=read(oldRoot+'/'+r0.source_path),source=cfg?read(cfg[1]):before,sh=scan(source),prior=scan(before);
 check('Preserved audited declarations '+r0.module,JSON.stringify(sh)===JSON.stringify(prior));
 let rp;
 if(cfg){check('Repair current pin '+cfg[0],H(source).startsWith(cfg[3]));rp=addReview(cfg[4],r0.module,cfg[2]).path;check('Actualfailure repair '+r0.module,actual.status==='FAILED_NOT_ACCEPTED');}
 else{check('Blocked unchanged '+r0.module,actual.status==='BLOCKED_MISSING_ACCEPTED_IMPORTS'&&H(source)===r0.source_sha256);rp='history/completion35/source_interface_review.json';}
 const r={...r0,source_sha256:H(source),source_utf8_bytes:Buffer.byteLength(source),provenance:{scope:cfg?'reviewed_actual_completion35_failure_repair':'unchanged_completion35_blocked_source',status:'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING',original_run:51802970569,original_job:160150227511,original_head:'b46b5169afd98dd2065fe1145de7f95cf5155805',original_source_commit:'860e1a9a6b382c32df2dca724d3d46527529ced2',original_source_sha256:r0.source_sha256,original_completion35_status:actual.status,original_builder_receipt_sha256:actual.builder_receipt_sha256??null,original_missing_imports:actual.missing_imports??[],original_gate_record_path:'lineage/original35/gate.json',prior_frozen_provenance:r0.provenance,independent_review_paths:[rp]}};
 rows.push(r);sources.set(r.module,source);write(r.source_path,source);
}
for(const [key,p,rp,pin] of additions){
 const source=read(p),mod='P196.UniformCapLeftTailDynamics.'+path.basename(p,'.lean'),sh=scan(source),rv=addReview(key,mod,rp);
 check('New source pin '+key,H(source).startsWith(pin));check('Review binds source '+key,read(rp).includes(H(source)));
 const r={module:mod,source_path:'source_text/'+mod.replaceAll('.','/')+'.lean.txt',target_source_path:mod.replaceAll('.','/')+'.lean',source_sha256:H(source),source_utf8_bytes:Buffer.byteLength(source),imports:[...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),endpoints:sh.audits,provenance:{scope:'new_reviewed_source_outside_completion35',status:'SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING',original_completion35_status:'NOT_SELECTED',source_origin:{local_path:path.join(base,p),remote_publication:'PENDING_RATE_LIMITED_QUEUE'},independent_review_paths:[rv.path],independent_review_sha256:rv.sha256}};
 rows.push(r);sources.set(mod,source);write(r.source_path,source);
}
const byModule=new Map(rows.map(r=>[r.module,r])),direct=new Map(),external=new Set();
check('Selected24',rows.length===24&&byModule.size===24);
for(const r of rows){
 check('Accepted excluded '+r.module,!accepted.has(r.module));
 check('Actual imports '+r.module,JSON.stringify(r.imports)===JSON.stringify([...sources.get(r.module).matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1])));
 for(const imp of r.imports){if(byModule.has(imp))continue;if(accepted.has(imp))direct.set(imp,accepted.get(imp));else if(/^(Lean\.|Init\.|Std$)/.test(imp))external.add(imp);else throw Error('Unbound import '+r.module+' -> '+imp);}
 for(const ep of r.endpoints)check('Complete endpoint '+ep,scan(sources.get(r.module)).headers.filter(x=>x.endpoint===ep).length===1);
 check('No proof hole '+r.module,!/\b(sorry|admit|axiom)\b/.test(sources.get(r.module)));
 check('No known tactic defects '+r.module,!/\bby_contra\b/.test(sources.get(r.module))&&!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(sources.get(r.module)));
}
const remaining=new Set(byModule.keys()),sorted=[];
while(remaining.size){const next=rows.find(r=>remaining.has(r.module)&&r.imports.every(i=>!remaining.has(i)));check('DAG progress '+sorted.length,!!next);remaining.delete(next.module);sorted.push(next);}
const imported=new Set(rows.flatMap(r=>r.imports).filter(n=>byModule.has(n))),roots=sorted.filter(r=>!imported.has(r.module)).map(r=>r.module),eps=sorted.flatMap(r=>r.endpoints),tuples=[...direct.values()].sort((a,b)=>a.module.localeCompare(b.module));
check('Unique endpoints',new Set(eps).size===eps.length);
const scope={remaining_completion35_targets:16,repaired_actual_failures:3,unchanged_blocked_targets:13,preventive_blocked_successors:0,reviewed_new_sources:8,original35_accepted13_selected:0,same_original_returning_family:true,full_actual_forward_reverse_carries_retained:true,word_only_lemmas_do_not_assert_physical_return_existence:true,no_complete_P196_decision_claimed:true};
const context={accepted501_core_sha256:H(coreText),original_completion35_gate_sha256:H(gateText),original_completion35_bindings_sha256:null,original_completion35_bindings_status:'PENDING_FINAL_ENV_CUSTODY_AND_METADATA',original_run:51802970569,original_job:160150227511,original_attempt:1,original_head:'b46b5169afd98dd2065fe1145de7f95cf5155805',original_passes:13,original_endpoint_audits:24,original_failures:3,original_blocked:13,metadata_execution_context:'LOCAL_NODE_TEXT_HASH_AND_SOURCE_METADATA_ONLY',all_selected_proof_checks:'PENDING',compiler_calls:0,checker_calls:0,numeric_queries:0,native_prepare_calls:0,native_read_intake_calls:0};
const manifest={schema:'p196-completion36-source-manifest/v1',status:'MATHEMATICAL_SELECTION_FIXED_FINAL_ACCEPTED_CONTEXT_PENDING',source_revision:1,accepted_count:501,new_module_count:sorted.length,endpoint_audit_count:eps.length,total_module_count:501+sorted.length,accepted501_core_sha256:H(coreText),accepted_context:context,scope,accepted_direct_dependencies:tuples,external_toolchain_imports:[...external],endpoint_statements_path:'endpoint_statements.json',review_files:reviewBindings.map(r=>r.path),independent_reviews:reviewBindings,targets:sorted};
const registry={Completion36:{modules:sorted.map(r=>r.module),endpoints:eps,endpoint_modules:Object.fromEntries(sorted.flatMap(r=>r.endpoints.map(ep=>[ep,r.module])))}};
const headers=sorted.flatMap(r=>r.endpoints.map(name=>{const h=scan(sources.get(r.module)).headers.find(x=>x.endpoint===name);return{module:r.module,name,header:h.statement,header_sha256:H(h.statement),source_sha256:r.source_sha256,actual_axiom_audit_executed:false};}));
write('manifest.json',J(manifest));write('registry.json',J(registry));write('endpoint_statements.json',J(headers));
write('selection_validation.json',J({context:'LOCAL_NODE_TEXT_HASH_AND_SOURCE_METADATA_ONLY',checks,passed:checks.length,selected_modules:rows.length,endpoints:eps.length,roots,direct_accepted:tuples.length,source_utf8_bytes:rows.reduce((a,r)=>a+r.source_utf8_bytes,0),compiler_calls:0,checker_calls:0,intake_calls:0,remote_calls:0}));
write('selected_sources.json',J({sources:Object.fromEntries(sources)}));
console.log(J({status:manifest.status,modules:rows.length,endpoints:eps.length,roots,direct_accepted:tuples.length,checks:checks.length,manifest_sha256:H(J(manifest)),registry_sha256:H(J(registry))}));
