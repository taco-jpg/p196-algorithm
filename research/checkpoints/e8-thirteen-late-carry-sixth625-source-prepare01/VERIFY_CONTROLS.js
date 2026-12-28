(function VerifyQ13Preparation(index,bodies,H,G){
const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Verification failed: "+id);};
const body=p=>{const b=bodies[p.git_blob];check("ordinary:"+p.git_blob,!!b&&same(G.textPin(b.text),p));return b;};
const obj=p=>JSON.parse(body(p).text),text=p=>body(p).text;
const pinset=new Map();function collect(v){if(!v||typeof v!=="object")return;if(v.git_blob&&v.sha256&&Number.isInteger(v.bytes))pinset.set(v.git_blob,v);for(const x of Object.values(v))collect(x);}
collect(index);for(const p of pinset.values())body(p);
const assembled=eval(text(index.assembler))(index,bodies,H,G),{config,evidence,controls,sourceDocuments}=assembled;
const u=eval(text(index.utilities))(H,G),api=obj(index.current_metadata.API),contract=obj(index.current_metadata.contract),inverse=obj(index.current_metadata.inverse);
for(const [k,a]of Object.entries(controls.artifacts))check("reproduce:control:"+k,a.text===text(index.current[k])&&same(a.pin,index.current[k]));
for(const [k,a]of Object.entries(evidence.artifacts))check("reproduce:evidence:"+k,a.text===text(index.current_metadata[k])&&same(a.pin,index.current_metadata[k]));
const baseDriver=text(index.baseline.driver),curDriver=text(index.current.driver),baseWf=text(index.baseline.workflow),curWf=text(index.current.workflow);
function group(s,g,reverse){if(!reverse){const positions=[];let i=0;while((i=s.indexOf(g.before,i))>=0){positions.push(i);i+=g.before.length;}check("literal:"+g.label+":forward",positions.length===g.count);check("literal:positions:"+g.label,same(positions,g.positions));return s.split(g.before).join(g.after);}check("literal:"+g.label+":reverse-record-count",g.positions.length===g.count);const positions=g.positions.map((p,i)=>p+i*(g.after.length-g.before.length));for(let i=positions.length-1;i>=0;i--){const p=positions[i];check("literal:"+g.label+":reverse-position:"+i,s.slice(p,p+g.after.length)===g.after);s=s.slice(0,p)+g.before+s.slice(p+g.after.length);}const restored=[];let j=0;while((j=s.indexOf(g.before,j))>=0){restored.push(j);j+=g.before.length;}check("literal:"+g.label+":reverse-restored-positions",same(restored,g.positions));return s;}
function regions(s,rs,reverse){const ascending=rs.slice().sort((a,b)=>a.start-b.start);let delta=0;const changes=ascending.map(r=>{const start=r.start+(reverse?delta:0),before=reverse?r.after:r.before,after=reverse?r.before:r.after;delta+=r.after.length-r.before.length;return{...r,start,before,after};});for(const r of changes.slice().reverse()){check("global:"+r.name+":"+(reverse?"reverse":"forward"),s.slice(r.start,r.start+r.before.length)===r.before);s=s.slice(0,r.start)+r.after+s.slice(r.start+r.before.length);}return s;}
let forward=baseDriver;for(const g of inverse.driver.namespace_groups)forward=group(forward,g,false);
forward=group(forward,inverse.driver.source_guard_group,false);forward=regions(forward,inverse.driver.global_regions,false);
check("driver:full-forward",forward===curDriver);
let reverse=regions(curDriver,inverse.driver.global_regions,true);reverse=group(reverse,inverse.driver.source_guard_group,true);
for(const g of inverse.driver.namespace_groups.slice().reverse())reverse=group(reverse,g,true);
check("driver:full-reverse",reverse===baseDriver);
forward=baseWf;for(const g of inverse.workflow.namespace_groups)forward=group(forward,g,false);
forward=group(forward,inverse.workflow.plan_digest_group,false);check("workflow:full-forward",forward===curWf);
reverse=group(curWf,inverse.workflow.plan_digest_group,true);for(const g of inverse.workflow.namespace_groups.slice().reverse())reverse=group(reverse,g,true);
check("workflow:full-reverse",reverse===baseWf);
const jsonPairs={descriptor:[index.baseline.descriptor,index.current.descriptor],proof_plan:[index.baseline.proof_plan,index.current.proof_plan],
static:[index.baseline.static,index.current.static],outer:[index.baseline.outer,index.current.outer],
input_bindings:[index.baseline.bindings,index.current_metadata.input_bindings],source_evidence:[index.baseline_source_capsule,index.current_metadata.source_checks]};
for(const [k,[bp,cp]]of Object.entries(jsonPairs)){const before=obj(bp),after=obj(cp),d=inverse.json[k];check("json:pins:"+k,same(d.before,bp)&&same(d.after,cp));let x=u.clone(before);
for(const r of d.groups){check("json:before:"+k+":"+r.key,(r.key in x)===r.before_exists&&same(x[r.key]??null,r.before));if(r.after_exists)x[r.key]=r.after;else delete x[r.key];}
check("json:key-order:"+k,same(d.before_key_order,Object.keys(before))&&same(d.after_key_order,Object.keys(after)));check("json:forward-key-set:"+k,same(Object.keys(x).sort(),d.after_key_order.slice().sort()));x=Object.fromEntries(d.after_key_order.map(key=>[key,x[key]]));check("json:forward:"+k,JSON.stringify(x,null,2)+"\n"===text(cp));x=u.clone(after);
for(const r of d.groups.slice().reverse()){check("json:after:"+k+":"+r.key,(r.key in x)===r.after_exists&&same(x[r.key]??null,r.after));if(r.before_exists)x[r.key]=r.before;else delete x[r.key];}
check("json:reverse-key-set:"+k,same(Object.keys(x).sort(),d.before_key_order.slice().sort()));x=Object.fromEntries(d.before_key_order.map(key=>[key,x[key]]));check("json:reverse:"+k,JSON.stringify(x,null,2)+"\n"===text(bp));}
const bd=u.declarations(baseDriver),cd=u.declarations(curDriver);check("functions:42",bd.length===42&&cd.length===42&&api.functions.length===42);
for(let i=0;i<bd.length;i++){const x=bd[i],y=cd[i],a=api.functions[i];check("function:name-header:"+x.name,x.name===y.name&&x.header===y.header);
for(const [label,z,s]of [["before",a.before,baseDriver],["after",a.after,curDriver]]){check("function:span:"+x.name+":"+label,s.slice(z.start,z.end)===z.text&&z.text.startsWith(z.header));check("function:identity:"+x.name+":"+label,same(G.textPin(z.text),z.pin)&&same(G.textPin(z.header),z.header_pin));}
check("function:whole:"+x.name,a.whole_body_unchanged===(x.text===y.text)&&same(a.before,x)&&same(a.after,y));}
check("functions:36complete",api.functions.filter(x=>x.whole_body_unchanged).length===36);
check("functions:6changed",same(api.functions.filter(x=>!x.whole_body_unchanged).map(x=>x.name),["common","validate_static","validate_primitive_plan","prepare","checked_staging","freeze"]));
check("functions:five-only-literals",["common","validate_static","prepare","checked_staging","freeze"].every(name=>u.groups(bd.find(x=>x.name===name).text,config.namespace_groups).s===cd.find(x=>x.name===name).text));
const bg=u.globals(baseDriver),cg=u.globals(curDriver),ns=s=>u.groups(s,config.namespace_groups).s;
for(const [k,v]of Object.entries(bg)){if(["STATIC_INPUTS","STAGING","BUNDLE_BINDINGS","SOURCE_PREFIX","TARGET_BINDINGS"].includes(k))continue;check("global:unchanged-or-namespace:"+k,ns(v.raw)===cg[k].raw);}
for(const k of ["BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","B00","UTILITY","LEGACY","PARENT","ACCEPTED","LIMITS","INPUT_VALIDATOR_SHA","NATIVE_RESULT_INTAKE"])check("global:original-identity:"+k,same(bg[k].value,cg[k].value));
check("current:names",cg.BRANCH.value===config.names.branch&&cg.WORKFLOW.value===config.names.workflow&&cg.SOURCE_PREFIX.value===config.names.source_prefix&&cg.NEW_PLAN.value===config.names.new_plan);
const source=sourceDocuments.source.text,S=JSON.parse(sourceDocuments.source_api.text),D=JSON.parse(sourceDocuments.source_dependencies.text),R=JSON.parse(sourceDocuments.complete105.text),peer=JSON.parse(sourceDocuments.peer.text),adopt=JSON.parse(sourceDocuments.adoption.text);
const target=config.target,plan=obj(index.current.proof_plan),outer=obj(index.current.outer),descriptor=obj(index.current.descriptor),staticFiles=obj(index.current.static),binding=obj(index.current_metadata.input_bindings);
check("source:pin",same(G.textPin(source),S.source)&&same(S.source,{git_blob:target.git_blob,sha256:target.sha256,bytes:target.bytes}));
check("source:two-endpoints",same(S.public_endpoint_names,target.endpoints)&&target.endpoints.length===2&&same(peer.scope.public_endpoints,target.endpoints)&&same(adopt.public_endpoints,target.endpoints));
check("source:imports-options",same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),target.imports)&&same([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options));
check("source:1000-depth-preserved",target.options.includes("set_option maxRecDepth 1000"));
check("source:root-author-adoption",adopt.schema==="p196.e8-thirteen-late-carry-root-source-adoption.v1"&&adopt.passed===74&&adopt.failed===0&&adopt.root_bindings.length===74&&adopt.root_bindings.every(x=>x.pass===true)&&adopt.native_acceptance===null&&adopt.source_freeze===null);
check("source:historical-pending-retained",peer.full_author_unit_pending===true&&adopt.historical_pending_flag.includes("closes"));
check("source:no-pending-import",same(S.imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&same(D.pending_imports,[])&&D.historical_reference_only.imported===false&&D.external_corollary_only.imported===false);
for(const d of S.own_declarations){check("source:declaration:"+d.name,source.slice(d.start_utf16,d.end_utf16)===d.text&&source.slice(d.header_start_utf16,d.header_end_utf16)===d.header);check("source:declaration-pin:"+d.name,same(G.textPin(d.text),d.complete_body_computed_pin)&&same(G.textPin(d.header),d.complete_header_computed_pin));}
for(const t of target.intended_types){const d=S.own_declarations.find(x=>x.name===t.name);check("source:public:"+t.name,d.kind==="theorem"&&!d.private&&d.header===t.source_header&&source.slice(t.start_utf16,t.type_end_utf16)===t.statement&&same(G.textPin(t.statement),t.statement_pin));}
const map=obj(index.accepted_input.map),admission=obj(index.accepted_input.admission),sixth=obj(index.accepted_input.sixth_proof),carry=obj(index.accepted_input.carry_proof),tail=obj(index.accepted_input.tail_proof),pa=obj(index.accepted_input.parent_admission);
check("input:actual625",Object.keys(map).length===625&&same(admission.actual_input.map,index.accepted_input.map)&&same(admission.actual_input.receipt,index.accepted_input.receipt)&&same(admission.actual_input.plan,index.accepted_input.plan));
check("input:625-identity",same(binding.input,outer.accepted_input)&&same(plan.native_input,outer.accepted_input)&&same(cg.ACCEPTED.value,outer.accepted_input));
check("input:parent-records-preserved",admission.parent.all624_complete_records_unchanged===true&&same(admission.parent.admission,index.accepted_input.parent_admission)&&pa.predecessor.all623_complete_records_unchanged===true);
check("input:sixth-exact",same(admission.added.source,sixth.source)&&same(admission.added.object,sixth.object)&&same(admission.added.exact_record,map[admission.added.module])&&admission.added.proof_reused_without_recompilation===true);
check("input:carry-exact",same(pa.added_module.source,carry.accepted_source)&&same(pa.added_module.object,carry.accepted_object));
check("required:105-scope",R.order.length===105&&Object.keys(R.records).length===105&&R.pending_provider_count===0&&same(R.actual_input,admission.actual_input)&&same(D.accepted_order,R.order));
const seen=new Set(),ordered=[];function visit(n){if(seen.has(n))return;check("DFS:present:"+n,!!map[n]);seen.add(n);for(const child of map[n].imports)if(child.startsWith("P196."))visit(child);ordered.push(n);}for(const m of target.imports)visit(m);
check("required:exact-DFS",same(ordered,R.order)&&same([...seen].sort(),config.required_names)&&same(D.logical_order,ordered.concat(target.module)));
const positions=Object.fromEntries(R.order.map((x,i)=>[x,i]));for(const n of R.order){check("required:complete-record:"+n,same(R.records[n],map[n]));for(const child of R.records[n].imports)if(child.startsWith("P196."))check("required:topology:"+n+":"+child,positions[child]<positions[n]);}
const sourcePool={[target.module]:source};for(const x of S.complete_supplier_files){const b=bodies[x.pin.git_blob];check("supplier:full:"+x.module,!!b&&same(G.textPin(b.text),x.pin)&&map[x.module].source_sha256===x.pin.sha256);sourcePool[x.module]=b.text;}
for(const x of S.supplier_declarations)check("supplier:span:"+x.module+":"+x.name,sourcePool[x.module].slice(x.start_utf16,x.end_utf16)===x.text&&sourcePool[x.module].slice(x.header_start_utf16,x.header_end_utf16)===x.header&&same(G.textPin(x.text),x.complete_body_computed_pin));
for(const a of S.private_aliases){const ds=S.supplier_declarations.filter(x=>x.module===a.supplier_module&&x.name===a.supplier_declaration&&same(x.complete_body_computed_pin,a.supplier_body_computed_pin));
const ms=S.own_declarations.concat(S.supplier_declarations).filter(x=>x.kind==="macro"&&x.name===a.alias&&same(x.complete_body_computed_pin,a.complete_alias_computed_pin));
check("supplier:private-alias:"+a.alias,ds.length===1&&ds[0].private===true&&ms.length===1&&sourcePool[a.defining_module].includes(ms[0].text)&&same(ds[0].source,a.supplier_source));}
check("API:source-authority",same(api.source.pin,S.source)&&same(api.source.root_adoption,sourceDocuments.adoption.pin)&&api.source.compiled===false&&api.source.pending_provider_count===0);
check("API:inverse-current",same(api.exact_inverse,index.current_metadata.inverse)&&same(api.current,index.current));
const oldPlan=obj(index.baseline.proof_plan);
check("original:465-evidence-exact",same(plan.evidence.slice(0,465),oldPlan.evidence.slice(0,465))&&plan.evidence.length===482);
check("original:21-support-exact",same(plan.support_files.slice(0,21),oldPlan.support_files.slice(0,21))&&plan.support_files.length===30);
check("stage:exact-ordered-evidence",same(plan.evidence.slice(465),outer.staging.evidence_copies.concat(outer.staging.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes}))));
check("stage:exact-ordered-controls",same(plan.support_files.slice(21),outer.staging.source_control_bindings.map(({path,sha256,bytes})=>({path,sha256,bytes})))&&same(plan[config.names.stage_key].source_control_installations,outer.staging.source_control_bindings));
check("stage:all105-counts",outer.staging.required_project_dependency_count===105&&same(outer.staging.required_project_dependency_names,config.required_names)&&same(plan[config.names.stage_key].accepted_dependency_names,config.required_names));
check("stage:counts",staticFiles.bundle_files.length===16&&staticFiles.maintenance_files.length===4&&outer.staging.fresh_write_count===28&&outer.staging.source_control_bindings.length===9);
check("scope:newtarget-only",same(plan.target_order,[target.module])&&same(Object.keys(plan.modules),[target.module])&&same(plan.modules[target.module],controls.targetBinding)&&!map[target.module]);
check("scope:no-proof-repetition",plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false&&plan.scope.mathematical_acceptance_claimed===false);
for(const x of api.unchanged_helpers){check("helper:full:"+x.pin.git_blob,same(G.textPin(x.text),x.pin)&&x.body_unchanged===true);const old=obj(index.baseline.api).unchanged_helpers.find(y=>y.pin.git_blob===x.pin.git_blob);check("helper:unchanged:"+x.pin.git_blob,same(x,old));}
const guard=text(index.current.guard),oldguard=text(index.baseline.guard);
check("guard:exact-actual-ancestry",guard.includes(api.source_schema_adapter.unchanged_admission_ancestry_text)&&oldguard.includes(api.source_schema_adapter.unchanged_admission_ancestry_text));
check("guard:exact-supplier-validation",guard.includes(api.source_schema_adapter.unchanged_supplier_and_private_alias_validation_text)&&oldguard.includes(api.source_schema_adapter.unchanged_supplier_and_private_alias_validation_text));
check("guard:explicit-current-capsule",guard.includes('p196.e8-thirteen-late-carry-exact-source-review-evidence.v1')&&guard.includes('adoption["root_bindings"]')&&guard.includes('author_custody["status"] == "FULL_CLOSED_UNCOMPILED"'));
const runtime=obj(index.current_metadata.runtime),parent=obj(index.current_metadata.parent_paths);
check("runtime:135-unique",runtime.paths.length===135&&new Set(runtime.paths.map(x=>x.path)).size===135&&runtime.new_paths===27&&runtime.inherited_paths===108);
const a=curWf.indexOf("          sparse-checkout: |"),z=curWf.indexOf("\n      - ",a);const sparse=curWf.slice(a,z).split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
check("workflow:135-explicit-consumers",same(sparse,runtime.paths.map(x=>x.path)));
const paths=new Map(runtime.paths.map(x=>[x.path,x]));
for(const row of runtime.paths){check("runtime:regular:"+row.path,/^[0-9a-f]{40}$/.test(row.git_blob)&&Number.isInteger(row.bytes)&&row.bytes>0&&!row.path.includes("*")&&!row.path.includes(".."));
if(row.source==="inherited_ROOT176")check("runtime:inherited:"+row.path,parent.leaves[row.path]?.sha===row.git_blob&&parent.leaves[row.path]?.mode==="100644"&&parent.leaves[row.path]?.type==="blob");
if(!row.opaque){const b=bodies[row.git_blob];check("runtime:full-ordinary:"+row.path,!!b&&same(G.textPin(b.text),{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes}));}
else check("runtime:opaque-metadata-only:"+row.path,!Object.hasOwn(bodies,row.git_blob)&&row.source==="inherited_ROOT176");}
for(const [sha,node]of Object.entries(parent.nodes))check("runtime:parent-tree:"+sha,node.truncated===false&&G.treeHash(node.tree)===sha);
for(const x of staticFiles.bundle_files){const row=paths.get(config.names.checkpoint+"/"+x.path);check("runtime:bundle:"+x.path,!!row&&row.sha256===x.sha256&&row.bytes===x.bytes);}
for(const x of staticFiles.maintenance_files){const row=paths.get(config.names.controls+"/"+x.path);check("runtime:maintenance:"+x.path,!!row&&row.sha256===x.sha256&&row.bytes===x.bytes);}
for(const x of outer.staging.source_control_bindings){const row=paths.get(x.control_path);check("runtime:installed-control:"+x.role,!!row&&row.sha256===x.sha256&&row.bytes===x.bytes);}
for(const [k,x]of Object.entries(outer.helpers)){const row=paths.get(x.path);check("runtime:helper:"+k,!!row&&row.sha256===x.sha256&&row.bytes===x.bytes);}
check("runtime:source-overlay-before-recovery",curDriver.indexOf("install_input_controls(c,")<curDriver.indexOf("original_recovered(c,")||cd.find(x=>x.name==="restore").text.indexOf("install_input_controls")<cd.find(x=>x.name==="restore").text.indexOf("original_recovered"));
check("limits:unchanged",same(outer.limits,obj(index.baseline.outer).limits)&&same(plan.limits,oldPlan.limits)&&same(contract.limits,outer.limits));
check("workflow:fixed-gates",curWf.includes("timeout-minutes: 100")&&curWf.includes("PYTHONOPTIMIZE: '0'")&&curWf.includes("cancel-in-progress: false"));
check("workflow:receipt-status",curWf.includes("THIRTEEN_LATE_CARRY_SOURCE_PREPARATION_AND_PRESERVATION_PASS")&&curWf.includes("original_accepted_proofs_retried=False"));
check("contracts:uninvoked",["actual_source_freeze","actual_local_commit","actual_local_tree","actual_source_bundle","actual_source_plan","native_result"].every(k=>contract[k]===null)&&contract.accepted_recompile===false&&contract.accepted_replay===false);
check("contracts:fixed-parent",same(contract.fixed_parent,config.fixed_parent)&&same(runtime.fixed_parent,config.fixed_parent));
return{schema:"p196.e8-thirteen-late-carry-source01-author-static-checks.v1",status:"STATIC_DERIVATION_API_INPUT_RUNTIME_SCOPE_PASS_NO_EXECUTION",passed:checks.length,failed:0,checks,compiler_calls:0,accepted_proof_replays:0,runtime_actions:0};
})
