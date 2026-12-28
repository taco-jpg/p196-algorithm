(function VerifyQ14Source03PreparationPreflight(index,bodies,H,G){
const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);},read=p=>{const x=bodies[p.git_blob];check("body:"+p.git_blob,!!x&&eq(G.textPin(x.text),p));return x.text;},obj=p=>JSON.parse(read(p));
const scope=obj(index.scope),packet=obj(index.baseline_packet),admission=obj(index.baseline_execution_admission),api=obj(index.baseline_api),checkout=obj(index.baseline_checkout),contract=obj(index.baseline_contract),baselinePaths=obj(index.executed_baseline_paths),parentPaths=obj(index.parent_paths),classification=obj(index.parent_classification),map=obj(index.actual_map),newAPI=obj(index.provisional_api),dep=obj(index.provisional_dependencies),required=obj(index.current_required105),driver=read(index.baseline_controls.driver),source=read(index.provisional_source),plan=obj(index.baseline_controls.proof_plan);
check("baseline:successful-execution",admission.producer.head==="3df6cb18e2b73171804d2d65954a63a56b947149"&&admission.producer.run===52317674662&&admission.producer.job===161804048610&&admission.producer.conclusion==="success");
check("baseline:actual-plan",eq(admission.actual_source_plan,index.baseline_controls.proof_plan)&&eq(packet.selected_controls,index.baseline_controls));
check("baseline:actual-input",admission.accepted_input.identity.pairs===625&&eq(admission.accepted_input.map,index.actual_map)&&eq(admission.accepted_input.identity,dep.accepted_input.identity));
check("baseline:control-peer",eq(admission.producer.genuine_handoff,index.baseline_control_peer));
check("baseline:function-count",api.function_count===42&&api.functions.length===42);
for(const f of api.functions){const a=f.after;check("baseline:whole-function:"+f.name,driver.slice(a.start_utf16,a.end_utf16)===a.text&&eq(G.textPin(a.text),a.pin));check("baseline:header:"+f.name,driver.slice(a.header_start_utf16,a.header_end_utf16)===a.header&&eq(G.textPin(a.header),a.header_pin));}
check("baseline:primitive-validator",eq(api.functions.find(f=>f.name==="validate_primitive_plan").after.pin,api.validation_adapter));
check("baseline:legacy-evidence-count",plan.evidence.length===484&&plan.support_files.length===30&&plan.fourteen_seventh_boundary_carry625_staging.source_control_installations.length===9);
check("baseline:18-bundle-files",JSON.parse(read(index.baseline_controls.static)).bundle_files.length===18);
check("scope:non-runnable",scope.status==="BASELINE_INPUT_BINDING_ONLY_TARGET_ADAPTER_NOT_SEALED"&&scope.final_source_review===null&&scope.final_source_root_adoption===null&&scope.target_adapter===null&&scope.target_candidate===null);
check("scope:next-sequence",scope.source_revision==="SOURCE03"&&scope.preparation_sequence===2&&scope.first_for_current_source===true&&scope.names.branch!==packet.branch);
check("scope:fixed-root177",scope.fixed_parent.commit==="560d41a94b4d595131523441ea3c93cfe2bfe92a"&&scope.fixed_parent.tree==="95b74886c5be9f402145694d45a424fe2f4ec031"&&parentPaths.root===scope.fixed_parent.tree);
check("scope:future-null",["actual_source_freeze","actual_source_commit","actual_source_tree","actual_source_plan","actual_source_bundle","native_result"].every(k=>scope[k]===null));
check("source:identity",eq(G.textPin(source),newAPI.source)&&eq(newAPI.source,index.provisional_source)&&eq(dep.source,index.provisional_source));
check("source:pending-adoption",newAPI.compiled===false&&newAPI.pending_mathematical_providers.length===0&&dep.pending_source_dependencies.length===0);
check("source:unchanged-imports",eq(newAPI.imports,admission.public_endpoints.length===2?["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]:[]));
check("source:25-current-declarations",newAPI.own_declarations.length===25&&newAPI.supplier_declarations.length===83&&newAPI.complete_supplier_files.length===16);
for(let n=0;n<2;n++){const a=newAPI.public_endpoints[n],old=admission.public_endpoints[n];check("source:exact-public-header:"+n,a.name===old.endpoint&&a.header===old.source_header&&source.includes(a.header));check("source:explicit-inlets:"+n,a.header.includes("(he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=1)"));}
check("required:same-full-record-set",Object.keys(required.records).length===105&&Object.keys(dep.records).length===105&&eq(required.records,dep.records));
const oldRequired=obj(index.baseline_controls.required105);check("required:old-records-unchanged",eq(oldRequired.records,dep.records));
const seen=new Set(),order=[];function dfs(n){if(seen.has(n))return;check("required:accepted-present:"+n,!!map[n]);seen.add(n);for(const child of map[n].imports)if(child.startsWith("P196."))dfs(child);order.push(n);}for(const n of newAPI.imports)dfs(n);
check("required:exact-current-DFS",order.length===105&&eq(order,dep.ordered_required_modules)&&eq(order,required.ordered_required_modules));
const positions=new Map(order.map((n,j)=>[n,j]));let edges=0;
for(const n of order){check("required:complete-record:"+n,eq(dep.records[n],map[n]));for(const child of map[n].imports)if(child.startsWith("P196.")){edges++;check("required:dependency-before-consumer:"+n+":"+child,positions.has(child)&&positions.get(child)<positions.get(n));}}
check("required:159-edges",edges===159);
check("required:historical-target-qualified",required.target==="P196.NeutralNineCap.EightBulkUpperTailTenRefinement"&&required.target!==newAPI.module&&scope.qualifications.some(x=>x.includes("historical UpperTail target")));
check("baseline:complete-paths",baselinePaths.root===admission.producer.tree&&baselinePaths.requested.length===137&&baselinePaths.missing.length===0);
for(const[sha,node]of Object.entries(baselinePaths.nodes))check("baseline:canonical:"+sha,node.sha===sha&&node.truncated===false&&G.treeHash(node.tree)===sha);
for(const[sha,node]of Object.entries(parentPaths.nodes))check("parent:canonical:"+sha,node.sha===sha&&node.truncated===false&&G.treeHash(node.tree)===sha);
let shared=0,specific=0,opaque=0;
for(const row of checkout.paths){const b=baselinePaths.leaves[row.path];check("baseline:path:"+row.path,b&&b.mode==="100644"&&b.type==="blob"&&b.sha===row.git_blob&&b.size===row.bytes);
if(row.source==="candidate_addition"){specific++;check("parent:old-specific-absent:"+row.path,!parentPaths.leaves[row.path]);}else{shared++;const a=parentPaths.leaves[row.path];check("parent:shared-exact:"+row.path,a&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha&&a.size===b.size);}if(row.opaque)opaque++;}
check("parent:108-shared-29-specific",shared===108&&specific===29&&classification.shared_exact===true&&classification.missing_paths_are_only_old_source_specific===true);
return{schema:"p196.q14-source03-first-preparation-preflight-checks.v1",status:"BASELINE_ACTUAL_INPUT_AND_PARENT_BINDINGS_PASS_TARGET_ADOPTION_PENDING",passed:checks.length,failed:0,checks,accepted_records:105,dependency_edges:159,baseline_paths:137,shared_parent_paths:108,source_specific_paths_to_supply:29,opaque_entries_checked_as_metadata_only:opaque,target_adapter_sealed:false,candidate_created:false,compiler_calls:0,original_requests:0,ownlog_requests:0,opaque_body_reads:0,LOCAL_object_reads:0,refs:0,runtime:0};
})
