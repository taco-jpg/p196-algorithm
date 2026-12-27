(function audit(){
const n="core02_consumer_crop623_source_prepare02_",H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootRecoveryGitUtilitiesSource"));
const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function c(id,pass,details={}){checks.push({id,pass:!!pass,details});}
const cfg=load(n+"config"),old=load(n+"baseline_driver_raw"),cur=load(n+"driver_raw"),bs=load(n+"baseline_spans"),ns=load(n+"current_spans");
const st=load(n+"staging"),s=load(n+"static"),p=load(n+"proof_plan"),op=load(n+"baseline_proof_plan"),desc=load(n+"descriptor"),od=load(n+"baseline_descriptor"),dep=load(n+"complete101"),map=load(n+"actual_crop623_map");
const body=pin=>load(n+"body_"+pin.git_blob);
const pin3=x=>Object.fromEntries(["git_blob","sha256","bytes"].map(k=>[k,x[k]]));
const path3=x=>Object.fromEntries(["path","sha256","bytes"].map(k=>[k,x[k]]));
const repair=load(n+"repair_author"),rp=load(n+"repair_peer"),rc=JSON.parse(body(rp.checks.pin).text),cust=load(n+"repair_custody"),rev=load(n+"source_revision");
const newCore=body(rev.source).text,oldCore=body(rev.baseline_source).text;
c("repair.current_source_pin",eq(G.textPin(newCore),rev.source));
c("repair.baseline_source_pin",eq(G.textPin(oldCore),rev.baseline_source));
c("repair.forward_exact",oldCore.split(repair.repair.old).length===2&&oldCore.replace(repair.repair.old,repair.repair.new)===newCore);
c("repair.reverse_exact",newCore.split(repair.repair.new).length===2&&newCore.replace(repair.repair.new,repair.repair.old)===oldCore);
c("repair.delta60",G.textPin(newCore).bytes-G.textPin(oldCore).bytes===60);
c("driver.functions42",bs.length===42&&ns.length===42);
const altered=[];
for(let i=0;i<bs.length;i++){
 const a=bs[i],b=ns[i];c("function.name."+a.name,a.name===b.name);
 if(a.text!==b.text)altered.push(a.name);
 c("function.body."+a.name,eq(G.textPin(b.text),G.textPin(a.text))||["validate_static","build_actual_specification","validate_primitive_plan","prepare"].includes(a.name),{baseline:G.textPin(a.text),current:G.textPin(b.text),byte_identical:a.text===b.text});
}
c("driver.exact_four_changed_functions",eq(altered,["validate_static","build_actual_specification","validate_primitive_plan","prepare"]));
function textInverse(key,baseline,current){
 let x=baseline;const groups=load(n+key);
 for(const g of groups){
  c(key+"."+g.id+".before",eq(G.textPin(x),g.before_pin));
  const pos=[];for(let j=0;(j=x.indexOf(g.old_text,j))>=0;j+=g.old_text.length)pos.push(j);
  c(key+"."+g.id+".positions",eq(pos,g.positions_before_utf16)&&pos.length===g.count);
  x=x.split(g.old_text).join(g.new_text);c(key+"."+g.id+".after",eq(G.textPin(x),g.after_pin));
 }
 c(key+".whole_forward",x===current);
 for(const g of [...groups].reverse()){
  for(let i=g.positions_before_utf16.length-1;i>=0;i--){const at=g.positions_before_utf16[i];c(key+"."+g.id+".reverse_region."+i,x.slice(at,at+g.new_text.length)===g.new_text);x=x.slice(0,at)+g.old_text+x.slice(at+g.new_text.length);}
 }
 c(key+".whole_inverse",x===baseline);
}
textInverse("driver_groups",old,cur);textInverse("workflow_groups",load(n+"baseline_workflow_raw"),load(n+"workflow_raw"));
for(const [name,j]of Object.entries(load(n+"json_groups"))){
 c("json."+name+".forward_and_reverse",j.forward_exact&&j.reverse_exact);
 c("json."+name+".current_pin",eq(j.current,load(n+name+"_pin")));
 for(const root of new Set([...j.baseline_key_order,...j.current_key_order]))if(!j.groups.some(g=>g.key===root))c("json."+name+".unchanged."+root,eq(load(n+"baseline_"+name)[root],load(n+name)[root]));
}
const changedConstants=new Set(["BRANCH","WORKFLOW","C11","STATIC_INPUTS","INPUT_CHECKPOINT","STAGING","BUNDLE_BINDINGS","NEW_PLAN","EVIDENCE_PREFIX","LOCAL_BRANCH","TARGET_BINDINGS"]);
for(const [name,v]of Object.entries(load(n+"baseline_constants")))if(!changedConstants.has(name))c("constant.unchanged."+name,cur.includes(v.raw));
c("current.branch",load(n+"outer").branch===cfg.branch);
c("current.workflow",load(n+"outer").workflow_path===cfg.workflow);
c("current.runner",eq(load(n+"outer").runner,{path:cfg.controls_directory+"/hosted_primitive_two_prepare.py",sha256:load(n+"driver_pin").sha256,bytes:load(n+"driver_pin").bytes}));
c("current.static_prefix",s.input_checkpoint_prefix===cfg.checkpoint&&st.input_checkpoint_prefix===cfg.checkpoint);
c("current.source_branch",p.branch===cfg.local_branch&&st.source_branch===cfg.local_branch);
c("current.plan_path",st.source_plan_path===cfg.source_plan_path);
c("current.descriptor_revision",eq(desc.core02_source_revision,rev)&&eq(p.projected_core_consumer_crop623_staging.core02_source_revision,rev));
c("current.review_bindings",eq(desc.current_source_reviews,st.current_mathematical_reviews)&&eq(p.projected_core_consumer_crop623_staging.current_source_reviews,st.current_mathematical_reviews));
c("scope.two19",p.target_order.length===2&&p.scope.printed_endpoints===19&&eq(p.scope.endpoint_counts,[6,13])&&eq(p.modules,load(n+"targets")));
c("scope.accepted_crop623",eq(p.native_input,load(n+"baseline_constants").ACCEPTED.value)&&p.native_input.pairs===623);
c("scope.dependency101",dep.count===101&&Object.keys(dep.records).length===101&&st.required_project_dependency_count===101);
c("scope.unchanged_inherited_propositions",eq(desc.scope,od.scope)&&eq(p.scope,op.scope)&&eq(p.target_counts,op.target_counts));
const componentApi=JSON.parse(body(st.component_api).text),oldPeer=JSON.parse(body(st.current_mathematical_reviews.core).text);
for(let i=0;i<desc.targets.length;i++){
 const t=desc.targets[i],a=od.targets[i],raw=body(t).text,oldraw=body(a).text;
 c("source."+i+".hash",eq(G.textPin(raw),pin3(t)));
 c("source."+i+".imports",eq([...raw.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports));
 c("source."+i+".options",eq([...raw.matchAll(/^set_option .+$/gm)].map(m=>m[0]),t.options));
 c("source."+i+".namespace",eq([...raw.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[t.namespace]));
 c("source."+i+".no_prohibited_tokens",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(raw)));
 c("source."+i+".all_old_types",eq(t.intended_types,a.intended_types));
 c("source."+i+".print_order",eq([...raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>t.namespace+"."+m[1]),t.endpoints));
 const reviewed=oldPeer.source_files.find(x=>x.module===t.module);
 c("source."+i+".current_or_unchanged_pin",eq(i===0?rev.source:pin3(reviewed),pin3(t)));
 for(const v of t.intended_types){
  c("public_header."+v.endpoint,raw.split(v.source_header).length===2&&oldraw.split(v.source_header).length===2);
  c("public_statement."+v.endpoint,eq(G.textPin(v.statement),v.statement_pin)&&componentApi.public_types.find(x=>x.qualified_name===v.endpoint)?.statement===v.statement);
 }
}
c("consumer.full_body_unchanged",desc.targets[1].git_blob===od.targets[1].git_blob&&desc.targets[1].git_blob===rev.consumer_source);
c("scope.accepted_targets_excluded",p.target_order.every(k=>!Object.hasOwn(map,k))&&!p.target_order.includes("P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"));
c("scope.no_new_freeze",desc.actual_source_freeze===null&&desc.native_result===null);
const orig=load(n+"original_local_plan");
c("original.evidence_count465",orig.evidence.length===465);
for(let i=0;i<465;i++)c("original.evidence_full_dictionary."+i,eq(p.evidence[i],orig.evidence[i]));
c("original.evidence_extension",eq(p.evidence,orig.evidence.concat([...st.evidence_copies,...st.actual_metadata].map(path3)))&&p.evidence.length===493);
for(let i=0;i<21;i++)c("original.support_full_dictionary."+i,eq(p.support_files[i],orig.support_files[i]));
c("original.support21plus7",eq(p.support_files,orig.support_files.concat(load(n+"baseline_constants").SOURCE_CONTROL_BINDINGS.value.map(path3)))&&p.support_files.length===28);
c("input.actual_map623",Object.keys(map).length===623);
for(const [name,record]of Object.entries(dep.records))c("input.full_accepted_record."+name,eq(map[name],record));
for(const [name,record]of Object.entries(load(n+"original100").complete_original_records))c("input.original100_record."+name,eq(dep.records[name],record));
const seen=new Set(),edges=[];const order=p.target_order,positions=Object.fromEntries(order.map((x,i)=>[x,i]));
function visit(name,local){
 if(local.has(name))return;
 if(!map[name]){c("dependency.present."+name,false);return;}
 local.add(name);seen.add(name);for(const child of map[name].imports)if(child.startsWith("P196."))visit(child,local);
}
for(const name of order){
 const t=p.modules[name],local=new Set(),internal=[];
 for(const imp of t.imports)if(imp.startsWith("P196.")){if(Object.hasOwn(positions,imp)){c("dependency.predecessor."+name,positions[imp]<positions[name]);internal.push(imp);}else visit(imp,local);}
 if(internal.length)edges.push({module:name,imports:internal});
 c("dependency.closure."+name,eq([...local].sort(),dep.per_target[name].names)&&local.size===st.per_source_project_dependency_counts[name],{count:local.size});
 c("dependency.pending."+name,eq(internal,dep.per_target[name].pending));
}
c("dependency.union101",seen.size===101&&eq([...seen].sort(),Object.keys(dep.records).sort()));
c("dependency.single_edge",eq(edges,st.same_cohort_imports)&&eq(edges,[{module:order[1],imports:[order[0]]}]));
const files=load(n+"bundle_files"),byrel=new Map(files.map(x=>["bundle/"+x.relative_path,x]));
c("inventory.bundle28",files.length===28&&s.bundle_file_count===28&&s.bundle_files.length===28&&byrel.size===28);
for(let i=0;i<files.length;i++){
 const f=files[i];c("inventory.bundle_pin."+f.relative_path,eq(G.textPin(f.text),pin3(f)));
 c("inventory.bundle_projection."+f.relative_path,eq(s.bundle_files[i],{path:"bundle/"+f.relative_path,sha256:f.sha256,bytes:f.bytes}));
}
c("inventory.bundle_bytes",s.bundle_bytes===files.reduce((sum,f)=>sum+f.bytes,0));
for(const f of st.evidence_copies){const item=byrel.get("bundle/"+f.bundle_path);c("inventory.evidence_copy."+f.bundle_path,!!item&&item.sha256===f.sha256&&item.bytes===f.bytes);}
c("inventory.data31",load(n+"data_writes").length===31&&new Set(load(n+"data_writes").map(x=>x.path)).size===31);
c("inventory.total38",load(n+"all_writes").length===38&&st.fresh_write_count===38&&new Set(load(n+"all_writes").map(x=>x.path)).size===38);
c("inventory.sparse121",load(n+"sparse_paths").length===121&&new Set(load(n+"sparse_paths")).size===121);
c("inventory.sparse_complete_bundle",files.every(f=>load(n+"sparse_paths").includes(f.path)));
for(const f of s.maintenance_files){const path=cfg.controls_directory+"/"+f.path;c("inventory.maintenance."+f.path,load(n+"sparse_paths").includes(path));}
const prep=ns.find(x=>x.name==="prepare").text;
c("guard.absence_before_copy",prep.indexOf("need(not os.path.lexists(destination)")<prep.indexOf("for path, source in prepared:")&&prep.indexOf("need(not os.path.lexists(object_path)")<prep.indexOf("for path, source in prepared:"));
c("guard.distinct_roots",prep.includes('c["source_repo"] / relative(path)')&&prep.includes('c["root"] / "accepted_crop623/intake/payload"'));
for(const o of load(n+"new_object_absence"))c("guard.object_not_in_actual_map."+o.module,!Object.values(map).some(r=>r.object===o.path));
c("review.schema",rp.schema==="e8-core19-core02-independent-source-repair-review-v1");
c("review.status",rp.status==="PASS_SOURCE_MATHEMATICS_API_AND_EXACT_INVERSE_REVIEW_ONLY_UNCOMPILED");
for(const [id,value]of [["source",rev.source],["baseline_source",rev.baseline_source],["author_report",rev.author]])c("review.subject."+id,eq(rp.subject[id],value));
c("review.check_pin",eq(rp.checks.pin,rev.checks));
c("review.check_count",rp.checks.count===170&&rp.checks.passed===170&&rp.checks.failed===0);
c("review.no_blocker",eq(rp.blockers,[])&&eq(rp.source_changes_requested,[]));
c("review.no_native_credit",rp.new_mathematical_acceptance===false);
c("review.reused_old_peer",eq(rp.reused_source_peer,pin3(st.current_mathematical_reviews.core)));
c("review.zero_actions",Object.values(rp.actions).every(x=>Number.isInteger(x)&&x===0));
c("checks.schema",rc.schema==="e8-core19-core02-independent-checks-v1");
c("checks.count",rc.count===170&&rc.passed===170&&rc.failed===0&&rc.checks.length===170);
c("checks.all_pass",rc.checks.every(x=>x.pass===true));
c("repair.schema",repair.schema==="e8-core19-core02-arithmetic-proof-repair-v1");
c("repair.subjects",eq(repair.source,rev.source)&&eq(repair.baseline_source,rev.baseline_source)&&repair.consumer_source_unchanged===rev.consumer_source);
c("repair.flags",repair.compiled===false&&repair.new_mathematical_acceptance===false&&repair.repair.forward_exact===true&&repair.repair.inverse_exact===true&&repair.repair.public_statement_changes===false&&repair.repair.other_source_bytes_unchanged===true);
c("custody.schema",cust.schema==="e8-core19-core02-independent-review-custody-v1");
c("custody.status",cust.status==="CLOSED_COMPLETE_GIT_AND_LIBRARY_READBACK_SOURCE_ONLY_UNCOMPILED");
c("custody.subjects",eq(cust.source,rev.source)&&eq(cust.review,rev.peer)&&eq(cust.checks,rev.checks)&&cust.complete_payload_readbacks===true);
for(const [name,field]of [["core02","peer"],["core02_checks","checks"],["core02_author","author"],["core02_custody","custody"]])c("revision.current_review."+name,eq(pin3(st.current_mathematical_reviews[name]),rev[field]));
c("revision.scope",rev.schema==="e8-core19-core02-exact-source-revision-binding-v1"&&rev.changed_regions===1&&rev.delta_bytes===60&&rev.core_public_endpoints===6&&rev.consumer_public_endpoints===13&&rev.namespace==="NeutralNineCap.EightBulkPhaseEightPredecessorTransition"&&rev.original_source_packet_is_historical===true&&rev.old_component_is_input_helper_and_type_compatibility_authority===true&&rev.compiled===false);
const pre=load(n+"parent_preflight"),baseline=load(n+"baseline_preflight"),bm=new Map(baseline.bindings.map(x=>[x.path,x]));
for(const x of pre.bindings.filter(x=>x.status==="PRESENT"&&bm.has(x.path)))c("checkout.unchanged_existing."+x.path,x.entry.sha===bm.get(x.path).entry.sha&&x.entry.mode===bm.get(x.path).entry.mode);
for(const a of load(n+"required_aliases"))c("checkout.exact_alias."+a.path,bm.get(a.path)?.entry.sha===a.git_blob&&pre.bindings.find(x=>x.path===a.path)?.status==="ABSENT");
c("checkout.aliases11",load(n+"required_aliases").length===11);
c("checkout.canonical_core02",pre.bindings.find(x=>x.path===desc.targets[0].path)?.entry.sha===rev.source.git_blob);
const executed=load(n+"root122_state").current.ProjectedBoundaryCore.first_source_preparation;
c("baseline.executed_run",String(executed.run)===String(52058690096)||executed.run?.id===52058690096);
c("baseline.executed_root",load(n+"executed_root_review").status==="ACCEPT_GENUINE_CURRENT_PREPARATION_REVIEW_AND_EXACT_BOUND_INPUT_READY_FIRST_SOURCE_PREPARATION"&&executed.current_conclusion==="success");
c("limits.same_outer",eq(load(n+"outer").limits,load(n+"baseline_outer").limits));
c("limits.same_native",eq(p.limits,op.limits)&&eq(p.runtime,op.runtime));
c("controls.same_helpers",eq(load(n+"outer").helpers,load(n+"baseline_outer").helpers)&&eq(load(n+"outer").artifacts,load(n+"baseline_outer").artifacts)&&eq(load(n+"outer").accepted_input,load(n+"baseline_outer").accepted_input)&&eq(load(n+"outer").source,load(n+"baseline_outer").source)&&eq(load(n+"outer").original_intake,load(n+"baseline_outer").original_intake));
const report={schema:"e8-core02-consumer-crop623-source-prepare02-author-static-checks-v1",status:checks.every(x=>x.pass)?"ALL_STATIC_CHECKS_PASS_SOURCE_ONLY":"STATIC_CHECKS_REQUIRE_CORRECTION",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,limitations:["No Python, Lean, restoration, source staging, or native process was invoked.","Saved ordinary immutable source and metadata only; no original archive, log, or opaque body acquisition.","Original source checkout absence is enforced by retained runtime guards; the local source tree is not published as a remotely readable Git tree."]};
store(n+"author_static_checks",report);return{count:report.count,passed:report.passed,failed:report.failed,failures:checks.filter(x=>!x.pass)};
})