"use strict";
// History04 DATA-only author binding helpers. No native, restoration, proof, accepted-object, commit, ref or activation invocation.
// The load(...) references resolve only to the exact immutable source/data authorities named in the published intake.

const pinOf = function(raw){const F=k=>Function("return ("+load(k)+")")(),utf8=F("DataUtf8Function"),b=utf8(raw),h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F("DataSha1BytesFunction")(all),sha256:F("DataSha256BytesFastFunction")(b),bytes:b.length,mode:292};};

const gitTreeId = function(entries){const utf8=eval("("+load("DataUtf8Function")+")"),sha1=eval("("+load("DataSha1BytesFunction")+")");const ordered=entries.map(e=>({path:e.path,mode:e.mode==="040000"?"40000":e.mode,type:e.type,sha:e.sha})).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});const chunks=[];let total=0;for(const e of ordered){if(e.path.includes("/")||!/^([0-9a-f]{40})$/.test(e.sha))throw Error("Invalid direct tree entry");const h=utf8(e.mode+" "+e.path+"\0"),b=Uint8Array.from(e.sha.match(/../g).map(x=>parseInt(x,16)));chunks.push(h,b);total+=h.length+b.length;}const header=utf8("tree "+total+"\0"),raw=new Uint8Array(header.length+total);raw.set(header);let at=header.length;for(const b of chunks){raw.set(b,at);at+=b.length;}return sha1(raw);};

const buildTree = function(files){const id=eval("("+load("history03_git_tree_id_function")+")"),direct=new Map([["",[]]]);for(const [path,p]of Object.entries(files)){const seg=path.split("/");if(seg.some(x=>!x||x==="."||x===".."))throw Error("Unsafe tree path");for(let i=1;i<seg.length;i++){const dir=seg.slice(0,i).join("/");if(!direct.has(dir))direct.set(dir,[]);}const dir=seg.slice(0,-1).join("/");direct.get(dir).push({path:seg.at(-1),mode:"100644",type:"blob",sha:p.blob});}const ordered=[...direct.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length||a.localeCompare(b)),dirs={};for(const path of ordered){const entries=direct.get(path),sha=id(entries);dirs[path]={sha,entries};if(path){const seg=path.split("/"),parent=seg.slice(0,-1).join("/");direct.get(parent).push({path:seg.at(-1),mode:"040000",type:"tree",sha});}}return{root:dirs[""].sha,directories:dirs,leaf_count:Object.keys(files).length,directory_count:Object.keys(dirs).length};};

const makeTopLevelDelta = function(beforeRaw,afterRaw){const b=JSON.parse(beforeRaw),a=JSON.parse(afterRaw),records=[];for(const key of new Set([...Object.keys(b),...Object.keys(a)])){const be=Object.hasOwn(b,key),ae=Object.hasOwn(a,key);if(be===ae&&JSON.stringify(b[key])===JSON.stringify(a[key]))continue;records.push({key,before_exists:be,after_exists:ae,...(be?{before:b[key]}:{}),...(ae?{after:a[key]}:{})});}return{before_order:Object.keys(b),after_order:Object.keys(a),records};};

const applyTopLevelDelta = function(raw,delta,reverse){const o=JSON.parse(raw);for(const r of delta.records){const present=reverse?r.after_exists:r.before_exists,value=reverse?r.after:r.before;if(Object.hasOwn(o,r.key)!==present||(present&&JSON.stringify(o[r.key])!==JSON.stringify(value)))throw Error("Delta precondition "+r.key);const want=reverse?r.before_exists:r.after_exists;if(want)o[r.key]=reverse?r.before:r.after;else delete o[r.key];}const ordered=Object.fromEntries((reverse?delta.before_order:delta.after_order).map(k=>[k,o[k]]));return JSON.stringify(ordered,null,2)+"\n";};

const auditCompleteInner = function(input,pinOf,treeBuilder,makeDelta,applyDelta){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const cut=JSON.parse(input.cut.raw),reg=JSON.parse(input.registry.raw),meta=JSON.parse(input.metadata.raw),old=JSON.parse(input.old_manifest.raw),stage=input.stage,files=stage.files;
ck("frozen.parent",cut.parent.commit==="48d2571200401d66469ed7a15aa23c3905d15aac"&&cut.parent.root_tree==="7721345384f160444fae0f6ea2f959d091eea3e5");
ck("source.scope",eq(cut.counts,{accepted_pairs:140,accepted_members:280,accepted_raw_member_bytes:73743076,accepted_project_edges:231,targets:13,prints:28,source_bytes:265535,direct_target_project_edges:16}));
ck("inherited.count",stage.inherited.length===156&&Object.keys(old.files).length===156);
ck("inherited.moves",Object.keys(stage.moves).length===8&&stage.inherited.filter(x=>!x.changed_path).length===148);
for(const row of stage.inherited){ck("inherited.pin:"+row.original_path,eq(row.pin,old.files[row.original_path])&&eq(files[row.current_path],row.pin));ck("inherited.path:"+row.original_path,row.current_path===(stage.moves[row.original_path]||row.original_path));}
ck("locators.count",stage.locators.length===156&&new Set(stage.locators.map(x=>x.current_path)).size===156);
const oldLocatorMap=new Map(old.inherited_record_locators.map(x=>[x.current_path,x]));
for(const l of stage.locators){const path=l.history03_path,oldL=oldLocatorMap.get(path);if(oldL){ck("locator.old:"+path,l.original_record_path===oldL.original_record_path&&eq(l.section_pin,oldL.section_pin)&&l.section_index===oldL.section_index);}else{const sec=old.sections.find(x=>x.paths.includes(path));ck("locator.previous32:"+path,!!sec&&l.original_record_path===path&&eq(l.section_pin,sec.pin)&&l.section_index===sec.index);}ck("locator.current:"+path,l.current_path===(stage.moves[path]||path));}
let rawNew=0;
for(const rec of stage.new_records){const v=input.new_texts[rec.key];if(!v){ck("new.exists:"+rec.path,false);continue;}const p=pinOf(v.raw);rawNew+=p.bytes;ck("new.identity:"+rec.path,eq(p3(p),p3(rec.pin))&&eq(files[rec.path],{...rec.pin,role:rec.role}));ck("new.readonly:"+rec.path,rec.pin.mode===292);}
ck("new.count",stage.new_records.length+156===Object.keys(files).length);
ck("new.bytes",rawNew===stage.new_raw_bytes);
ck("all.paths.safe",Object.keys(files).every(p=>!p.startsWith("/")&&!p.split("/").some(x=>!x||x==="."||x==="..")&&!p.includes("\\")));
ck("all.mode292",Object.values(files).every(p=>p.mode===292));
const names=reg.pairs.map(x=>x.module);
ck("accepted140.current",reg.count===140&&names.length===140&&eq(names,Object.keys(meta.modules))&&meta.counts.raw_member_bytes===73743076);
const planPaths=Object.keys(cut.groups).map(g=>"plans/"+g+".json"),hashes=Object.fromEntries(Object.entries(files).filter(([p])=>!planPaths.includes(p)).map(([p,x])=>[p,x.sha256])),prov=Object.fromEntries(Object.entries(hashes).filter(([p])=>p.startsWith("provenance/")));
let totalTargets=0,totalPrints=0,totalSource=0;const union=[];
for(const[group,v]of Object.entries(input.plans)){const p=JSON.parse(v.raw),g=cut.groups[group],baseline=input.plan_baselines[group],delta=makeDelta(baseline.raw,v.raw);
 ck("plan.pin:"+group,eq(p3(pinOf(v.raw)),p3(v.pin))&&files["plans/"+group+".json"].blob===v.pin.blob);
 ck("plan.delta.forward:"+group,applyDelta(baseline.raw,delta,false)===v.raw);ck("plan.delta.reverse:"+group,applyDelta(v.raw,delta,true)===baseline.raw);
 ck("plan.current.modulemap:"+group,eq(p.modules,meta.modules));
 ck("plan.current.input.counts:"+group,p.input_pair_count===140&&p.input_member_count===280&&p.input_raw_bytes===73743076&&p.original_verified_dependency_pairs===140&&p.accepted_project_edge_count===231);
 ck("plan.current.hashmap:"+group,eq(p.control_hashes,hashes));ck("plan.current.provenancemap:"+group,eq(p.provenance_hashes,prov));
 ck("plan.group:"+group,p.group===group&&eq(p.target_order,g.target_order)&&p.group_target_count===g.target_count&&p.group_endpoint_count===g.endpoint_symbols);
 ck("plan.total:"+group,p.new_target_count_total===13&&p.new_endpoint_count_total===28&&p.all_target_source_bytes===265535);
 ck("plan.parent:"+group,eq(p.frozen_checkpoint_parent,cut.parent)&&p.fresh_branch===cut.proposed_branch);
 ck("plan.current.sourcecut:"+group,eq(p3(p.source_cut),p3(input.cut.pin)));
 ck("plan.current.selection.review:"+group,eq(p3(p.source_selection_review),p3(input.selection_review.pin)));
 ck("plan.current.runtime:"+group,p.controller_sha256===input.runtime.controller.pin.sha256&&eq(p3(p.current_collector),p3(input.runtime.collector.pin))&&eq(p3(p.current_collector.pin),p3(input.runtime.collector.pin)));
 ck("plan.current.collector.counts:"+group,p.current_collector.accepted_pair_classifier===140&&p.current_collector.accepted_member_classifier===280);
 ck("plan.current.hydrator:"+group,eq(p3(p.hydrator.source),p3(input.hydrator.pin))&&eq(p3(p.hydrator.manifest),p3(input.restoration_manifest.pin))&&eq(p3(p.hydrator.registry),p3(input.registry.pin))&&p.hydrator.dependency_pairs===140&&p.hydrator.member_count===280&&p.hydrator.raw_member_bytes===73743076);
 ck("plan.restoration.review:"+group,p.hydrator.complete_independent_reviews.some(x=>eq(p3(x.pin),p3(input.restoration_review.pin))));
 ck("plan.runtime.review:"+group,p.runtime_code_source_reviews.some(x=>eq(p3(x.pin),p3(input.runtime_review.pin))));
 ck("plan.no.accepted.execution:"+group,p.existing_modules_recompiled===false&&p.existing_modules_replayed===false&&p.accepted_proof_execution_scheduled===false&&p.new_mathematical_admissions===0&&p.original_rerun===false);
 ck("plan.strict.limits:"+group,eq(p.strict_limits,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,min_free_output_bytes:67108864}));
 ck("plan.shared.report:"+group,p.report_path_contract.environment==="REPORT_RELATIVE_PATH"&&p.report_path_contract.report_prefix===cut.proposed_report_prefix);
 ck("plan.closure:"+group,eq(p.dependency_closure.input_modules,g.closure.accepted_modules)&&eq(p.dependency_closure.all_closure_edges,g.closure.project_edges)&&p.dependency_closure.closure_edge_count===g.closure.edge_count&&p.dependency_closure.consumed_accepted_module_count===g.closure.accepted_count);
 ck("plan.target.edges:"+group,eq(p.project_import_edges,cut.target_project_edges.filter(e=>e.group===group)));
 const ready=new Set(names);let groupBytes=0,groupPrints=0;
 for(const n of p.target_order){const t=p.targets[n],c=cut.targets[n];union.push(n);groupBytes+=t.source_bytes;groupPrints+=t.endpoints.length;
 ck("target.source:"+n,t.source_blob===c.source.blob&&t.source_sha256===c.source.sha256&&t.source_bytes===c.source.bytes&&files[t.control_source].blob===c.source.blob);
 ck("target.contract:"+n,t.module===n&&t.group===group&&eq(t.imports,c.imports)&&eq(t.resource_options,c.resource_options)&&eq(t.endpoints,c.endpoints)&&t.namespace===c.namespace&&t.accepted===false);
 ck("target.print.normalization:"+n,eq(t.printed_endpoint_literals.map(x=>x.includes(".")?x:t.namespace+"."+x),t.endpoints));
 for(const dep of t.imports)ck("target.edge.earlier:"+n+"->"+dep,dep==="Std"||ready.has(dep));ready.add(n);
 for(const r of t.source_reviews)ck("target.review:"+n+":"+r.blob,!!files[r.control_path]&&files[r.control_path].blob===r.blob&&files[r.control_path].sha256===r.sha256&&r.status==="SOURCE_REVIEWED_STRICT_PENDING");
 for(const r of t.source_provenances)ck("target.provenance:"+n+":"+r.blob,!!files[r.control_path]&&files[r.control_path].blob===r.blob&&files[r.control_path].sha256===r.sha256);
 }
 ck("plan.source.bytes:"+group,p.source_bytes===groupBytes&&groupPrints===g.endpoint_symbols);totalTargets+=p.target_order.length;totalPrints+=groupPrints;totalSource+=groupBytes;
}
ck("target.union",totalTargets===13&&new Set(union).size===13&&totalPrints===28&&totalSource===265535);
ck("input.predecessor.not.recompiled",names.includes("P196.Actual196OverflowPredecessor")&&!union.includes("P196.Actual196OverflowPredecessor"));
const built=treeBuilder(files);ck("tree.root.computed",built.root===input.tree.root&&built.leaf_count===Object.keys(files).length);
for(const[path,dir]of Object.entries(built.directories))ck("tree.directory:"+path,dir.sha===input.tree.directories[path].sha);
if(input.remote_tree){const remote=input.remote_tree,expected=new Map(Object.entries(files));ck("remote.tree.identity",remote.sha===built.root&&remote.truncated===false);for(const row of remote.tree){if(row.type==="blob"){const p=expected.get(row.path);ck("remote.leaf:"+row.path,!!p&&row.sha===p.blob&&row.size===p.bytes&&row.mode==="100644");expected.delete(row.path);}else ck("remote.directory:"+row.path,built.directories[row.path]?.sha===row.sha);}ck("remote.all.leaves",expected.size===0);}
return{schema:"p196.actual196-a0-history04.complete-inner-author-data-audit.v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FINDINGS",checks:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),records:checks,scope:{controls:Object.keys(files).length,inherited156:156,same_paths:148,moves:8,new_text_records:stage.new_records.length,new_text_bytes:rawNew,plans:4,nonplan_hashes_each:Object.keys(hashes).length,provenance_hashes_each:Object.keys(prov).length,accepted_pairs:140,accepted_members:280,targets:13,prints:28,old_control_decode:0,accepted_binary_decode:0,helper_invocation:0,proof_invocation:0,original_rerun:0,activation:0}};
};

const encodeCurrentTextSection = function(group,index,total,tree){
 const utf8=eval("("+load("DataUtf8Function")+")"),deflate=eval("("+load("history03_zlib_stored_function")+")"),b64=eval("("+load("DataBase64EncodeFunction")+")"),un64=eval("("+load("DataBase64DecodeFunction")+")"),inflate=eval("("+load("DataInflateZlibFunction")+")"),decode=eval("("+load("DataUtf8DecodeFunction")+")"),pinOf=eval("("+load("foundation1_pin_function")+")");
 const records=[];
 for(const rec of group){const v=load(rec.key);if(!v?.raw)throw Error("Missing new raw text");const p=pinOf(v.raw);if(["blob","sha256","bytes"].some(k=>p[k]!==rec.pin[k]))throw Error("New text identity");const bytes=utf8(v.raw),data=b64(deflate(bytes));const back=decode(inflate(un64(data),bytes.length));if(back!==v.raw)throw Error("Current text codec");records.push({path:rec.path,...p,role:rec.role,encoding:"zlib+base64",data});}
 const section={schema:"p196.actual196-a0-history04.incremental-current-text-section.v1",section:index,total_sections:total,format:"COMPLETE_SEPARATELY_PARSED_JSON",inherited_manifest:load("history03_inner_manifest").pin,full_current_control_tree:tree,raw_record_count:records.length,raw_record_bytes:records.reduce((n,x)=>n+x.bytes,0),records};
 const raw=JSON.stringify(section,null,2)+"\n";return{raw,pin:pinOf(raw),index,records:records.length,raw_bytes:section.raw_record_bytes,paths:records.map(x=>x.path),format:section.format,encoding:"zlib+base64",roundtrip_exact:true};
};

const buildCurrentPlan = function(group){
 const pin=k=>{const v=load(k);if(!v?.pin)throw Error("Missing current authority "+k);return v.pin;},p4=k=>({...pin(k),mode:292}),clone=x=>JSON.parse(JSON.stringify(x));
 const cut=JSON.parse(load("history04_source_cut").raw),s=load("history04_control_staging"),meta=JSON.parse(load("history04_metadata140").raw);
 if(!cut.groups[group])throw Error("Unknown current group");
 const restorationReview=pin("history04_current_restoration_review"),runtimeReview=pin("history04_current_runtime_review"),binding=pin("history04_current_bindings"),design=pin("history04_inner_design");
 const baselineKey=group==="earlier_clock"?"history03_plan_earlier_clock":"history03_plan_history";
 const p=clone(load(baselineKey).json||JSON.parse(load(baselineKey).raw));
 const oldTargets={...load("history03_plan_history").json.targets,...load("history03_plan_earlier_clock").json.targets};
 const pinPath=blob=>{const hits=Object.entries(s.files).filter(([path,v])=>v.blob===blob&&path.startsWith("provenance/"));if(hits.length===0)throw Error("Missing provenance control "+blob);const current=hits.filter(([path])=>path.startsWith("provenance/history04/"));return(current[0]||hits[0])[0];};
 const targetSourceKeys={
 "P196.Actual196AZeroInterior":"history03_interior_repair_source_published",
 "P196.Actual196AZeroEarlierClock":"history03_earlier_repair_source_published",
 "P196.Actual196AZeroTagTwoFourteenInterface":"history04_new_interface",
 "P196.Actual196AZeroTagTwoFourteenPhysical":"history04_new_physical",
 "P196.Actual196AZeroTagTwoFourteenClock":"history04_new_finite",
 "P196.Actual196FourteenBackwardSelector":"history04_new_selector14",
 "P196.Actual196ThreeElevenPredecessor":"history04_new_threeeleven"
 };
 const targets={};
 for(const name of cut.groups[group].target_order){
  const src=cut.targets[name],prior=oldTargets[name],rel=name.replaceAll(".","/");
  let t;if(prior&&prior.source_blob===src.source.blob){t=clone(prior);t.group=group;}
  else{
   const raw=load(targetSourceKeys[name])?.raw;if(!raw)throw Error("Missing current source text "+name);
   t=prior?clone(prior):{module:name,group,source:"sources/"+rel+".lean",object:"lib/"+rel+".olean",control_source:"sources/"+rel+".lean",source_reviews:[],source_provenances:[],accepted:false,new_strict_execution:"NOT_INVOKED",status:"SOURCE_REVIEWED_STRICT_PENDING"};
   Object.assign(t,{group,source_blob:src.source.blob,source_sha256:src.source.sha256,source_bytes:src.source.bytes,imports:clone(src.imports),namespace:src.namespace,resource_options:clone(src.resource_options),endpoints:clone(src.endpoints),printed_endpoint_literals:[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim())});
   const review={blob:src.review.blob,sha256:src.review.sha256,bytes:src.review.bytes,control_path:pinPath(src.review.blob),status:"SOURCE_REVIEWED_STRICT_PENDING",original_review_status:src.review_status,status_adapter:"Runtime descriptor enum only; the exact complete independent review body remains unchanged.",scope_qualification:src.review_qualification};
   if(!t.source_reviews.some(x=>x.blob===review.blob))t.source_reviews.push(review);
   const prov={blob:src.provenance.blob,sha256:src.provenance.sha256,bytes:src.provenance.bytes,control_path:pinPath(src.provenance.blob)};
   if(!t.source_provenances.some(x=>x.blob===prov.blob))t.source_provenances.push(prov);
   if(prior)t.historical_source_review_qualification="The exact current independent repair review binds the new source. Earlier source/API/mathematics reviews and failed original source versions remain historical; every statement, import, option and printed endpoint is preserved.";
  }
  if(!s.files[t.control_source]||s.files[t.control_source].blob!==src.source.blob)throw Error("Target control mismatch "+name);
  targets[name]=t;
 }
 p.schema="p196.hosted-actual196-a0-history04.plan.v1";p.status="FROZEN_SOURCE_REVIEWED_STRICT_PENDING";p.group=group;
 p.controller_sha256=pin("history04_runtime_controller").sha256;p.registry_sha256=pin("history04_registry140").sha256;p.modules=clone(meta.modules);
 p.input_authority="EXACT_HISTORICAL136_PLUS_ROOT_ADMITTED_IMAGE_BLOCKS_NINERUN_PREDECESSOR140";
 p.input_pair_count=140;p.input_member_count=280;p.input_raw_bytes=73743076;p.original_verified_dependency_pairs=140;p.accepted_project_edge_count=231;
 p.input_materialization="The complete independently reviewed four-argument140 helper retains all original136 transport and the unchanged Image/Blocks/NineRun records, appends only the admitted original Predecessor pair, validates all280 raw members, then creates fresh distinct readonly files. It never rebuilds or replays accepted objects.";
 p.accepted_pair_registry=p4("history04_registry140");p.accepted_module_metadata=p4("history04_metadata140");p.input_union_audit=p4("history04_selection_audit");
 p.restoration_manifest=p4("history04_restoration_manifest");p.added_original_root_admissions={...p.added_original_root_admissions,Predecessor:p4("history04_root_predecessor_admission")};
 p.frozen_checkpoint_parent=clone(cut.parent);p.fresh_branch=cut.proposed_branch;p.source_cut=p4("history04_source_cut");p.source_selection_review=pin("history04_root_selection_review");
 p.runtime_code_source_reviews=[{role:"historical_history03_runtime_authority",pin:pin("history04_root_runtime_baseline_review")},{role:"complete_current_history04_runtime_derivative",pin:runtimeReview}];
 p.restoration_source_data_reviews=[{role:"historical_complete139_source_data_authority",pin:pin("history04_base139_complete_review")},{role:"complete_current140_source_data_API_review",pin:restorationReview}];
 p.current_review_bindings=binding;
 p.hydrator={filename:"hydrate_actual196_a0_history140.py",source:p4("history04_restoration_helper"),manifest:p4("history04_restoration_manifest"),registry:p4("history04_registry140"),complete_independent_reviews:[{role:"complete_current140_source_data_API_review",pin:restorationReview}],historical139_complete_review:pin("history04_base139_complete_review"),interface:"hydrate(manifest_path,registry_path,destination,receipt_path)",dependency_pairs:140,members_type:"list",member_count:280,raw_member_bytes:73743076,proof_invocations:0,accepted_proof_rebuilds:0,acceptance_delta:0,transport_retry_elapsed_budget_seconds:300,transport_maximum_retries:3,transport_diagnostics_maximum:4};
 p.report_path_contract={...p.report_path_contract,report_prefix:cut.proposed_report_prefix};p.independent_target_groups=Object.keys(cut.groups);
 p.new_target_count_total=13;p.new_endpoint_count_total=28;p.group_target_count=cut.groups[group].target_count;p.group_endpoint_count=cut.groups[group].endpoint_symbols;
 p.source_bytes=cut.groups[group].target_order.reduce((n,k)=>n+cut.targets[k].source.bytes,0);p.all_target_source_bytes=cut.counts.source_bytes;
 p.source_options_by_module=Object.fromEntries(cut.groups[group].target_order.map(n=>[n,clone(cut.targets[n].resource_options)]));p.targets=targets;p.target_order=clone(cut.groups[group].target_order);
 p.project_import_edges=clone(cut.target_project_edges.filter(x=>x.group===group));
 const cl=cut.groups[group].closure,accepted=new Set(cl.accepted_modules);
 p.dependency_closure={input_modules:clone(cl.accepted_modules),target_order:clone(cut.groups[group].target_order),standard_imports:["Std"],full_restored_input_pairs:140,full_restored_input_files:280,full_restored_input_raw_bytes:73743076,consumed_accepted_module_count:cl.accepted_count,consumed_target_count:cl.target_count,accepted_project_edges:clone(meta.accepted_project_edges.filter(e=>accepted.has(e.from))),target_project_edges:clone(p.project_import_edges),all_closure_edges:clone(cl.project_edges),closure_edge_count:cl.edge_count,scope_qualification:"Every group restores the same exact140 accepted inputs; this lists only the group's consumed closure. No pending source from another independent group is consumed."};
 p.output_path="outputs/hosted_actual196_a0_history04_"+group+"_attempt01";
 const activePlans=Object.keys(cut.groups).map(g=>"plans/"+g+".json");
 p.control_hashes=Object.fromEntries(Object.entries(s.files).filter(([path])=>!activePlans.includes(path)).map(([path,v])=>[path,v.sha256]));
 p.provenance_hashes=Object.fromEntries(Object.entries(p.control_hashes).filter(([path])=>path.startsWith("provenance/")));
 p.current_collector={pin:p4("history04_runtime_collector"),...p4("history04_runtime_collector"),accepted_pair_classifier:140,accepted_member_classifier:280,target_group_counts:Object.fromEntries(Object.entries(cut.groups).map(([n,v])=>[n,[v.target_count,v.endpoint_symbols]])),complete_numeric_assertion_author_audit:p4("history04_runtime_author_audit"),current_runtime_review:runtimeReview,historical_nested_pin_qualification:"The original History03 nested collector pin remains only in the preserved historical plan. Both this plan's nested pin and top-level identity bind the exact current History04 collector."};
 p.input_and_source_history_qualification="All139 original accepted records and order are preserved; only the Root-admitted original Predecessor pair is appended as input140. The two original History03 failed sources are minimally repaired, six blocked source bytes are unchanged, and five independently reviewed sources form separate finite_rows/selectors groups. All original failure records, historical plans and inherited role labels remain unchanged. Only provenance/history04/current_complete_bindings.json determines current source/restoration/runtime readiness.";
 p.original_history03_outcomes=clone(cut.original_outcomes);
 p.history03_plan_authority=pin(baselineKey);p.history03_complete_inner_authority=pin("history04_baseline_history03_root_inner");
 p.history03_historical_source_repair_review=p.source_repair_review;
 p.source_repair_reviews={interior:pin("history04_root_interior_repair_review"),earlier_clock:pin("history04_root_earlier_repair_review")};delete p.source_repair_review;
 p.source_metadata_delta=p4("history04_source_delta");p.original_rerun=false;p.original_predecessor_admitted_input_only=p4("history04_root_predecessor_admission");
 p.current_compact_design=design;
 return p;
};

const buildInnerArtifacts = function(kind){
 const get=k=>{const v=load(k);if(!v?.pin)throw Error("Missing published "+k);return v;},pin=k=>get(k).pin,read=k=>JSON.parse(get(k).raw);
 const c=read("history04_source_cut"),s=load("history04_control_staging"),tree=load("history04_inner_tree"),sections=load("history04_inner_sections"),audit=read("history04_inner_author_audit"),old=read("history03_inner_manifest");
 if(!tree||!sections||!load("history04_inner_plan_deltas"))throw Error("Missing exact tree/sections/plan deltas");
 const groups=Object.fromEntries(Object.entries(c.groups).map(([n,g])=>[n,{targets:g.target_count,prints:g.endpoint_symbols,target_order:g.target_order,source_bytes:g.target_order.reduce((a,k)=>a+c.targets[k].source.bytes,0)}]));
 const plans=Object.entries(groups).map(([group,g])=>{const v=get("history04_plan_"+group),p=JSON.parse(v.raw);return{group,path:"plans/"+group+".json",pin:{...v.pin,mode:292},target_count:g.targets,endpoint_count:g.prints,source_bytes:g.source_bytes,nonplan_hashes:Object.keys(p.control_hashes).length,provenance_hashes:Object.keys(p.provenance_hashes).length};});
 const recordMeta=s.new_records.map(x=>({path:x.path,...x.pin,role:x.role}));
 const total=Object.values(s.files).reduce((a,v)=>a+v.bytes,0),newRaw=s.new_records.reduce((a,v)=>a+v.pin.bytes,0);
 if(total!==old.decoded_bytes+newRaw||newRaw!==s.new_raw_bytes||plans.length!==4)throw Error("Current exact totals");
 const planDeltas=load("history04_inner_plan_deltas"),bindings=read("history04_current_bindings");
 const runtime={controller:pin("history04_runtime_controller"),collector:pin("history04_runtime_collector"),bootstrap:pin("history04_runtime_bootstrap"),utility:s.files["utility.py"],complete_current_review:pin("history04_current_runtime_review"),exact_source_delta:pin("history04_runtime_delta"),narrow_intake:pin("history04_runtime_intake"),groups,accepted_pairs:140,accepted_members:280,raw_member_bytes:73743076,targets:13,prints:28};
 const hashContract={active_plan_paths:plans.map(x=>x.path),nonplan_hashes_each:plans[0].nonplan_hashes,provenance_hashes_each:plans[0].provenance_hashes,historical_plan_paths_included:true,all_four_maps_identical:true};
 const outer={helper_top_level_filename:"hydrate_actual196_a0_history140.py",helper_exact_pin:pin("history04_restoration_helper"),current_bootstrap_exact_pin:runtime.bootstrap,current_collector_exact_pin:runtime.collector,shared_report_environment:"REPORT_RELATIVE_PATH",report_prefix:c.proposed_report_prefix,checkout_depth:2,exact_terminal_parent:c.parent,fresh_parent_sibling_preservation:true,complete_independent_inner_review_required:true,complete_final_outer_review_required:true,activation_owner:"/root"};
 const execution={native:0,AST:0,restoration_helper:0,proof:0,accepted_rebuild:0,accepted_replay:0,old_control_decode:0,accepted_binary_archive_trace_decode:0,original_rerun:0,commit_or_ref_creation:0,activation:0};
 const qualification=[...bindings.metadata_qualifications,
 "Current source-selection Root488, runtime Root140 and the complete independent restoration140 review are distinct from this author's current-inner data binding. The complete independent current inner and final outer reviews remain required.",
 "The full current manifest binds every inherited identity and locator, every new text body, all four plans, and all current Git leaves/directories. Inherited encoded payloads and accepted source/object/trace transport were not decoded again.",
 "Each new section is a complete independent JSON document. Section bytes are never concatenated or presented as a published whole-packet blob.",
 "All current plan deltas are complete separately published forward/reverse text reconstructions against their exact prior plan. The finite_rows and selectors plans use the same unchanged historical history plan as their explicitly named baseline.",
 "The fresh parent root and four ancestor scopes preserve all33 prior workflow identities and original terminal report history. Old32 workflow body-review authority is explicitly reused; the exact current History03 workflow is additionally bound."
 ];
 const common={gate:c.proposed_gate,parent:c.parent,branch:c.proposed_branch,application_path:c.proposed_application_path,workflow_path:c.proposed_workflow_path,report_prefix:c.proposed_report_prefix};
 if(kind==="manifest")return{
 schema:"p196.actual196-a0-history04.complete-incremental-control-manifest.v1",status:"FROZEN_AUTHOR_BOUND_COMPLETE_INDEPENDENT_INNER_REVIEW_PENDING",repository:"taco-jpg/p196-algorithm",revision:1,...common,counts:c.counts,groups,
 control_tree:tree.root,control_count:Object.keys(s.files).length,directory_count:tree.directory_count,decoded_bytes:total,files:s.files,directories:Object.fromEntries(Object.entries(tree.directories).map(([p,v])=>[p,v.sha])),control_tree_publication:pin("history04_control_tree_publication"),
 inherited_control_records:156,inherited_same_paths:148,inherited_relocated_paths:8,inherited_full_pin_rows_unchanged:true,inherited_encoding_unchanged:true,inherited_moves:s.moves,inherited_records:s.inherited,inherited_record_locators:s.locators,inherited_manifest:pin("history03_inner_manifest"),inherited_transport:pin("history03_inner_transport"),inherited_intake:pin("history03_inner_intake"),complete_inherited_root814:pin("history04_baseline_history03_root_inner"),inherited_complete_qualification:"All156 full prior pin rows and original encoded-record locators are preserved. Only148 unchanged paths/eight explicit relocations are asserted; zero inherited bodies were decoded here.",
 new_records:s.new_records.length,new_decoded_bytes:newRaw,new_record_metadata:recordMeta,all_new_controls_author_raw_text_bound:true,old_records_redecoded:0,accepted_binary_archive_trace_payloads_embedded:false,
 plans,plan_deltas:planDeltas,source_cut:pin("history04_source_cut"),source_cut_delta:pin("history04_source_delta"),source_intake:pin("history04_source_intake"),source_compact:pin("history04_source_compact"),current_scope_binding:pin("history04_current_bindings"),current_compact_design:pin("history04_inner_design"),
 current_root_selection488:pin("history04_root_selection_review"),current_root_selection488_audit:pin("history04_root_selection_audit"),current_source_repair_reviews:{Interior:pin("history04_root_interior_repair_review"),EarlierClock:pin("history04_root_earlier_repair_review")},
 current_root_runtime140:pin("history04_current_runtime_review"),current_root_runtime140_audit:pin("history04_current_runtime_audit"),complete_current_restoration140_review:pin("history04_current_restoration_review"),complete_current_restoration140_audit:pin("history04_current_restoration_audit"),
 current_runtime:runtime,restoration_manifest:pin("history04_restoration_manifest"),restoration_helper:pin("history04_restoration_helper"),restoration_intake:pin("history04_restoration_intake"),registry:pin("history04_registry140"),accepted_metadata:pin("history04_metadata140"),input_union_audit:pin("history04_selection_audit"),
 original_predecessor_admission:pin("history04_root_predecessor_admission"),original_predecessor_raw_authority:pin("history04_root_predecessor_raw_check"),original_predecessor_independent_review:pin("history03_original_predecessor_review"),original_outcomes:c.original_outcomes,parent_binding:pin("history04_parent_binding"),
 author_binding_audit:pin("history04_inner_author_audit"),author_binding_checks:audit.checks,author_helpers:pin("history04_inner_author_helpers"),new_sections:sections,sections,section_format:"COMPLETE_SEPARATELY_PARSED_JSON",section_record_container:"records",record_encoding:"zlib+base64",new_codec:"RFC1950_STORED_DEFLATE_EXACT_UTF8_ROUNDTRIP",serialization_all_roundtrips_exact:sections.every(x=>x.roundtrip_exact),readonly_file_mode:292,git_tree_file_mode:"100644",plan_hash_contract:hashContract,
 source_changes:{two_minimal_repaired_sources:true,six_original_blocked_source_bytes_unchanged:true,five_independently_reviewed_new_sources:true,admitted_Predecessor_removed_from_targets:true,targets:13,prints:28,source_bytes:265535},restoration_changed_by_reviewed_derivative:true,all139_input_records_order_unchanged:true,only_new_accepted_pair:"P196.Actual196OverflowPredecessor",
 qualifications:qualification,outer_requirements:outer,activation_owner:"/root",execution,acceptance_delta:0,actual196_resolved:false
 };
 if(kind==="transport")return{
 schema:"p196.actual196-a0-history04.incremental-current-text-transport.v1",format:"COMPLETE_SEPARATELY_PARSED_JSON_SECTIONS",record_container:"records",encoding:"zlib+base64",manifest:pin("history04_inner_manifest"),current_control_tree:tree.root,control_count:Object.keys(s.files).length,total_raw_text_bytes:total,inherited_records:156,inherited_same_paths:148,inherited_relocations:8,inherited_manifest:pin("history03_inner_manifest"),inherited_transport:pin("history03_inner_transport"),inherited_intake:pin("history03_inner_intake"),complete_inherited_review:pin("history04_baseline_history03_root_inner"),inherited_current_path_locator_source:"manifest.inherited_record_locators",inherited_payload_redecoded:false,new_records:s.new_records.length,new_raw_text_bytes:newRaw,new_transport_bytes:sections.reduce((a,x)=>a+x.pin.bytes,0),new_sections:sections,new_record_metadata:recordMeta,all_new_sections_complete_independent_json:true,new_record_roundtrips_exact:sections.every(x=>x.roundtrip_exact),source_cut:pin("history04_source_cut"),plan_deltas:planDeltas,tree_publication:pin("history04_control_tree_publication"),author_audit:pin("history04_inner_author_audit"),author_helpers:pin("history04_inner_author_helpers"),author_checks:audit.checks,no_compiler_helper_or_accepted_object_action:true
 };
 if(kind==="intake")return{
 schema:"p196.actual196-a0-history04.complete-incremental-inner-review-intake.v1",status:"FROZEN_FOR_COMPLETE_INDEPENDENT_INNER_REVIEW",repository:"taco-jpg/p196-algorithm",author:"/root/orbit_route",reviewer:"/root",activation_owner:"/root",...common,scope:c.counts,groups,manifest:pin("history04_inner_manifest"),transport:pin("history04_inner_transport"),sections,control_tree:tree.root,control_count:Object.keys(s.files).length,directory_count:tree.directory_count,inherited_records:156,same_paths:148,moves:s.moves,new_records:s.new_records.length,new_raw_bytes:newRaw,total_raw_control_bytes:total,plans,plan_deltas:planDeltas,plan_hash_contract:hashContract,
 source_cut:pin("history04_source_cut"),source_selection_root488:pin("history04_root_selection_review"),source_repair_reviews:{Interior:pin("history04_root_interior_repair_review"),EarlierClock:pin("history04_root_earlier_repair_review")},runtime_root140:pin("history04_current_runtime_review"),inherited_complete_root814:pin("history04_baseline_history03_root_inner"),current_bindings:pin("history04_current_bindings"),design:pin("history04_inner_design"),restoration_complete_review:pin("history04_current_restoration_review"),restoration_helper:pin("history04_restoration_helper"),restoration_manifest:pin("history04_restoration_manifest"),restoration_intake:pin("history04_restoration_intake"),current_runtime:runtime,registry140:pin("history04_registry140"),accepted_metadata140:pin("history04_metadata140"),input_union:pin("history04_selection_audit"),original_predecessor_admission:pin("history04_root_predecessor_admission"),original_predecessor_evidence:pin("history03_original_predecessor_review"),original_outcomes:c.original_outcomes,parent_binding:pin("history04_parent_binding"),tree_publication:pin("history04_control_tree_publication"),author_audit:pin("history04_inner_author_audit"),author_helpers:pin("history04_inner_author_helpers"),author_checks:audit.checks,
 review_tasks:[
 "Hash-bind each complete current JSON section, decode only its current text records, and bind each raw body/Git identity to the complete manifest and current tree.",
 "Compare all156 inherited full pin rows and every original encoded-record locator to the exact reviewed History03 inventory; verify the eight relocations and148 same paths without re-decoding old records.",
 "Verify all four exact plans, their complete reversible deltas, identical nonplan/provenance hash maps,140 input records, four independently closed target groups,13 targets and28 printed endpoints.",
 "Bind the complete current source-selection Root488, minimal source repairs Root39/71, runtime Root140, restoration140 review and original Predecessor admission authorities; preserve original failures and no reruns.",
 "Recompute the complete control tree and compare all remote leaves/directories, then retain final outer workflow/pins/ancestor-sibling review as a separate required gate."
 ],outer_requirements:outer,qualifications:qualification,execution,acceptance_delta:0,actual196_resolved:false
 };
 throw Error("Unknown inner artifact kind");
};

// Supplemental checks bind all nine individually published section pins, exact81 path coverage and4,564,311 current raw bytes; each publication is exact-readback after UTF-8/zlib/base64 roundtrip.
// Each separately published plan delta is independently checked by applyTopLevelDelta(before, delta, false) === after and applyTopLevelDelta(after, delta, true) === before.
// Current restoration source/data review requires checks.total === 2167, checks.all_passed === true, and findings.length === 0.
