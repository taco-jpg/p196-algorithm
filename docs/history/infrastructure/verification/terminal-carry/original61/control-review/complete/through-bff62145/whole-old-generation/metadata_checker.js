function reviewNative61Metadata(input){
const checks=[];const check=(label,ok,detail)=>checks.push({label,ok:!!ok,...(!ok?{detail}: {})});
const canon=x=>x===undefined?"undefined":x===null?"null":Array.isArray(x)?"["+x.map(canon).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
const A=input.artifacts,G=input.globals,obj=n=>A[n].object,pin=n=>A[n].pin,fs=input.functions;
const authority=obj("authority"),plan=obj("continuation"),transport=obj("descriptor"),m=obj("manifest"),observation=obj("observation"),chain=obj("ancestry");
const vars={authority,plan,transport,m,observation,chain};
const fn={authority:"current_main_execution_authority61",transport:"current_main_execution_authority61",plan:"continuation61_guard",m:"continuation61_guard",observation:"offline_history_observation61",chain:"verify_current_main_evidence_ancestry61"};
let constants=0,literals=0;
for(const [v,data]of Object.entries(vars)){
 const raw=fs.find(x=>x.name===fn[v]).raw;
 const re=new RegExp("\\b"+v+'\\["([^"]+)"\\]\\s*==\\s*([A-Z][A-Z0-9_]*)(?=[\\s,\\)\\]=])',"g");
 for(const x of raw.matchAll(re)){const k=x[1],c=x[2];check("constant-defined:"+v+"."+k+":"+c,Object.hasOwn(G,c));check("data-constant:"+v+"."+k+":"+c,eq(data[k],G[c]));constants++;}
 const lr=new RegExp("\\b"+v+'\\["([^"]+)"\\]\\s*(?:==|is)\\s*("(?:[^"\\\\]|\\\\.)*"|\\d+|True|False|None)(?=[\\s,\\)\\]:])',"g");
 for(const x of raw.matchAll(lr)){const k=x[1],s=x[2],val=s==="True"?true:s==="False"?false:s==="None"?null:JSON.parse(s);check("data-literal:"+v+"."+k,eq(data[k],val));literals++;}
}
const p={schema:"NATIVE61_ORIGINAL60_MEASURED_CONTINUATION",selection:G.NATIVE61_SELECTION_PIN,continuation:G.NATIVE61_CONTINUATION_PIN,original60_record:G.NATIVE60_RECORD_PIN,original60_manifest:G.NATIVE60_ORIGINAL_MANIFEST_PIN,original60_controller:G.NATIVE60_ORIGINAL_CONTROLLER_PIN,current_execution_authority:G.NATIVE61_AUTHORITY_PIN,archive_input_transport:G.NATIVE61_ARCHIVE_TRANSPORT_PIN,candidate_inventory:G.NATIVE61_CANDIDATE_INVENTORY_PIN,current_source_dispositions:G.NATIVE61_SOURCE_STATUS_OVERLAY_PIN,historical_input_custody:G.NATIVE50_HISTORICAL_INPUT_CUSTODY,historical_control_inventory:G.NATIVE50_HISTORICAL_CUSTODY_PIN};
for(let n=50;n<=60;n++)p["native"+n+"_input_custody"]=G["NATIVE"+(n+1)+"_ADDITIONAL_HISTORICAL_INPUT_CUSTODY"];
check("manifest-preparation-exact",eq(m.preparation,p));
const oldm=obj("original60_manifest");
for(const k of ["runtime","partial_artifact","stdlib_provider","limits","retained_foundation","legacy_checkout_archive","source_revision_qualification","execution_order"])check("unchanged-manifest:"+k,eq(m[k],oldm[k]));
check("provider-registry-full-exact",eq(m.providers,obj("registry"))&&m.provider_count===1053&&m.provider_raw_bytes===698138248);
check("manifest-selection-full-exact",eq(m.subjects,obj("selection").subjects));
check("resources-fixed",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
check("authority-resources-fixed",eq(authority.limits,{...m.limits,workflow_minutes:65}));
const oldplan=obj("original60_continuation"),reg=new Map(obj("registry").map(x=>[x.module,x])),consumed=new Set(obj("ledger").consumed_source_ids),r=obj("record"),ids=obj("selection").subjects.map(x=>x.source.git_blob),expected=[];
check("accepted1053",reg.size===1053);check("consumed732",consumed.size===732);
check("selection76exact",eq(ids,G.NATIVE61_TARGETS)&&ids.length===76&&new Set(ids).size===76);
check("all-selected-unconsumed",ids.every(x=>!consumed.has(x)));
check("all-selected-unaccepted-modules",m.subjects.every(x=>!reg.has(x.module)));
check("plan-targets76",eq(plan.target_git_blobs,ids));check("plan-post60targets19",eq(plan.post60_targets,ids.slice(57)));
check("plan-total-audits-and-bytes",plan.audit_count===545&&plan.source_bytes===1065051);
for(const k of ["inherited_original44_held_count","exclusive_routing","separate_std_consumed_ids","separate_std_provider_additions","separate_stock_consumed_ids","separate_stock_provider_additions"])check("old-plan-preserved:"+k,eq(plan[k],oldplan[k]));
check("original44-170holds",plan.inherited_original44_held_count===170);
check("prior72counts",r.dispositions.length===72&&oldm.subjects.length===72&&plan.original60_targets.length===72);
let pass=0,reject=0,unentered=0;
for(let i=0;i<72;i++){
 const d=r.dispositions[i],t=plan.original60_targets[i],s=oldm.subjects[i];
 check("original60-identity:"+i,eq(t.original_source,s.source)&&eq(d.source,s.source)&&t.module===s.module&&d.module===s.module&&t.index===i&&t.native===60);
 check("original60-status:"+i,t.original_classification===d.classification&&t.original_status===d.raw_status&&t.source_invocations===d.invocations);
 check("original60-evidence:"+i,eq(t.evidence,pin("record")));
 if(d.classification==="CONSUMED_COMPLETE_PASS"){pass++;check("pass-restore-only:"+i,t.disposition==="ADOPTED_PROVIDER"&&t.current_source===null&&t.revision_pin===null&&eq(reg.get(s.module)?.source,s.source));}
 else if(d.classification==="CONSUMED_COMPLETE_REJECTED"){reject++;check("reject-changed-only:"+i,t.disposition==="MEASURED_REPAIR"&&t.current_source.git_blob!==s.source.git_blob&&consumed.has(s.source.git_blob)&&!consumed.has(t.current_source.git_blob)&&eq(t.revision_pin,G.NATIVE61_MEASURED_REPAIRS_PIN));expected.push(t.current_source.git_blob);}
 else{unentered++;check("explicit-uninvoked:"+i,d.classification==="EXPLICIT_UNINVOKED"&&d.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER"&&d.invocations===0);check("original-uninvoked-marker:"+i,eq(t.original_uninvoked,d.files["UNINVOKED.json"]));check("unchanged-first-entry:"+i,t.disposition==="UNCHANGED_UNENTERED"&&eq(t.current_source,s.source)&&t.revision_pin===null&&!consumed.has(s.source.git_blob));expected.push(t.current_source.git_blob);}
}
check("15-7-50exact",pass===15&&reject===7&&unentered===50);
check("first57-original-order",eq(expected,ids.slice(0,57)));
check("disposition-counts",eq(plan.disposition_counts,{ADOPTED_PROVIDER:15,MEASURED_REPAIR:7,UNCHANGED_UNENTERED:50,POST60_NEW_MATH:19,HELD:0}));
const fact=G.NATIVE61_FROZEN_COHORT_FACTS;
check("frozen-counts",fact.subject_count===76&&fact.new_math_count===19&&fact.audit_count===545&&fact.source_bytes===1065051);
check("closed-new-source-peers",eq(plan.source_peer_pins.map(x=>x.git_blob),fact.new_source_peer_ids));
check("source-overlay-pins",eq(plan.source_metadata_pins,fact.source_metadata_pins));
const oldd=obj("original60_descriptor");
for(const [k,v]of Object.entries(oldd))if(k.startsWith("original")||k==="historical_input_custody"||k==="historical_control_inventory"||/^native\d+_input_custody$/.test(k)||["limits_unchanged","archive_commit","archive_tree","archive_tag","archive_tag_receipt","controller_lazy_fetch","worktree_replacement","ref_updates","compiler_invocations","provider_invocations","coordination"].includes(k))check("descriptor-old:"+k,eq(transport[k],v));
check("descriptor-old60",eq(transport.original60_transport,pin("original60_descriptor"))&&eq(transport.original60_script,oldd.script));
const template=obj("activation_template");
check("template-disabled",template.status==="DISABLED_NATIVE61_ACTIVATION_TEMPLATE_NOT_FOR_EXECUTION"&&template.root_authorized_original===false&&template.expected_plan_parent===null);
for(const [k,n]of Object.entries({offline_history_pin:"observation",selection_pin:"selection",continuation_pin:"continuation",archive_input_transport:"descriptor",current_execution_authority:"authority"}))check("template-binding:"+k,eq(template[k],pin(n)));
check("template-targets",eq(template.target_git_blobs,ids));check("template-manifest",template.manifest_sha256===pin("manifest").sha256);
check("template-original60runjob",template.previous_original_run===52850415918&&template.previous_original_job===163606354547);
check("observation-author-controller",eq(observation.controller,pin("bound_controller"))&&eq(observation.preparation.controller,pin("bound_controller")));
check("observation-manifest",observation.manifest_sha256===pin("manifest").sha256&&eq(observation.preparation.manifest,pin("manifest")));
check("observation-ancestry",eq(observation.evidence_ancestry_pin,pin("ancestry")));
check("observation-history-bindings",eq(observation.authenticated_history_snapshot,pin("history60"))&&eq(observation.history_commit_confirmation,pin("history_confirmation")));
check("observation-no-live-claim",observation.live_history_claimed===false&&observation.history_collection_attempted===false&&observation.history_collection_attempt_count===0&&observation.history_collection_retry_count===0);
const h=obj("history60"),oldh=obj("original60_history"),run=obj("original60_run_metadata");
check("history60-whole",h.total_count===60&&eq(h.workflow_runs,oldh.workflow_runs.concat([run])));
check("history60-terminal-attempt1",h.workflow_runs.every(x=>x.status==="completed"&&x.run_attempt===1&&x.workflow_id===472486473));
check("history60-unique-ids",new Set(h.workflow_runs.map(x=>x.id)).size===60&&eq([...observation.historical_run_ids].sort(),h.workflow_runs.map(x=>x.id).sort()));
check("historical-id-list-appended-exactly",eq(observation.historical_run_ids,obj("original60_observation").historical_run_ids.concat([52850415918])));
check("transport-scope-current-qualification",transport.transport_scope==="Whole pinned CP434 archive object closure. The exact76-source current manifest restores1053 accepted providers and excludes all732 consumed identities. Separate Std and Stock originals remain consumption-only; no accepted source or provider replay.");
check("original60-terminal-failure",run.id===52850415918&&run.run_number===60&&run.head_sha==="e22c7c7d3a259bc6d4c4abce3c01f8f06769abda"&&run.conclusion==="failure");
return {schema:"P196_NATIVE61_INDEPENDENT_METADATA_COMPARISONS_V1",check_count:checks.length,constant_comparisons:constants,literal_comparisons:literals,findings:checks.filter(x=>!x.ok),checks,qualification:"Text/JSON comparisons only; target guards and sources are unexecuted. A separate private-audit naming correction is required before activation closure."};
}
