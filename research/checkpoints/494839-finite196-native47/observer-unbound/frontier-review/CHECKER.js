function checkFrontierNative47UnboundObserver(I,H){
 const d=I.documents,C=[],F=[],eq=H.equal,J=k=>JSON.parse(d[k].raw),pin=k=>d[k].pin;
 const t=(topic,name,ok)=>{C.push({topic,name,ok:!!ok});if(!ok)F.push({topic,name});};
 for(const k of Object.keys(d).sort())t("immutable_subjects","whole wrapper "+k,eq(H.textPin(d[k].raw),pin(k)));
 const s=d.source.raw,o=d.prior_source.raw,p=J("plan"),op=J("prior_plan"),m=J("manifest"),si=J("source_inverse"),pi=J("plan_inverse"),intf=J("interface"),pr=J("prior_peer"),cp=J("control_peer"),pool=J("providers").providers,current=J("current"),rat=J("ratification"),ad=J("adoption");
 const planLine=/^const EXPECTED_PLAN=.*;$/m,rename=x=>x.replace(/Native46(?![0-9])/g,"Native47").replace(/NATIVE46(?![0-9])/g,"NATIVE47").replace(/native46(?![0-9])/g,"native47");
 t("retained_observer_gates","whole normalized source equals current",rename(o.replace(planLine,"const EXPECTED_PLAN="+JSON.stringify(pin("plan"))+";"))===s);
 t("retained_observer_gates","one literal plan constant",(s.match(/^const EXPECTED_PLAN=/gm)||[]).length===1&&s.includes("const EXPECTED_PLAN="+JSON.stringify(pin("plan"))+";"));
 t("retained_observer_gates","all complete hashing decoding helpers literal",o.slice(0,o.indexOf("const EXPECTED_PLAN="))===s.slice(0,s.indexOf("const EXPECTED_PLAN=")));
 t("retained_observer_gates","retained bound46 complete peer",pr.status==="CLOSED_BOUND_CURRENT_ORIGINAL_EVIDENCE"&&eq(pr.subject.source,pin("prior_source"))&&eq(pr.subject.plan,pin("prior_plan"))&&pr.findings.length===0);
 t("retained_observer_gates","retained current control peer",cp.status==="CLOSED_COMPACT_FINITE196_NATIVE47_CONTROL"&&cp.findings.length===0&&["controller","manifest","workflow"].every(k=>eq(cp.subject[k],pin(k))));
 t("retained_observer_gates","only original member callback is awaited",eq([...s.matchAll(/\bawait\s+([A-Za-z_$][\w$]*)\s*\(/g)].map(x=>x[1]),["readMember"]));
 t("retained_observer_gates","no external or dynamic invocation",!/(?:^|[^\w$.])(?:fetch|require|eval|Function|spawn|exec|request)\s*\(/m.test(s)&&!/\btools\s*[.\[]/.test(s));
 const gates=[
 ["whole plan and six-document identity",'eq("exact immutable observer plan",textPin(planRaw),EXPECTED_PLAN)','run=document("run");const jobs=document("jobs");result=document("result");inventory=document("inventory");'],
 ["actual direct custody",'eq("complete original Root custody record",custody,plan.current_original_evidence.custody_record)','eq("Root current custody findings",custody.findings,[])'],
 ["whole strict member bytes",'const bytes=await readMember(row.path,row.pin)','eq("whole original member "+row.path,bytesPin(copy),row.pin)'],
 ["immutable activation semantics",'eq("reencoded native activation semantics",json("ACTIVATE.json"),activation)','eq("activation stage",activation.stage_commit,plan.expected_run.stage)'],
 ["full source and type ordered axioms",'eq("exact ordered printed audits "+path,rows.map(r=>r.declaration),names)','!text.includes("sorryAx")'],
 ["qualified-only dependency readiness",'const ready=new Set(restored?plan.expected_restore.providers.map(p=>p.module):[])','if(typePass&&qualified){\n       ready.add(t.module);'],
 ["explicit uninvoked and partial evidence",'check("uninvoked excludes any source/type entry "+t.index,!consumed&&!started&&!receipt&&!qualified&&typeFiles.length===0&&!present(obj))','status:started?"UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY":"UNKNOWN_AFTER_SOURCE_CONSUMPTION"'],
 ["source consumed before process and no retry",'status:"CONSUMED_BEFORE_PROCESS_ENTRY"','reentry_allowed:false,unknown_outcome_requires_preservation:true'],
 ["complete type object and literal command",'eq("same original type command "+t.index,tr.command,entry?.command)','check("actual full-type object bytes "+t.index,present(tf+"/Audit.olean")&&(memberPins.get(tf+"/Audit.olean")?.bytes||0)>0)'],
 ["source and full type candidate only",'admitted_candidates:findings.length?[]:candidates','qualification:"Actual fresh source PASS plus full imported-type PASS; copied provider scopes unchanged."'],
 ["complete mixed partition cardinality",'eq("complete actual partition cardinality",sourceResults.length+uninvoked.length,plan.counts.new_sources)','eq("one full-type result per original source PASS",typeResults.length,sourceResults.filter(r=>r.original.status==="PASS").length)'],
 ["closed earlier runtime and current output path",'"/native311-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean"','"/p196-finite196-native47-"+run.id+"/"']
 ];
 for(const [name,...fragments]of gates)t("retained_observer_gates",name,fragments.every(x=>s.includes(x)));
 let a=o,b=s;t("whole_inverses","exact eleven source regions",si.regions.length===11&&eq(si.before,pin("prior_source"))&&eq(si.after,pin("source")));
 for(const [i,x]of si.regions.entries()){t("whole_inverses","source forward region "+i,a.slice(x.start_utf16,x.start_utf16+x.before.length)===x.before);a=a.slice(0,x.start_utf16)+x.after+a.slice(x.start_utf16+x.before.length);}
 for(const [i,x]of [...si.regions].reverse().entries()){t("whole_inverses","source reverse region "+i,b.slice(x.start_utf16,x.start_utf16+x.after.length)===x.after);b=b.slice(0,x.start_utf16)+x.before+b.slice(x.start_utf16+x.after.length);}
 t("whole_inverses","whole source both directions",a===s&&b===o&&si.full_before_utf8===o&&si.full_after_utf8===s);
 let pa=JSON.parse(d.prior_plan.raw),pb=JSON.parse(d.plan.raw);
 t("whole_inverses","exact forty field changes",pi.fields.length===40&&eq(pi.before,pin("prior_plan"))&&eq(pi.after,pin("plan"))&&new Set(pi.fields.map(x=>x.field)).size===40);
 for(const x of pi.fields){t("whole_inverses","plan old field "+x.field,Object.hasOwn(pa,x.field)===x.before_present&&eq(x.before_present?pa[x.field]:null,x.before));if(x.after_present)pa[x.field]=x.after;else delete pa[x.field];}
 for(const x of [...pi.fields].reverse()){t("whole_inverses","plan new field "+x.field,Object.hasOwn(pb,x.field)===x.after_present&&eq(x.after_present?pb[x.field]:null,x.after));if(x.before_present)pb[x.field]=x.before;else delete pb[x.field];}
 t("whole_inverses","whole plan exact both directions",JSON.stringify(pa,null,2)+"\n"===d.plan.raw&&JSON.stringify(pb,null,2)+"\n"===d.prior_plan.raw);
 for(const k of Object.keys(op).filter(k=>!pi.fields.some(x=>x.field===k)))t("whole_inverses","retained top-level plan field "+k,eq(p[k],op[k]));
 t("frozen_selection","exact complete ten target rows",eq(p.targets,m.build_order)&&p.targets.length===10);
 const ready=new Set(pool.map(x=>x.module)),excluded=new Set(current.excluded_source_ids),seen=new Set();
 for(const [i,x]of p.targets.entries()){
  t("frozen_selection","index and fresh identity "+i,x.index===i&&!seen.has(x.source.git_blob)&&!excluded.has(x.source.git_blob)&&!ready.has(x.module));seen.add(x.source.git_blob);
  t("frozen_selection","exact earlier-or-qualified imports "+i,x.imports.every(v=>p.official_sdk_modules.includes(v)||ready.has(v)));
  t("frozen_selection","full source and imported audits "+i,eq(x.audits,x.public_type_audit.audits)&&x.audits.length===x.public_type_audit.public_type_count&&x.public_type_audit.structure_field_count===0);
  t("frozen_selection","exact source and driver roles "+i,x.relative_source===x.module.replace(/\./g,"/")+".lean"&&x.public_type_audit.module===x.module&&x.public_type_audit.relative_source===x.module.replace(/\./g,"/")+"ImportedPublicTypes.lean");
  t("frozen_selection","review status remains native pending "+i,x.peer_status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&eq(x.peer_findings_check,{path:["findings"],expected:[]})&&x.peer_identity_layout==="SUBJECT");
  ready.add(x.module);
 }
 const totals={copied_providers:229,copied_object_bytes:132088400,new_sources:10,source_bytes:p.targets.reduce((n,x)=>n+x.source.bytes,0),drivers:10,driver_bytes:p.targets.reduce((n,x)=>n+x.public_type_audit.source.bytes,0),public_types:p.targets.reduce((n,x)=>n+x.public_type_audit.public_type_count,0),ordered_audits:p.targets.reduce((n,x)=>n+x.audits.length,0)};
 t("frozen_selection","exact 59115 source bytes 15167 driver bytes 24 types",eq(totals,{copied_providers:229,copied_object_bytes:132088400,new_sources:10,source_bytes:59115,drivers:10,driver_bytes:15167,public_types:24,ordered_audits:24})&&eq(totals,p.counts)&&eq(totals,m.counts));
 for(const k of ["controller","manifest","workflow"])t("frozen_selection","exact frozen "+k,eq(p.frozen[k],pin(k))&&eq(intf.frozen_controls[k],pin(k))&&eq(p.original_activation[k],pin(k)));
 t("authority_and_restoration","actual229 ratification pins",eq(rat.providers,pin("providers"))&&eq(rat.current,pin("current"))&&eq(rat.adoption,pin("adoption"))&&rat.counts.providers===229&&rat.counts.exclusions===1183&&rat.counts.total_object_bytes===132088400);
 t("authority_and_restoration","no authority rebasing",eq(p.baseline,m.baseline)&&p.concurrent_held_union_policy.observer_rebase_allowed===false&&p.concurrent_held_union_policy.original_native_provider_count===229&&p.concurrent_held_union_policy.original_current_consumption===1183);
 t("authority_and_restoration","all exact qualified objects restored",pool.length===229&&p.expected_restore.providers.length===229&&pool.reduce((n,x)=>n+x.object.bytes,0)===132088400);
 for(const [i,x]of pool.entries()){
  const row={module:x.module,source:x.source,object:x.object,imports:x.imports,qualification:Object.fromEntries(["status","kind","qualification"].filter(k=>k in x).map(k=>[k,x[k]])),provider_compiler_invocations:0,prior_type_reexecutions:0};
  t("authority_and_restoration","whole restoration row "+i,eq(p.expected_restore.providers[i],row));
 }
 t("authority_and_restoration","restoration is copied qualification only",["provider_compiler_invocations","prior_type_reexecutions","old_original_endpoint_requests","old_archive_downloads"].every(k=>p.expected_restore[k]===0));
 t("authority_and_restoration","prior actual admissions retained",eq(p.prior_actual_authority.source_and_type_admissions,ad.source_and_type_admissions)&&eq(p.prior_actual_authority.consumed,ad.consumed)&&eq(p.prior_actual_authority.rejected_sources,ad.rejected_sources)&&eq(p.prior_actual_authority.uninvoked,ad.uninvoked));
 t("authority_and_restoration","existing original46 observation stays historical",eq(p.prior_actual_authority.observation,pin("prior_observation"))&&p.historical_native46_bound_preparation.route_closed===true&&p.historical_native46_bound_preparation.actual_observer_invocations===1);
 const get=(x,path)=>path.split(".").reduce((v,k)=>v?.[k],x);
 const nullPaths=["frozen.control_peer","frozen.release","frozen.activation","original_activation.stage_commit","original_activation.peer","original_activation.release","expected_run.id","expected_run.head","expected_run.stage","expected_run.job_id","root_stage_readback","current_origin_binding","current_publication_history.entry","current_publication_history.result","current_publication_history.separate_publisher_receipt","current_publication_history.stage","current_publication_history.stage_readback","current_publication_history.head","current_publication_history.activation","complete_validation_preflight.current_input","complete_validation_preflight.current_workflow","complete_validation_preflight.current_result","complete_validation_preflight.current_receipt","activation_consumer_preflight.peer","activation_consumer_preflight.release","activation_consumer_preflight.actual_publisher_entry","activation_consumer_preflight.actual_publisher_result","prepared_control_review.peer","prepared_control_review.release","prepared_control_review.actual_native_origin","transport_preflight.actual_current_transport_calls",...Object.keys(p.current_original_evidence).map(k=>"current_original_evidence."+k)];
 for(const path of nullPaths)t("pending_actual_binding","explicit null "+path,get(p,path)===null);
 t("pending_actual_binding","truthful unbound status",p.status==="UNBOUND_PENDING_ACTUAL_NATIVE_ORIGIN_AND_ORIGINAL_CUSTODY"&&p.qualification.includes("no current run, original member, outcome or admission is asserted"));
 t("pending_actual_binding","actual data evidence not borrowed",p.complete_validation_preflight.not_the_current_native_origin===true&&p.complete_validation_preflight.current_actual_invocations===0&&p.complete_validation_preflight.complete_controller_compile_by_this_data_gate===false);
 t("pending_actual_binding","sole future original origin constraints",p.expected_run.attempt===1&&p.expected_run.run_number===1&&p.expected_run.job_name==="preserve-original-bytes"&&p.expected_run.source_step==="Copy229 exact existing objects and verify frozen fresh Lean sources");
 t("pending_actual_binding","exact closed peer token retained for later binding",p.activation_consumer_preflight.required_peer_status===cp.status&&p.activation_consumer_preflight.required_release_status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 t("interface_and_scope","interface full subject",eq(intf.source,pin("source"))&&eq(intf.plan,pin("plan"))&&eq(intf.input_contract,p.input_contract)&&eq(intf.fixed_counts,p.counts));
 t("interface_and_scope","Root only actual entry",intf.actual_entry_owner==="Root"&&intf.invocation_permitted_now===false&&intf.binding_procedure[4].startsWith("Root alone invokes the bound observer once"));
 t("interface_and_scope","prepared and actual parent distinction",intf.required_actual_binding.publication_parent_rule==="The original activation stage is the actual publisher parent. Preserve any different prepared checkpoint/readback separately; never infer they are equal.");
 t("interface_and_scope","saved activation semantic equality only",intf.required_actual_binding.activation_serialization_rule==="Published activation and saved original ACTIVATE.json may have distinct byte pins; require exact logical JSON equality and retain both pins.");
 t("interface_and_scope","whole current-member evidence remains mandatory",intf.required_actual_binding.whole_member_evidence.includes("Read every exact inventory member in full")&&intf.required_actual_binding.whole_member_evidence.includes("strict base64-decoded binary objects"));
 t("interface_and_scope","no assumed outcome or premature admission",intf.required_actual_binding.no_outcome_assumption===true&&intf.required_actual_binding.no_admission_before_actual_observer_and_adopter===true);
 t("interface_and_scope","review does not authorize protocol or gate changes",intf.input_contract.selector_adaptation.includes("any different layout requires an explicit reviewed selector amendment"));
 t("interface_and_scope","frozen runtime and standard axiom scope",eq(p.expected_runtime,op.expected_runtime)&&eq(p.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(p.limits,m.limits));
 const map=J("delivery_map"),append=J("delivery_append");
 t("delivery_and_zero_execution","full author delivery subjects",eq(map.source,pin("source"))&&eq(map.plan,pin("plan"))&&eq(map.interface,pin("interface"))&&eq(append.map,pin("delivery_map")));
 const paths=[...map.entries,...append.entries];t("delivery_and_zero_execution","ten plus two exact author paths",map.entries.length===10&&append.entries.length===2&&new Set(paths.map(x=>x.path)).size===12);
 for(const [i,x]of paths.entries()){const w=I.delivery[i];t("delivery_and_zero_execution","whole author path "+i,w.path===x.path&&eq(w.pin,x.pin)&&eq(H.textPin(w.raw),x.pin));}
 t("delivery_and_zero_execution","all declared current executions zero",Object.values(intf.execution).every(x=>x===0)&&Object.values(p.execution).every(x=>x===0)&&p.current_publication_history.publisher_invocations===0&&p.current_publication_history.native_activations===0);
 return {schema:"FRONTIER_NATIVE47_UNBOUND_OBSERVER_CHECKS_V1",status:F.length?"FINDINGS":"CLOSED_PURE_PREPARATION_REVIEW",subject:{source:pin("source"),plan:pin("plan"),interface:pin("interface")},comparisons:C.length,topics:[...new Set(C.map(x=>x.topic))],checks:C,findings:F,execution:{observer:0,plan_builder:0,binder:0,adopter:0,native:0,compiler:0,original_endpoints:0,ref_mutations:0},scope:"Independent whole-source, reversible-plan, exact frozen selection/restoration and pending-binding review. No original observer or controller code is executed."};
}
