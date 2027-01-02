function checkNative23Adopter(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,a=d.priorAdoption.data,s=d.source.raw,old=d.oldSource.raw,w=d.inverse.data;
 for(const[k,q]of Object.entries(d.documents))eq("Whole immutable bytes "+k,H.textPin(q.raw),q.pin);
 eq("Whole original source",w.before_utf8,old);eq("Whole derived source",w.after_utf8,s);eq("Original source pin",w.before,d.oldSource.pin);eq("Derived source pin",w.after,d.source.pin);
 let f=old;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Complete forward reconstruction",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Inverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Complete reverse reconstruction",r,old);
 const part=(x,start,end)=>{const i=x.indexOf(start),j=x.indexOf(end,i);if(i<0||j<i)throw Error("missing exact region");return x.slice(i,j);};
 eq("Literal hash and UTF8 helpers",old.slice(0,old.indexOf("const NATIVE22_ADOPTION_BINDINGS")),s.slice(0,s.indexOf("const NATIVE23_ADOPTION_BINDINGS")));
 eq("Literal complete admission and axiom gate",part(s,"  const candidates=obs.admitted_candidates;","  const totalProviders="),part(old,"  const candidates=obs.admitted_candidates;","  const totalProviders="));
 eq("Literal selected evidence preservation",part(s,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),part(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 const partition=part(s,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;").replace("obs.restored_providers,162","obs.restored_providers,159").replace("obs.restored_providers===162","obs.restored_providers===159");
 eq("Literal complete and partial disposition gate",partition,part(old,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;"));
 eq("Exact bindings embedded",s.includes("const NATIVE23_ADOPTION_BINDINGS="+JSON.stringify(b)+";"),true);
 eq("Plan binding",b.plan,d.plan.pin);eq("Observer binding",b.observer,d.observer.pin);eq("Observer schema binding",b.observer_schema,d.observerSchema.pin);if(d.observerPeer){
 eq("Root observer peer binding",b.observer_peer,d.observerPeer.pin);
 for(const[k,q]of [["source",d.observer],["plan",d.plan],["schema",d.observerSchema]])eq("Root reviewed "+k,d.observerPeer.data.subject[k],q.pin);
 eq("Root observer peer findings",d.observerPeer.data.findings,[]);
 }else{eq("Pending peer only in preparation",d.mode,"PREPARATION");eq("Pending exact Root observer peer",b.observer_peer,null);}

 eq("Prior provider binding",b.prior_providers,d.providers.pin);eq("Prior consumption binding",b.prior_consumption,d.current.pin);eq("Prior adoption binding",b.prior_adoption,d.priorAdoption.pin);
 eq("Prior schemas",b.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:a.schema});
 eq("Exact prior count",[d.providers.data.providers.length,d.providers.data.counts.providers,d.providers.data.counts.total_object_bytes],[162,162,84308200]);
 eq("Exact prior consumption",[d.current.data.count,d.current.data.excluded_source_ids.length,new Set(d.current.data.excluded_source_ids).size],[1078,1078,1078]);
 eq("Exact prior table parent",d.providers.data.retained_actual159,p.baseline.actual159);eq("Exact prior adoption parent",a.prior_actual159,d.providers.data.retained_actual159);
 eq("Exact prior table authority",d.providers.data.adoption,d.priorAdoption.pin);eq("Exact prior ledger authority",d.providers.data.current1078,d.current.pin);
 eq("Immediate Native22 observer1 accounting",b.prior_native22_observer_execution,a.observer_execution);eq("Immediate Native22 ratification",b.prior_native22_ratification,p.prior_actual_authority.ratification);
 eq("Retained Native17 accounting",b.prior_native17_observer_execution,a.prior_native17_observer_execution);eq("Retained Native17 ratification",b.prior_native17_ratification,a.prior_native17_ratification);
 eq("Retained Native18 accounting",b.prior_native18_observer_execution,a.prior_native18_observer_execution);eq("Retained Native18 ratification",b.prior_native18_ratification,a.prior_native18_ratification);
 eq("Retained Native19 accounting",b.prior_native19_observer_execution,a.prior_native19_observer_execution);eq("Retained Native19 ratification",b.prior_native19_ratification,a.prior_native19_ratification);
 eq("Retained Native20 accounting",b.prior_native20_observer_execution,a.prior_native20_observer_execution);eq("Retained Native20 ratification",b.prior_native20_ratification,a.prior_native20_ratification);
 eq("Retained Native21 accounting",b.prior_native21_observer_execution,a.prior_native21_observer_execution);eq("Retained Native21 ratification",b.prior_native21_ratification,a.prior_native21_ratification);
 eq("Native22 exact prior partition counts",[a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[3,3,0,0]);
 eq("Native22 admitted identities",a.source_and_type_admissions.map(r=>r.source.git_blob),["a33c13f3bbfc9e8ad06f463e53ccf95de9cac552","1846e2aa5790f1e9002725ce1625bd09feff71b2","678b1b22b877a5b9346fedf92107d5d09971599d"]);
 eq("Native22 complete prior dispositions",a.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"]);
 for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])eq("Native22 historical empty scope "+k,a[k],[]);
 eq("No indexing empty prior rejection or uninvoked arrays",/priorAdoption\.(?:uninvoked|rejected_sources)\s*\[0\]/.test(s),false);
 eq("Exact current custody field remains inherited",s.includes("custody.physical_checkpoint"),true);
 eq("Retained Native16 observer2 accounting",b.prior_native16_observer_execution,a.prior_native16_observer_execution);eq("Retained Native16 history",b.prior_native16_observer_history.error_history,a.prior_native16_observer_error_history);eq("Retained Native16 ratification",b.prior_native16_observer_history.ratification,a.prior_native16_ratification);
 eq("Held BaseSafety separate admission",b.prior_held_base_safety_adoption,p.held_base_safety_actual_authority.adoption);eq("Held zero new consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);eq("Native11 zero-entry history",b.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("Fixed three-source counts",b.expected_counts,p.counts);eq("Fixed original identity",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("First162 output invariant",s.includes('exact(providers.slice(0,162),prior.providers,"first162 complete rows remain literal");'),true);
 eq("Actual-source-consumption derived total",s.includes('exact(ids.length,1078+consumed.length,"only actually consumed fresh identities added");'),true);
 eq("Fail-closed actual peer",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound");'),true);
 eq("Fail-closed actual evidence",s.includes('for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);'),true);
 if(d.mode==="PREPARATION"){for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","physical_commit"])eq("Pending actual evidence "+k,b.actual_evidence[k],null);eq("Reported raw tree only",b.actual_evidence.raw_tree,d.reportedRawTree);eq("Actual execution unbound",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});}
 let parses=false;try{new Function(s);parses=true;}catch{}eq("Syntax only",parses,true);
 return {schema:"P196_FINITE196_NATIVE23_ADOPTION_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",mode:d.mode,comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,syntax_only:true,synthetic_replays:0};
}
function preflightNative23ActualMetadata(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,o=d.observation.data,input=d.observerInput.data,rb=d.readback.data;
 for(const[k,w]of Object.entries({observation:d.observation,observer_input:d.observerInput,member_readback:d.readback,custody:d.custody,physical_stage_readback:d.physicalReadback})){eq("Actual full document "+k,H.textPin(w.raw),w.pin);eq("Bound actual document "+k,b.actual_evidence[k],w.pin);}
 eq("Exact actual observation plan",o.plan,d.plan.pin);eq("Exact actual observation input schema",input.schema,p.input_contract.schema);
 const docs=input.documents,native={};for(const[k,w]of Object.entries(docs)){eq("Whole embedded original "+k,H.textPin(w.raw),w.pin);native[k]=JSON.parse(w.raw);}
 eq("Observed six document pins",o.documents,Object.fromEntries(Object.entries(docs).map(([k,w])=>[k,w.pin])));
 eq("Observation no findings",o.findings,[]);eq("Observation check count",o.comparisons,o.checks.length);eq("Observation checks all passed",o.checks.every(x=>x.pass===true),true);
 eq("Exact original observation identity",[o.run_id,o.job_id,o.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Exact native activation",native.activation,p.original_activation);
 eq("Current origin in custody",[native.custody.run_id,native.custody.job_id,native.custody.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Custody document",docs.custody.pin,d.custody.pin);
 eq("Complete inventory/member readback pin",rb.inventory,docs.inventory.pin);eq("Exact readback schema",rb.schema,d.readbackSchema);eq("Readback status",rb.status,"ALL_WHOLE_ORIGINAL_CURRENT_MEMBERS_MATCH");
 const inv=native.inventory;eq("Readback full cardinality",[rb.member_count,rb.files.length,inv.files.length],[inv.file_count,inv.file_count,inv.file_count]);eq("Readback totals",[rb.unique_blob_count,rb.total_bytes],[inv.unique_blob_count,inv.total_bytes]);eq("Root readback document",native.custody.member_readback,d.readback.pin);
 eq("All current members observed",[o.all_current_members_read,o.current_member_count],[true,inv.file_count]);eq("Physical commit joins",[rb.physical_checkpoint,native.custody.physical_checkpoint],[b.actual_evidence.physical_commit,b.actual_evidence.physical_commit]);eq("Raw tree join",inv.raw_tree,b.actual_evidence.raw_tree);eq("Physical current prefix",rb.physical_prefix,p.checkpoint_root+"/original/raw/");eq("Physical readback join",rb.physical_stage_readback,d.physicalReadback.pin);
 const files=new Map(inv.files.map(x=>[x.path,x.pin]));eq("Unique member paths",files.size,inv.file_count);eq("Unique member blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.unique_blob_count);eq("Member byte total",inv.files.reduce((n,x)=>n+x.pin.bytes,0),inv.total_bytes);
 for(const x of rb.files){eq("Verified readback pin "+x.path,x.pin,files.get(x.path));eq("Verified readback status "+x.path,x.status,"WHOLE_CURRENT_BYTES_MATCH");}
 eq("Exact selected identity cardinality",[o.selected_sources,o.source_dispositions.length],[p.targets.length,p.targets.length]);
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],q=o.source_dispositions[i];eq("Selected source identity "+i,[q.index,q.module,q.source],[t.index,t.module,t.source]);eq("Actual marker consumption "+i,q.consumed,files.has("source_"+i+"/SOURCE_CONSUMED.json"));}
 const pass=o.source_dispositions.filter(x=>x.status==="SOURCE_AND_TYPE_PASS_CANDIDATE");eq("Only real PASS candidate indices",o.admitted_candidates.map(x=>x.index),pass.map(x=>x.index));
 for(const c of o.admitted_candidates){const t=p.targets[c.index];eq("Actual candidate complete interface "+c.index,[c.source,c.driver,c.public_type_count,c.ordered_audits],[t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);eq("Actual candidate source object "+c.index,c.object,files.get(c.object_member.path));}
 eq("Derived actual admission totals",[o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[o.admitted_candidates.length,o.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),o.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
 eq("Root actual invocation accounting",b.observer_execution,d.rootExecution);
 return {schema:"P196_FINITE196_NATIVE23_ACTUAL_DOCUMENT_PREFLIGHT_V1",status:findings.length?"METADATA_FINDINGS":"ALL_CURRENT_DOCUMENT_CONSUMER_FIELDS_MATCH",comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
function rootReviewNative23Adopter(d,I,H){
 const a=checkNative23Adopter(d,H),b=preflightNative23ActualMetadata(d,H),checks=[...a.checks,...b.checks],base=checks.length;
 const ck=(label,v)=>checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,x,y)=>ck(n,H.equal(x,y)),old=d.closedPriorPeer.data,e=d.inverse.data.ordered_edits,B=d.bindings.data,O=d.observation.data;
 eq("closed prior independent peer",old.status,"CLOSED_COMPACT_FINITE196_NATIVE22_DATA_ADOPTER");eq("prior findings",old.findings,[]);eq("whole prior helper",old.subject.source,d.oldSource.pin);
 eq("complete new subject",I.subject,{source:d.source.pin,bindings:d.bindings.pin});eq("entry",I.entry_point,"buildFinite196Native23Adoption(input)");
 eq("exact74 regions",e.length,74);eq("binding removed",e[0].before,d.oldSource.raw.match(/^const NATIVE22_ADOPTION_BINDINGS=.*;$/m)[0]);eq("placeholder",e[0].after,"const __NATIVE23_BINDINGS_PLACEHOLDER__=null;");
 eq("binding inserted",e[73].after,"const NATIVE23_ADOPTION_BINDINGS="+JSON.stringify(B)+";");eq("placeholder closed",e[73].before,e[0].after);
 const pairs=[["NATIVE22","NATIVE23"],["Native22","Native23"],["native22","native23"],["prior159","prior162"],["actual159","actual162"],["baseline159","baseline162"],["first159","first162"],["First159","First162"],["Copy159","Copy162"],["current1075","current1078"],["prior1075","prior1078"],["baseline1075","baseline1078"],["PRIOR1075","PRIOR1078"],["retained_actual156","retained_actual159"],["prior_actual156","prior_actual159"],["plan.baseline.actual156","plan.baseline.actual159"],["retained actual156","retained actual159"],["prior Native21 complete adoption","prior Native22 complete adoption"],["plan.baseline.native21_adoption","plan.baseline.native22_adoption"],["plan current Native21 admission","plan current Native22 admission"],["prior Native21 retained held admission","prior Native22 retained held admission"],["prior Native21 retained Native12 authority","prior Native22 retained Native12 authority"],["exact(priorAdoption.observer_execution,B.prior_native21_observer_execution,","exact(priorAdoption.prior_native21_observer_execution,B.prior_native21_observer_execution,"],["plan immediate Native21 adoption","plan immediate Native22 adoption"],['exact(plan.prior_actual_authority.ratification,B.prior_native21_ratification,"plan immediate Native21 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native22_ratification,"plan immediate Native22 ratification");']];
 for(let i=1;i<73;i++){const x=e[i];let ok=pairs.some(([l,r])=>x.before===l&&x.after===r);
 if(i>=44&&i<=56)ok=x.after===x.before.replaceAll("159","162").replaceAll("83752408","84308200").replaceAll("1075","1078");
 if(i===71)ok=x.after.includes('[3,3,0,0],"prior Native22 exact all-pass partition"')&&x.after.includes('["a33c13f3bbfc9e8ad06f463e53ccf95de9cac552","1846e2aa5790f1e9002725ce1625bd09feff71b2","678b1b22b877a5b9346fedf92107d5d09971599d"]')&&x.after.includes('for(const k of ["rejected_sources","uninvoked","unresolved_sources","no_source_entry"])exact(priorAdoption[k],[]')&&!/rejected_sources\[|uninvoked\[/.test(x.after)&&x.after.split("\n").length===8;
 if(i===72)ok=x.after==='    prior_native22_observer_execution:copy(B.prior_native22_observer_execution),\n    prior_native22_ratification:B.prior_native22_ratification,\n'+x.before;
 ck("reviewed whole-source region "+i,ok);}
 eq("exact observer peer",[B.observer_peer,d.observerPeer.data.status],[d.observerPeer.pin,"CLOSED_COMPACT_FINITE196_NATIVE23_OBSERVER"]);
 eq("one original observer invocation",B.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1});
 eq("actual mixed partition totals",[O.complete_batch,O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits,O.current_member_count],[true,1,4,3,30]);
 eq("actual complete dispositions",O.source_dispositions.map(x=>[x.index,x.status,x.consumed]),[[0,"SOURCE_REJECTED",true],[1,"EXPLICIT_UNINVOKED",false],[2,"SOURCE_AND_TYPE_PASS_CANDIDATE",true]]);
 eq("only Row25 admitted",O.admitted_candidates.map(x=>[x.source.git_blob,x.object.git_blob,x.object.bytes]),[["4f0cafe32f7def1630d78e89a76d91d9431aa563","35aa3f1cfbfaa5fba4a50b9e20ad55051543680f",300096]]);
 eq("prospective counts",[162+O.admitted_candidates.length,1078+O.source_dispositions.filter(x=>x.consumed).length,84308200+O.admitted_candidates.reduce((n,x)=>n+x.object.bytes,0)],[163,1080,84608296]);
 eq("physical receipt",B.actual_evidence.physical_stage_readback,d.physicalReadback.pin);eq("physical commit",B.actual_evidence.physical_commit,d.readback.data.physical_checkpoint);eq("custody field",d.custody.data.physical_checkpoint,d.readback.data.physical_checkpoint);
 ck("no external action in helper",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 eq("no author actual invocation",I.execution_by_author.actual_adopter_invocations,0);
 const findings=checks.filter(x=>!x.matched);return{schema:"P196_NATIVE23_ROOT_ADOPTER_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW",comparisons:checks.length,independent_root_checks:checks.length-base,findings,checks,actual_adopter_invocations:0,source_or_type_replays:0,original_endpoint_requests:0};
}
