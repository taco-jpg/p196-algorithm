function checkNative24Adopter(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,a=d.priorAdoption.data,s=d.source.raw,old=d.oldSource.raw,w=d.inverse.data;
 for(const[k,q]of Object.entries(d.documents))eq("Whole immutable bytes "+k,H.textPin(q.raw),q.pin);
 eq("Whole original source",w.before_utf8,old);eq("Whole derived source",w.after_utf8,s);eq("Original source pin",w.before,d.oldSource.pin);eq("Derived source pin",w.after,d.source.pin);
 let f=old;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Complete forward reconstruction",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Inverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Complete reverse reconstruction",r,old);
 const part=(x,start,end)=>{const i=x.indexOf(start),j=x.indexOf(end,i);if(i<0||j<i)throw Error("missing exact region");return x.slice(i,j);};
 eq("Literal hash and UTF8 helpers",old.slice(0,old.indexOf("const NATIVE23_ADOPTION_BINDINGS")),s.slice(0,s.indexOf("const NATIVE24_ADOPTION_BINDINGS")));
 eq("Literal complete admission and axiom gate",part(s,"  const candidates=obs.admitted_candidates;","  const totalProviders="),part(old,"  const candidates=obs.admitted_candidates;","  const totalProviders="));
 eq("Literal selected evidence preservation",part(s,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),part(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 const partition=part(s,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;").replace("obs.restored_providers,163","obs.restored_providers,162").replace("obs.restored_providers===163","obs.restored_providers===162");
 eq("Literal complete and partial disposition gate",partition,part(old,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;"));
 eq("Exact bindings embedded",s.includes("const NATIVE24_ADOPTION_BINDINGS="+JSON.stringify(b)+";"),true);
 eq("Plan binding",b.plan,d.plan.pin);eq("Observer binding",b.observer,d.observer.pin);eq("Observer schema binding",b.observer_schema,d.observerSchema.pin);if(d.observerPeer){
 eq("Root observer peer binding",b.observer_peer,d.observerPeer.pin);
 for(const[k,q]of [["source",d.observer],["plan",d.plan],["schema",d.observerSchema]])eq("Root reviewed "+k,d.observerPeer.data.subject[k],q.pin);
 eq("Root observer peer findings",d.observerPeer.data.findings,[]);
 }else{eq("Pending peer only in preparation",d.mode,"PREPARATION");eq("Pending exact Root observer peer",b.observer_peer,null);}

 eq("Prior provider binding",b.prior_providers,d.providers.pin);eq("Prior consumption binding",b.prior_consumption,d.current.pin);eq("Prior adoption binding",b.prior_adoption,d.priorAdoption.pin);
 eq("Prior schemas",b.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:a.schema});
 eq("Exact prior count",[d.providers.data.providers.length,d.providers.data.counts.providers,d.providers.data.counts.total_object_bytes],[163,163,84608296]);
 eq("Exact prior consumption",[d.current.data.count,d.current.data.excluded_source_ids.length,new Set(d.current.data.excluded_source_ids).size],[1080,1080,1080]);
 eq("Exact prior table parent",d.providers.data.retained_actual162,p.baseline.actual162);eq("Exact prior adoption parent",a.prior_actual162,d.providers.data.retained_actual162);
 eq("Exact prior table authority",d.providers.data.adoption,d.priorAdoption.pin);eq("Exact prior ledger authority",d.providers.data.current1080,d.current.pin);
 eq("Immediate Native23 observer1 accounting",b.prior_native23_observer_execution,a.observer_execution);eq("Immediate Native23 ratification",b.prior_native23_ratification,p.prior_actual_authority.ratification);
 eq("Retained Native17 accounting",b.prior_native17_observer_execution,a.prior_native17_observer_execution);eq("Retained Native17 ratification",b.prior_native17_ratification,a.prior_native17_ratification);
 eq("Retained Native18 accounting",b.prior_native18_observer_execution,a.prior_native18_observer_execution);eq("Retained Native18 ratification",b.prior_native18_ratification,a.prior_native18_ratification);
 eq("Retained Native19 accounting",b.prior_native19_observer_execution,a.prior_native19_observer_execution);eq("Retained Native19 ratification",b.prior_native19_ratification,a.prior_native19_ratification);
 eq("Retained Native20 accounting",b.prior_native20_observer_execution,a.prior_native20_observer_execution);eq("Retained Native20 ratification",b.prior_native20_ratification,a.prior_native20_ratification);
 eq("Retained Native21 accounting",b.prior_native21_observer_execution,a.prior_native21_observer_execution);eq("Retained Native21 ratification",b.prior_native21_ratification,a.prior_native21_ratification);
 eq("Retained Native22 accounting",b.prior_native22_observer_execution,a.prior_native22_observer_execution);eq("Retained Native22 ratification",b.prior_native22_ratification,a.prior_native22_ratification);
 eq("Native23 exact prior partition counts",[a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[1,2,1,1]);
 eq("Native23 admitted Row25 identity",a.source_and_type_admissions.map(r=>r.source.git_blob),["4f0cafe32f7def1630d78e89a76d91d9431aa563"]);
 eq("Native23 complete prior dispositions",a.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"]);
 eq("Native23 rejected old TwoCell",a.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305");
 eq("Native23 uninvoked Primitive",a.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac");
 for(const k of ["unresolved_sources","no_source_entry"])eq("Native23 historical empty scope "+k,a[k],[]);
 eq("Exact prior Native23 publication accounting",b.prior_native23_publication_history,p.prior_actual_authority.native23_publication_history);
 eq("Distinct prior publication calls and actual activation",[b.prior_native23_publication_history.publisher_invocations,b.prior_native23_publication_history.actual_native_activations],[2,1]);
 eq("Prior publication history preserved in output",s.includes("prior_native23_publication_history:copy(B.prior_native23_publication_history),"),true);
 eq("Exact current custody field remains inherited",s.includes("custody.physical_checkpoint"),true);
 eq("Retained Native16 observer2 accounting",b.prior_native16_observer_execution,a.prior_native16_observer_execution);eq("Retained Native16 history",b.prior_native16_observer_history.error_history,a.prior_native16_observer_error_history);eq("Retained Native16 ratification",b.prior_native16_observer_history.ratification,a.prior_native16_ratification);
 eq("Held BaseSafety separate admission",b.prior_held_base_safety_adoption,p.held_base_safety_actual_authority.adoption);eq("Held zero new consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);eq("Native11 zero-entry history",b.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("Fixed four-source counts",b.expected_counts,p.counts);eq("Fixed original identity",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("First163 output invariant",s.includes('exact(providers.slice(0,163),prior.providers,"first163 complete rows remain literal");'),true);
 eq("Actual-source-consumption derived total",s.includes('exact(ids.length,1080+consumed.length,"only actually consumed fresh identities added");'),true);
 eq("Fail-closed actual peer",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound");'),true);
 eq("Fail-closed actual evidence",s.includes('for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);'),true);
 if(d.mode==="PREPARATION"){for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","physical_commit"])eq("Pending actual evidence "+k,b.actual_evidence[k],null);eq("Reported raw tree only",b.actual_evidence.raw_tree,d.reportedRawTree);eq("Actual execution unbound",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});}
 let parses=false;try{new Function(s);parses=true;}catch{}eq("Syntax only",parses,true);
 return {schema:"P196_FINITE196_NATIVE24_ADOPTION_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",mode:d.mode,comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,syntax_only:true,synthetic_replays:0};
}
function preflightNative24ActualMetadata(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,o=d.observation.data,input=d.observerInput.data,rb=d.readback.data;
 for(const[k,w]of Object.entries({observation:d.observation,observer_input:d.observerInput,member_readback:d.readback,custody:d.custody,physical_stage_readback:d.physicalReadback})){eq("Actual full document "+k,H.textPin(w.raw),w.pin);eq("Bound actual document "+k,b.actual_evidence[k],w.pin);}
 eq("Exact actual observation plan",o.plan,d.plan.pin);eq("Exact actual observation input schema",input.schema,p.input_contract.schema);
 const docs=input.documents,native={};for(const[k,w]of Object.entries(docs)){eq("Whole embedded original "+k,H.textPin(w.raw),w.pin);native[k]=JSON.parse(w.raw);}
 eq("Observed six document pins",o.documents,Object.fromEntries(Object.entries(docs).map(([k,w])=>[k,w.pin])));
 eq("Observation no findings",o.findings,[]);eq("Observation check count",o.comparisons,o.checks.length);eq("Observation checks all passed",o.checks.every(x=>x.pass===true),true);
 eq("Exact original observation identity",[o.run_id,o.job_id,o.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Exact native activation",native.activation,p.original_activation);
 eq("Current origin in custody",[native.custody.run_id,native.custody.job_id,native.custody.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Custody document",docs.custody.pin,d.custody.pin);
 eq("Complete inventory/member readback pin",rb.inventory,docs.inventory.pin);eq("Exact readback schema",rb.schema,d.readbackSchema);eq("Readback status",rb.status,"ALL_CURRENT_MEMBER_BYTES_MATCH");
 const inv=native.inventory;eq("Readback full cardinality",[rb.member_count,rb.files.length,inv.files.length],[inv.file_count,inv.file_count,inv.file_count]);eq("Readback totals",[rb.unique_blob_count,rb.total_bytes],[inv.unique_blob_count,inv.total_bytes]);eq("Root readback document",native.custody.member_readback,d.readback.pin);
 eq("All current members observed",[o.all_current_members_read,o.current_member_count],[true,inv.file_count]);eq("Physical commit joins",[rb.physical_checkpoint,native.custody.physical_checkpoint],[b.actual_evidence.physical_commit,b.actual_evidence.physical_commit]);eq("Raw tree join",inv.raw_tree,b.actual_evidence.raw_tree);eq("Physical current prefix",rb.physical_prefix,p.checkpoint_root+"/original/raw/");eq("Physical readback join",rb.physical_stage_readback,d.physicalReadback.pin);
 const files=new Map(inv.files.map(x=>[x.path,x.pin]));eq("Unique member paths",files.size,inv.file_count);eq("Unique member blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.unique_blob_count);eq("Member byte total",inv.files.reduce((n,x)=>n+x.pin.bytes,0),inv.total_bytes);
 for(const x of rb.files){eq("Verified readback pin "+x.path,x.pin,files.get(x.path));eq("Verified whole-read marker "+x.path,x.whole_read,true);}
 eq("Exact selected identity cardinality",[o.selected_sources,o.source_dispositions.length],[p.targets.length,p.targets.length]);
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],q=o.source_dispositions[i];eq("Selected source identity "+i,[q.index,q.module,q.source],[t.index,t.module,t.source]);eq("Actual marker consumption "+i,q.consumed,files.has("source_"+i+"/SOURCE_CONSUMED.json"));}
 const pass=o.source_dispositions.filter(x=>x.status==="SOURCE_AND_TYPE_PASS_CANDIDATE");eq("Only real PASS candidate indices",o.admitted_candidates.map(x=>x.index),pass.map(x=>x.index));
 for(const c of o.admitted_candidates){const t=p.targets[c.index];eq("Actual candidate complete interface "+c.index,[c.source,c.driver,c.public_type_count,c.ordered_audits],[t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);eq("Actual candidate source object "+c.index,c.object,files.get(c.object_member.path));}
 eq("Derived actual admission totals",[o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[o.admitted_candidates.length,o.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),o.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
 eq("Root actual invocation accounting",b.observer_execution,d.rootExecution);
 return {schema:"P196_FINITE196_NATIVE24_ACTUAL_DOCUMENT_PREFLIGHT_V1",status:findings.length?"METADATA_FINDINGS":"ALL_CURRENT_DOCUMENT_CONSUMER_FIELDS_MATCH",comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
function rootReviewNative24Adopter(d,I,H){
 const a=checkNative24Adopter(d,H),b=preflightNative24ActualMetadata(d,H),checks=[...a.checks,...b.checks],base=checks.length;
 const ck=(label,v)=>checks.push({label:"ROOT "+label,matched:!!v}),eq=(n,x,y)=>ck(n,H.equal(x,y)),old=d.closedPriorPeer.data,e=d.inverse.data.ordered_edits,B=d.bindings.data,O=d.observation.data;
 eq("closed prior independent peer",old.status,"CLOSED_COMPACT_FINITE196_NATIVE23_DATA_ADOPTER");eq("prior findings",old.findings,[]);eq("whole prior helper",old.subject.source,d.oldSource.pin);
 eq("complete new subject",I.subject,{source:d.source.pin,bindings:d.bindings.pin});eq("entry",I.entry_point,"buildFinite196Native24Adoption(input)");
 eq("exact76 regions",e.length,76);eq("binding removed",e[0].before,d.oldSource.raw.match(/^const NATIVE23_ADOPTION_BINDINGS=.*;$/m)[0]);eq("placeholder",e[0].after,"const __NATIVE24_BINDINGS_PLACEHOLDER__=null;");
 eq("binding inserted",e[75].after,"const NATIVE24_ADOPTION_BINDINGS="+JSON.stringify(B)+";");eq("placeholder closed",e[75].before,e[0].after);
 const pairs=[["NATIVE23","NATIVE24"],["Native23","Native24"],["native23","native24"],["prior162","prior163"],["actual162","actual163"],["baseline162","baseline163"],["first162","first163"],["First162","First163"],["Copy162","Copy163"],["current1078","current1080"],["prior1078","prior1080"],["baseline1078","baseline1080"],["PRIOR1078","PRIOR1080"],["retained_actual159","retained_actual162"],["prior_actual159","prior_actual162"],["plan.baseline.actual159","plan.baseline.actual162"],["retained actual159","retained actual162"],["prior Native22 complete adoption","prior Native23 complete adoption"],["plan.baseline.native22_adoption","plan.baseline.native23_adoption"],["plan current Native22 admission","plan current Native23 admission"],["prior Native22 retained held admission","prior Native23 retained held admission"],["prior Native22 retained Native12 authority","prior Native23 retained Native12 authority"],["exact(priorAdoption.observer_execution,B.prior_native22_observer_execution,","exact(priorAdoption.prior_native22_observer_execution,B.prior_native22_observer_execution,"],["plan immediate Native22 adoption","plan immediate Native23 adoption"],['exact(plan.prior_actual_authority.ratification,B.prior_native22_ratification,"plan immediate Native22 ratification");','exact(plan.prior_actual_authority.ratification,B.prior_native23_ratification,"plan immediate Native23 ratification");']];
 const historyLines=[
 '  exact(priorAdoption.observer_execution,B.prior_native23_observer_execution,"prior Native23 exact adopted invocation accounting");',
 '  exact([B.prior_native23_observer_execution.actual_observer_invocations,B.prior_native23_observer_execution.complete_results,B.prior_native23_observer_execution.original_job_log_requests],[1,1,1],"prior Native23 one awaited observation and one retained result");',
 '  exact(priorAdoption.prior_native22_ratification,B.prior_native22_ratification,"prior adoption retains exact Native22 ratification");',
 '  exact(plan.prior_actual_authority.prior_native22_ratification,B.prior_native22_ratification,"plan retains Native22 ratification");',
 '  exact(plan.prior_actual_authority.native23_publication_history,B.prior_native23_publication_history,"exact prior Native23 publication history");',
 '  exact([B.prior_native23_publication_history.publisher_invocations,B.prior_native23_publication_history.actual_native_activations],[2,1],"prior publisher2 produced one actual native activation");',
 '  exact([priorAdoption.source_and_type_admissions.length,priorAdoption.consumed.length,priorAdoption.rejected_sources.length,priorAdoption.uninvoked.length],[1,2,1,1],"prior Native23 exact mixed partition");',
 '  exact(priorAdoption.source_dispositions.map(r=>r.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"],"prior Native23 complete dispositions");',
 '  exact(priorAdoption.source_and_type_admissions.map(r=>r.source.git_blob),["4f0cafe32f7def1630d78e89a76d91d9431aa563"],"prior admitted Row25 identity");',
 '  exact(priorAdoption.rejected_sources[0].source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305","prior rejected TwoCell identity");',
 '  exact([priorAdoption.rejected_sources[0].consumed,priorAdoption.rejected_sources[0].admitted],[true,false],"prior rejected TwoCell consumed but not qualified");',
 '  exact(priorAdoption.uninvoked[0].source.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac","prior uninvoked Primitive identity");',
 '  exact([priorAdoption.uninvoked[0].status,priorAdoption.uninvoked[0].consumed],["EXPLICIT_UNINVOKED",false],"prior Primitive has no source consumption");',
 '  for(const k of ["unresolved_sources","no_source_entry"])exact(priorAdoption[k],[],"prior Native23 explicit empty scope "+k);'
 ];
 for(let i=1;i<75;i++){const x=e[i];let ok=pairs.some(([l,r])=>x.before===l&&x.after===r);
 if(i>=44&&i<=56)ok=x.after===x.before.replaceAll("162","163").replaceAll("84308200","84608296").replaceAll("1078","1080");
 if(i===71)ok=x.after===historyLines.join("\n");
 if(i===72)ok=x.after==='    prior_native23_observer_execution:copy(B.prior_native23_observer_execution),\n    prior_native23_ratification:B.prior_native23_ratification,\n    prior_native23_publication_history:copy(B.prior_native23_publication_history),\n'+x.before;
 if(i===73)ok=x.before==='["P196_NATIVE24_CURRENT_MEMBER_READBACK_V1","ALL_WHOLE_ORIGINAL_CURRENT_MEMBERS_MATCH",refs.inventory]'&&x.after==='["P196_FINITE196_NATIVE24_FULL_MEMBER_READBACK_V1","ALL_CURRENT_MEMBER_BYTES_MATCH",refs.inventory]';
 if(i===74)ok=x.before==='exact(row.status,"WHOLE_CURRENT_BYTES_MATCH","Root complete actual-byte match "+row.path);'&&x.after==='exact(row.whole_read,true,"Root complete actual-byte match "+row.path);';
 ck("reviewed whole-source region "+i,ok);}
 eq("exact observer peer",[B.observer_peer,d.observerPeer.data.status],[d.observerPeer.pin,"CLOSED_COMPACT_FINITE196_NATIVE24_OBSERVER"]);
 eq("one original observer invocation",B.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1});
 eq("actual mixed partition totals",[O.complete_batch,O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits,O.current_member_count],[true,1,2,2,43]);
 eq("actual complete dispositions",O.source_dispositions.map(x=>[x.index,x.status,x.consumed]),[[0,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[1,"SOURCE_REJECTED",true],[2,"SOURCE_REJECTED",true],[3,"SOURCE_REJECTED",true]]);
 eq("only TwoCell admitted",O.admitted_candidates.map(x=>[x.source.git_blob,x.object.git_blob,x.object.bytes]),[["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2","7b719e3d49d68daf07d2bec87cdb26579b14bd1a",302200]]);
 eq("prospective counts",[163+O.admitted_candidates.length,1080+O.source_dispositions.filter(x=>x.consumed).length,84608296+O.admitted_candidates.reduce((n,x)=>n+x.object.bytes,0)],[164,1084,84910496]);
 eq("physical receipt",B.actual_evidence.physical_stage_readback,d.physicalReadback.pin);eq("physical commit",B.actual_evidence.physical_commit,d.readback.data.physical_checkpoint);eq("custody field",d.custody.data.physical_checkpoint,d.readback.data.physical_checkpoint);
 ck("no external action in helper",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(d.source.raw));
 eq("no author actual invocation",I.execution_by_author.actual_adopter_invocations,0);
 eq("exact preserved provider count",d.providers.data.providers.length,163);eq("exact current consumed count",d.current.data.count,1080);
 const findings=checks.filter(x=>!x.matched);return{schema:"P196_NATIVE24_ROOT_ADOPTER_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_REVIEW",comparisons:checks.length,independent_root_checks:checks.length-base,findings,checks,actual_adopter_invocations:0,source_or_type_replays:0,original_endpoint_requests:0};
}