function checkNative20Adopter(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,a=d.priorAdoption.data,s=d.source.raw,old=d.oldSource.raw,w=d.inverse.data;
 for(const[k,q]of Object.entries(d.documents))eq("Whole immutable bytes "+k,H.textPin(q.raw),q.pin);
 eq("Whole original source",w.before_utf8,old);eq("Whole derived source",w.after_utf8,s);eq("Original source pin",w.before,d.oldSource.pin);eq("Derived source pin",w.after,d.source.pin);
 let f=old;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Complete forward reconstruction",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Inverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Complete reverse reconstruction",r,old);
 const part=(x,start,end)=>{const i=x.indexOf(start),j=x.indexOf(end,i);if(i<0||j<i)throw Error("missing exact region");return x.slice(i,j);};
 eq("Literal hash and UTF8 helpers",old.slice(0,old.indexOf("const NATIVE19_ADOPTION_BINDINGS")),s.slice(0,s.indexOf("const NATIVE20_ADOPTION_BINDINGS")));
 eq("Literal complete admission and axiom gate",part(s,"  const candidates=obs.admitted_candidates;","  const totalProviders="),part(old,"  const candidates=obs.admitted_candidates;","  const totalProviders="));
 eq("Literal selected evidence preservation",part(s,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),part(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 const partition=part(s,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;").replace("obs.restored_providers,155","obs.restored_providers,153").replace("obs.restored_providers===155","obs.restored_providers===153");
 eq("Literal complete and partial disposition gate",partition,part(old,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;"));
 eq("Exact bindings embedded",s.includes("const NATIVE20_ADOPTION_BINDINGS="+JSON.stringify(b)+";"),true);
 eq("Plan binding",b.plan,d.plan.pin);eq("Observer binding",b.observer,d.observer.pin);eq("Observer schema binding",b.observer_schema,d.observerSchema.pin);if(d.observerPeer){
 eq("Root observer peer binding",b.observer_peer,d.observerPeer.pin);
 for(const[k,q]of [["source",d.observer],["plan",d.plan],["schema",d.observerSchema]])eq("Root reviewed "+k,d.observerPeer.data.subject[k],q.pin);
 eq("Root observer peer findings",d.observerPeer.data.findings,[]);
 }else{eq("Pending peer only in preparation",d.mode,"PREPARATION");eq("Pending exact Root observer peer",b.observer_peer,null);}

 eq("Prior provider binding",b.prior_providers,d.providers.pin);eq("Prior consumption binding",b.prior_consumption,d.current.pin);eq("Prior adoption binding",b.prior_adoption,d.priorAdoption.pin);
 eq("Prior schemas",b.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:a.schema});
 eq("Exact prior count",[d.providers.data.providers.length,d.providers.data.counts.providers,d.providers.data.counts.total_object_bytes],[155,155,82804432]);
 eq("Exact prior consumption",[d.current.data.count,d.current.data.excluded_source_ids.length,new Set(d.current.data.excluded_source_ids).size],[1069,1069,1069]);
 eq("Exact prior table parent",d.providers.data.retained_actual153,p.baseline.actual153);eq("Exact prior adoption parent",a.prior_actual153,d.providers.data.retained_actual153);
 eq("Exact prior table authority",d.providers.data.adoption,d.priorAdoption.pin);eq("Exact prior ledger authority",d.providers.data.current1069,d.current.pin);
 eq("Immediate Native19 observer1 accounting",b.prior_native19_observer_execution,a.observer_execution);eq("Immediate Native19 ratification",b.prior_native19_ratification,p.prior_actual_authority.ratification);
 eq("Retained Native17 accounting",b.prior_native17_observer_execution,a.prior_native17_observer_execution);eq("Retained Native17 ratification",b.prior_native17_ratification,a.prior_native17_ratification);
 eq("Retained Native18 accounting",b.prior_native18_observer_execution,a.prior_native18_observer_execution);eq("Retained Native18 ratification",b.prior_native18_ratification,a.prior_native18_ratification);
 eq("Native19 exact prior partition counts",[a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length],[2,3,1]);
 eq("Native19 rejected old Scalar",[a.rejected_sources[0].source.git_blob,a.rejected_sources[0].consumed,a.rejected_sources[0].admitted],["6ff2888213081747d3510d49b2939b748714f834",true,false]);
 for(const k of ["uninvoked","unresolved_sources","no_source_entry"])eq("Native19 historical empty scope "+k,a[k],[]);
 eq("No empty prior-uninvoked indexing",/priorAdoption\.uninvoked\s*\[0\]/.test(s),false);
 eq("Retained Native16 observer2 accounting",b.prior_native16_observer_execution,a.prior_native16_observer_execution);eq("Retained Native16 history",b.prior_native16_observer_history.error_history,a.prior_native16_observer_error_history);eq("Retained Native16 ratification",b.prior_native16_observer_history.ratification,a.prior_native16_ratification);
 eq("Held BaseSafety separate admission",b.prior_held_base_safety_adoption,p.held_base_safety_actual_authority.adoption);eq("Held zero new consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);eq("Native11 zero-entry history",b.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("Fixed three-source counts",b.expected_counts,p.counts);eq("Fixed original identity",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("First155 output invariant",s.includes('exact(providers.slice(0,155),prior.providers,"first155 complete rows remain literal");'),true);
 eq("Actual-source-consumption derived total",s.includes('exact(ids.length,1069+consumed.length,"only actually consumed fresh identities added");'),true);
 eq("Fail-closed actual peer",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound");'),true);
 eq("Fail-closed actual evidence",s.includes('for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);'),true);
 if(d.mode==="PREPARATION"){for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","physical_commit"])eq("Pending actual evidence "+k,b.actual_evidence[k],null);eq("Reported raw tree only",b.actual_evidence.raw_tree,d.reportedRawTree);eq("Actual execution unbound",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});}
 let parses=false;try{new Function(s);parses=true;}catch{}eq("Syntax only",parses,true);
 return {schema:"P196_FINITE196_NATIVE20_ADOPTION_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",mode:d.mode,comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,syntax_only:true,synthetic_replays:0};
}
function preflightNative20ActualMetadata(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,o=d.observation.data,input=d.observerInput.data,rb=d.readback.data;
 for(const[k,w]of Object.entries({observation:d.observation,observer_input:d.observerInput,member_readback:d.readback,custody:d.custody,physical_stage_readback:d.physicalReadback})){eq("Actual full document "+k,H.textPin(w.raw),w.pin);eq("Bound actual document "+k,b.actual_evidence[k],w.pin);}
 eq("Exact actual observation plan",o.plan,d.plan.pin);eq("Exact actual observation input schema",input.schema,p.input_contract.schema);
 const docs=input.documents,native={};for(const[k,w]of Object.entries(docs)){eq("Whole embedded original "+k,H.textPin(w.raw),w.pin);native[k]=JSON.parse(w.raw);}
 eq("Observed six document pins",o.documents,Object.fromEntries(Object.entries(docs).map(([k,w])=>[k,w.pin])));
 eq("Observation no findings",o.findings,[]);eq("Observation check count",o.comparisons,o.checks.length);eq("Observation checks all passed",o.checks.every(x=>x.pass===true),true);
 eq("Exact original observation identity",[o.run_id,o.job_id,o.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Exact native activation",native.activation,p.original_activation);
 eq("Current origin in custody",[native.custody.run_id,native.custody.job_id,native.custody.head],[b.origin.run_id,b.origin.job_id,b.origin.head]);eq("Custody document",docs.custody.pin,d.custody.pin);
 eq("Complete inventory/member readback pin",rb.inventory,docs.inventory.pin);eq("Exact readback schema",rb.schema,d.readbackSchema);eq("Readback status",rb.status,"ALL_CURRENT_MEMBER_BYTES_HASH_MATCH");
 const inv=native.inventory;eq("Readback full cardinality",[rb.member_count,rb.files.length,inv.files.length],[inv.file_count,inv.file_count,inv.file_count]);eq("Readback totals",[rb.unique_blob_count,rb.total_bytes],[inv.unique_blob_count,inv.total_bytes]);eq("Root readback document",native.custody.member_readback,d.readback.pin);
 eq("All current members observed",[o.all_current_members_read,o.current_member_count],[true,inv.file_count]);eq("Physical commit joins",[rb.physical_checkpoint,native.custody.physical_commit],[b.actual_evidence.physical_commit,b.actual_evidence.physical_commit]);eq("Raw tree join",inv.raw_tree,b.actual_evidence.raw_tree);eq("Physical current prefix",rb.physical_prefix,p.checkpoint_root+"/original/raw");eq("Physical readback join",rb.physical_stage_readback,d.physicalReadback.pin);
 const files=new Map(inv.files.map(x=>[x.path,x.pin]));eq("Unique member paths",files.size,inv.file_count);eq("Unique member blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.unique_blob_count);eq("Member byte total",inv.files.reduce((n,x)=>n+x.pin.bytes,0),inv.total_bytes);
 for(const x of rb.files){eq("Verified readback pin "+x.path,x.pin,files.get(x.path));eq("Verified readback status "+x.path,x.status,"WHOLE_CURRENT_BYTES_MATCH");}
 eq("Exact selected identity cardinality",[o.selected_sources,o.source_dispositions.length],[p.targets.length,p.targets.length]);
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],q=o.source_dispositions[i];eq("Selected source identity "+i,[q.index,q.module,q.source],[t.index,t.module,t.source]);eq("Actual marker consumption "+i,q.consumed,files.has("source_"+i+"/SOURCE_CONSUMED.json"));}
 const pass=o.source_dispositions.filter(x=>x.status==="SOURCE_AND_TYPE_PASS_CANDIDATE");eq("Only real PASS candidate indices",o.admitted_candidates.map(x=>x.index),pass.map(x=>x.index));
 for(const c of o.admitted_candidates){const t=p.targets[c.index];eq("Actual candidate complete interface "+c.index,[c.source,c.driver,c.public_type_count,c.ordered_audits],[t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);eq("Actual candidate source object "+c.index,c.object,files.get(c.object_member.path));}
 eq("Derived actual admission totals",[o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[o.admitted_candidates.length,o.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),o.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
 eq("Root actual invocation accounting",b.observer_execution,d.rootExecution);
 return {schema:"P196_FINITE196_NATIVE20_ACTUAL_DOCUMENT_PREFLIGHT_V1",status:findings.length?"METADATA_FINDINGS":"ALL_CURRENT_DOCUMENT_CONSUMER_FIELDS_MATCH",comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0};
}

function reviewNative20AdopterRoot(d,I,oldPeer,H){
 const a=checkNative20Adopter(d,H),b=preflightNative20ActualMetadata(d,H),checks=[...a.checks,...b.checks],ck=(label,pass)=>checks.push({label:"ROOT "+label,matched:!!pass}),eq=(l,x,y)=>ck(l,H.equal(x,y));
 const V=d.inverse.data,B=d.bindings.data,src=d.source.raw,P=d.priorAdoption.data;
 eq("prior independently closed helper",V.before,oldPeer.helper);ck("prior exact closed peer",oldPeer.status==="CLOSED_DATA_ONLY_ADOPTER_FOR_EXACT_ACTUAL_OBSERVATION"&&oldPeer.findings.length===0);eq("complete74 edits",V.ordered_edits.length,74);
 const swaps={NATIVE19:"NATIVE20",Native19:"Native20",native19:"native20",prior153:"prior155",actual153:"actual155",baseline153:"baseline155",first153:"first155",First153:"First155",Copy153:"Copy155",current1066:"current1069",prior1066:"prior1069",baseline1066:"baseline1069",PRIOR1066:"PRIOR1069"};
 for(let i=1;i<=43;i++)eq("named identity substitution "+i,V.ordered_edits[i].after,swaps[V.ordered_edits[i].before]);
 for(let i=44;i<=56;i++){const e=V.ordered_edits[i];eq("exact current cardinality substitution "+i,e.after,e.before.replaceAll("153","155").replaceAll("1066","1069").replaceAll("82245984","82804432"));}
 for(let i=57;i<=62;i++){const e=V.ordered_edits[i];eq("retained prior generation "+i,e.after,e.before.replaceAll("actual145","actual153"));}
 for(let i=63;i<=67;i++){const e=V.ordered_edits[i];eq("immediate prior adoption identity "+i,e.after,e.before.replaceAll("Native18","Native19").replaceAll("native18","native19"));}
 eq("nested Native18 historical execution rewrite",V.ordered_edits[68].after,V.ordered_edits[68].before.replace("priorAdoption.observer_execution","priorAdoption.prior_native18_observer_execution"));
 eq("immediate prior label",V.ordered_edits[69].after,V.ordered_edits[69].before.replaceAll("Native18","Native19"));
 eq("immediate prior ratification",V.ordered_edits[70].after,V.ordered_edits[70].before.replaceAll("Native18","Native19").replaceAll("native18","native19"));
 eq("retain Native19 record alongside Native18",V.ordered_edits[72].after,'    prior_native19_observer_execution:copy(B.prior_native19_observer_execution),\n    prior_native19_ratification:B.prior_native19_ratification,\n'+V.ordered_edits[72].before);
 eq("historical Native19 actual partition",[P.source_and_type_admissions.length,P.consumed.length,P.rejected_sources.length],[2,3,1]);
 eq("historical rejected scalar exact identity",P.rejected_sources[0].source.git_blob,"6ff2888213081747d3510d49b2939b748714f834");
 eq("historical rejected scalar excludes admission",[P.rejected_sources[0].consumed,P.rejected_sources[0].admitted],[true,false]);
 for(const k of ["uninvoked","unresolved_sources","no_source_entry"])eq("historical closed empty scope "+k,P[k],[]);
 eq("separate older invocation history",B.prior_native16_observer_execution,P.prior_native16_observer_execution);eq("exact immediate prior invocation history",B.prior_native19_observer_execution,P.observer_execution);
 eq("literal retained Native18 execution",B.prior_native18_observer_execution,P.prior_native18_observer_execution);eq("literal retained Native18 ratification",B.prior_native18_ratification,P.prior_native18_ratification);
 eq("final binding literal",V.ordered_edits[73].after,"const NATIVE20_ADOPTION_BINDINGS="+JSON.stringify(B)+";");
 eq("interface source",I.subject.source,d.source.pin);eq("interface bindings",I.subject.bindings,d.bindings.pin);eq("interface inverse",I.exact_derivation.whole_inverse,d.inverse.pin);
 eq("interface exact actual evidence",I.actual_evidence,B.actual_evidence);eq("interface exact current execution",I.current_native20_execution,B.observer_execution);eq("exact run origin",I.origin,B.origin);eq("full readback schema",I.actual_member_readback_schema,d.readback.data.schema);
 const inputNames={plan:"plan",prior_providers:"providers",prior_consumption:"current",prior_adoption:"priorAdoption",observation:"observation",observer_input:"observerInput",member_readback:"readback"};
 for(const[name,key]of Object.entries(inputNames))eq("complete immutable input "+name,I.input.documents[name],d[key].pin);
 eq("exact8 input document names",Object.keys(I.input.documents).sort(),[...Object.keys(inputNames),"prior_observer_error_history"].sort());
 eq("exact retained error history input",I.input.documents.prior_observer_error_history,B.prior_native16_observer_history.error_history);
 ck("source purity retained",!/\b(?:fetch|import|process|tools|eval)\s*\(|\b(?:globalThis|XMLHttpRequest|WebSocket|setTimeout)\b/.test(src));
 eq("derived actual156",155+d.observation.data.admitted_candidates.length,156);eq("derived current1071",1069+d.observation.data.source_dispositions.filter(x=>x.consumed).length,1071);eq("new exact original object byte total",d.observation.data.admitted_candidates.reduce((n,x)=>n+x.object.bytes,0),195392);
 eq("exact actual disposition",d.observation.data.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"]);
 eq("exact five public types",d.observation.data.admitted_full_types,5);eq("exact five ordered audits",d.observation.data.admitted_ordered_audits,5);
 eq("uninvoked consumer remains fresh",d.observation.data.source_dispositions[2].consumed,false);
 return{schema:"P196_FINITE196_NATIVE20_ROOT_ADOPTER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.matched),actual_adopter_invocations:0};
}
