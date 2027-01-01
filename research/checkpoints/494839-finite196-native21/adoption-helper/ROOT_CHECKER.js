function checkNative21Adopter(d,H){
 const checks=[],findings=[];const eq=(label,a,b)=>{const ok=H.equal(a,b);checks.push({label,matched:ok});if(!ok)findings.push(label);};
 const b=d.bindings.data,p=d.plan.data,a=d.priorAdoption.data,s=d.source.raw,old=d.oldSource.raw,w=d.inverse.data;
 for(const[k,q]of Object.entries(d.documents))eq("Whole immutable bytes "+k,H.textPin(q.raw),q.pin);
 eq("Whole original source",w.before_utf8,old);eq("Whole derived source",w.after_utf8,s);eq("Original source pin",w.before,d.oldSource.pin);eq("Derived source pin",w.after,d.source.pin);
 let f=old;for(const e of w.ordered_edits){eq("Forward span "+checks.length,f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq("Complete forward reconstruction",f,s);
 let r=s;for(const e of [...w.ordered_edits].reverse()){eq("Inverse span "+checks.length,r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq("Complete reverse reconstruction",r,old);
 const part=(x,start,end)=>{const i=x.indexOf(start),j=x.indexOf(end,i);if(i<0||j<i)throw Error("missing exact region");return x.slice(i,j);};
 eq("Literal hash and UTF8 helpers",old.slice(0,old.indexOf("const NATIVE20_ADOPTION_BINDINGS")),s.slice(0,s.indexOf("const NATIVE21_ADOPTION_BINDINGS")));
 eq("Literal complete admission and axiom gate",part(s,"  const candidates=obs.admitted_candidates;","  const totalProviders="),part(old,"  const candidates=obs.admitted_candidates;","  const totalProviders="));
 eq("Literal selected evidence preservation",part(s,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"),part(old,"  const selectedEvidence=targets.map","  const origin=copy(B.origin);"));
 const partition=part(s,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;").replace("obs.restored_providers,156","obs.restored_providers,155").replace("obs.restored_providers===156","obs.restored_providers===155");
 eq("Literal complete and partial disposition gate",partition,part(old,"  const targets=plan.targets,states=obs.source_dispositions;","  const candidates=obs.admitted_candidates;"));
 eq("Exact bindings embedded",s.includes("const NATIVE21_ADOPTION_BINDINGS="+JSON.stringify(b)+";"),true);
 eq("Plan binding",b.plan,d.plan.pin);eq("Observer binding",b.observer,d.observer.pin);eq("Observer schema binding",b.observer_schema,d.observerSchema.pin);if(d.observerPeer){
 eq("Root observer peer binding",b.observer_peer,d.observerPeer.pin);
 for(const[k,q]of [["source",d.observer],["plan",d.plan],["schema",d.observerSchema]])eq("Root reviewed "+k,d.observerPeer.data.subject[k],q.pin);
 eq("Root observer peer findings",d.observerPeer.data.findings,[]);
 }else{eq("Pending peer only in preparation",d.mode,"PREPARATION");eq("Pending exact Root observer peer",b.observer_peer,null);}

 eq("Prior provider binding",b.prior_providers,d.providers.pin);eq("Prior consumption binding",b.prior_consumption,d.current.pin);eq("Prior adoption binding",b.prior_adoption,d.priorAdoption.pin);
 eq("Prior schemas",b.parent_schemas,{providers:d.providers.data.schema,current:d.current.data.schema,adoption:a.schema});
 eq("Exact prior count",[d.providers.data.providers.length,d.providers.data.counts.providers,d.providers.data.counts.total_object_bytes],[156,156,82999824]);
 eq("Exact prior consumption",[d.current.data.count,d.current.data.excluded_source_ids.length,new Set(d.current.data.excluded_source_ids).size],[1071,1071,1071]);
 eq("Exact prior table parent",d.providers.data.retained_actual155,p.baseline.actual155);eq("Exact prior adoption parent",a.prior_actual155,d.providers.data.retained_actual155);
 eq("Exact prior table authority",d.providers.data.adoption,d.priorAdoption.pin);eq("Exact prior ledger authority",d.providers.data.current1071,d.current.pin);
 eq("Immediate Native20 observer1 accounting",b.prior_native20_observer_execution,a.observer_execution);eq("Immediate Native20 ratification",b.prior_native20_ratification,p.prior_actual_authority.ratification);
 eq("Retained Native17 accounting",b.prior_native17_observer_execution,a.prior_native17_observer_execution);eq("Retained Native17 ratification",b.prior_native17_ratification,a.prior_native17_ratification);
 eq("Retained Native18 accounting",b.prior_native18_observer_execution,a.prior_native18_observer_execution);eq("Retained Native18 ratification",b.prior_native18_ratification,a.prior_native18_ratification);
 eq("Retained Native19 accounting",b.prior_native19_observer_execution,a.prior_native19_observer_execution);eq("Retained Native19 ratification",b.prior_native19_ratification,a.prior_native19_ratification);
 eq("Native20 exact prior partition counts",[a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[1,2,1,1]);
 eq("Native20 rejected old AllFrames",[a.rejected_sources[0].source.git_blob,a.rejected_sources[0].consumed,a.rejected_sources[0].admitted],["9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c",true,false]);
 eq("Native20 explicit uninvoked consumer",[a.uninvoked[0].source.git_blob,a.uninvoked[0].status,a.uninvoked[0].consumed],["c2d52d804dfb04275751cd47db49d3fdba660985","EXPLICIT_UNINVOKED",false]);
 for(const k of ["unresolved_sources","no_source_entry"])eq("Native20 historical empty scope "+k,a[k],[]);
 eq("Actual one-uninvoked historical index retained",/priorAdoption\.uninvoked\s*\[0\]/.test(s),true);
 eq("Retained Native16 observer2 accounting",b.prior_native16_observer_execution,a.prior_native16_observer_execution);eq("Retained Native16 history",b.prior_native16_observer_history.error_history,a.prior_native16_observer_error_history);eq("Retained Native16 ratification",b.prior_native16_observer_history.ratification,a.prior_native16_ratification);
 eq("Held BaseSafety separate admission",b.prior_held_base_safety_adoption,p.held_base_safety_actual_authority.adoption);eq("Held zero new consumption",p.held_base_safety_actual_authority.source_consumption_delta,0);eq("Native11 zero-entry history",b.historical_native11_pre_entry,p.historical_native11_pre_entry);
 eq("Fixed five-source counts",b.expected_counts,p.counts);eq("Fixed original identity",b.origin,{run_id:p.expected_run.id,job_id:p.expected_run.job_id,head:p.expected_run.head,stage:p.expected_run.stage,attempt:1,run_number:1});
 eq("First156 output invariant",s.includes('exact(providers.slice(0,156),prior.providers,"first156 complete rows remain literal");'),true);
 eq("Actual-source-consumption derived total",s.includes('exact(ids.length,1071+consumed.length,"only actually consumed fresh identities added");'),true);
 eq("Fail-closed actual peer",s.includes('require(pinOK(B.observer_peer),"final Root observer peer is bound");'),true);
 eq("Fail-closed actual evidence",s.includes('for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback"])require(pinOK(B.actual_evidence[k]),"final actual evidence pin "+k);'),true);
 if(d.mode==="PREPARATION"){for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","physical_commit"])eq("Pending actual evidence "+k,b.actual_evidence[k],null);eq("Reported raw tree only",b.actual_evidence.raw_tree,d.reportedRawTree);eq("Actual execution unbound",b.observer_execution,{actual_observer_invocations:null,complete_results:null,original_job_log_requests:null});}
 let parses=false;try{new Function(s);parses=true;}catch{}eq("Syntax only",parses,true);
 return {schema:"P196_FINITE196_NATIVE21_ADOPTION_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"ALL_STATIC_COMPARISONS_PASS",mode:d.mode,comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,syntax_only:true,synthetic_replays:0};
}
function preflightNative21ActualMetadata(d,H){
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
 eq("All current members observed",[o.all_current_members_read,o.current_member_count],[true,inv.file_count]);eq("Physical commit joins",[rb.physical_checkpoint,native.custody.physical_commit],[b.actual_evidence.physical_commit,b.actual_evidence.physical_commit]);eq("Raw tree join",inv.raw_tree,b.actual_evidence.raw_tree);eq("Physical current prefix",rb.physical_prefix,p.checkpoint_root+"/original/raw/");eq("Physical readback join",rb.physical_stage_readback,d.physicalReadback.pin);
 const files=new Map(inv.files.map(x=>[x.path,x.pin]));eq("Unique member paths",files.size,inv.file_count);eq("Unique member blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size,inv.unique_blob_count);eq("Member byte total",inv.files.reduce((n,x)=>n+x.pin.bytes,0),inv.total_bytes);
 for(const x of rb.files){eq("Verified readback pin "+x.path,x.pin,files.get(x.path));eq("Verified readback status "+x.path,x.status,"WHOLE_CURRENT_BYTES_MATCH");}
 eq("Exact selected identity cardinality",[o.selected_sources,o.source_dispositions.length],[p.targets.length,p.targets.length]);
 for(let i=0;i<p.targets.length;i++){const t=p.targets[i],q=o.source_dispositions[i];eq("Selected source identity "+i,[q.index,q.module,q.source],[t.index,t.module,t.source]);eq("Actual marker consumption "+i,q.consumed,files.has("source_"+i+"/SOURCE_CONSUMED.json"));}
 const pass=o.source_dispositions.filter(x=>x.status==="SOURCE_AND_TYPE_PASS_CANDIDATE");eq("Only real PASS candidate indices",o.admitted_candidates.map(x=>x.index),pass.map(x=>x.index));
 for(const c of o.admitted_candidates){const t=p.targets[c.index];eq("Actual candidate complete interface "+c.index,[c.source,c.driver,c.public_type_count,c.ordered_audits],[t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);eq("Actual candidate source object "+c.index,c.object,files.get(c.object_member.path));}
 eq("Derived actual admission totals",[o.admitted_source_count,o.admitted_full_types,o.admitted_ordered_audits],[o.admitted_candidates.length,o.admitted_candidates.reduce((n,c)=>n+c.public_type_count,0),o.admitted_candidates.reduce((n,c)=>n+c.ordered_audits.length,0)]);
 eq("Root actual invocation accounting",b.observer_execution,d.rootExecution);
 return {schema:"P196_FINITE196_NATIVE21_ACTUAL_DOCUMENT_PREFLIGHT_V1",status:findings.length?"METADATA_FINDINGS":"ALL_CURRENT_DOCUMENT_CONSUMER_FIELDS_MATCH",comparisons:checks.length,findings,checks,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0};
}

function rootReviewNative21Adopter(d,H){
 const s=checkNative21Adopter(d,H),m=preflightNative21ActualMetadata(d,H),checks=[...s.checks,...m.checks],eq=(label,a,b)=>checks.push({label:"ROOT "+label,matched:H.equal(a,b)}),ck=(label,a)=>eq(label,!!a,true);
 const v=d.inverse.data,b=d.bindings.data,p=d.plan.data,o=d.observation.data,I=d.interface.data,src=d.source.raw;
 eq("exact closed predecessor",d.oldSource.pin.git_blob,"559fe1043567298cb6c5fa4176efdad3a14c4eb6");
 eq("closed predecessor Root peer",d.closedPriorPeer.git_blob,"e709cfb6a8508d9ba91d027b53c7d4f0d02ac044");
 eq("complete inverse edit count",v.ordered_edits.length,77);
 const names=[["NATIVE20","NATIVE21"],["Native20","Native21"],["native20","native21"]];
 for(let i=1;i<=28;i++)ck("identity-only source edit "+i,names.some(([a,z])=>v.ordered_edits[i].before===a&&v.ordered_edits[i].after===z));
 const renamed={"prior155":"prior156","actual155":"actual156","baseline155":"baseline156","first155":"first156","First155":"First156","Copy155":"Copy156","current1069":"current1071","prior1069":"prior1071","baseline1069":"baseline1071","PRIOR1069":"PRIOR1071"};
 for(let i=29;i<=43;i++)eq("scope-name source edit "+i,v.ordered_edits[i].after,renamed[v.ordered_edits[i].before]);
 const numeric=x=>x.replaceAll("82804432","82999824").replaceAll("1069","1071").replace(/\b155\b/g,"156");
 for(let i=44;i<=56;i++)eq("exact baseline-count source edit "+i,v.ordered_edits[i].after,numeric(v.ordered_edits[i].before));
 const aliases={"retained_actual153":"retained_actual155","prior_actual153":"prior_actual155","plan.baseline.actual153":"plan.baseline.actual155","retained actual153":"retained actual155","prior Native19 complete adoption":"prior Native20 complete adoption","plan.baseline.native19_adoption":"plan.baseline.native20_adoption","plan current Native19 admission":"plan current Native20 admission","prior Native19 retained held admission":"prior Native20 retained held admission","prior Native19 retained Native12 authority":"prior Native20 retained Native12 authority","plan immediate Native19 adoption":"plan immediate Native20 adoption"};
 for(const i of [...Array.from({length:11},(_,k)=>57+k),69])eq("exact predecessor source edit "+i,v.ordered_edits[i].after,aliases[v.ordered_edits[i].before]);
 eq("older Native19 execution retained",v.ordered_edits[68].after,'exact(priorAdoption.prior_native19_observer_execution,B.prior_native19_observer_execution,');
 eq("immediate Native20 ratification",v.ordered_edits[70].after,v.ordered_edits[70].before.replaceAll("Native19","Native20").replaceAll("native19","native20"));
 const history=v.ordered_edits[71].after;
 for(const x of ['[1,2,1,1]','["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"]','"6ce5a9e58079675f8c4295de0aa7123c8ea02588"','"9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c"','"c2d52d804dfb04275751cd47db49d3fdba660985"','[true,false]','["EXPLICIT_UNINVOKED",false]','["unresolved_sources","no_source_entry"]'])ck("actual previous partition retained "+x,history.includes(x));
 eq("add immediate history without deleting old",v.ordered_edits[72].after,'    prior_native20_observer_execution:copy(B.prior_native20_observer_execution),\n    prior_native20_ratification:B.prior_native20_ratification,\n'+v.ordered_edits[72].before);
 eq("actual readback schema bound",v.ordered_edits[73].after,d.readback.data.schema);
 eq("actual readback status bound",v.ordered_edits[74].after,d.readback.data.status);
 eq("actual physical prefix bound",v.ordered_edits[75].after,'plan.checkpoint_root+"/original/raw/"');
 eq("actual physical prefix exact",d.readback.data.physical_prefix,p.checkpoint_root+"/original/raw/");
 eq("final immutable binding",v.ordered_edits[76].after,"const NATIVE21_ADOPTION_BINDINGS="+JSON.stringify(b)+";");
 eq("interface exact source",I.subject.source,d.source.pin);eq("interface exact bindings",I.subject.bindings,d.bindings.pin);eq("interface exact inverse",I.exact_derivation.whole_inverse,d.inverse.pin);
 eq("interface exact evidence",I.actual_evidence,b.actual_evidence);eq("interface actual invocation accounting",I.current_native21_execution,b.observer_execution);
 eq("whole observed partition",I.observed_partition.source_dispositions,o.source_dispositions);
 eq("exact admission indices",o.admitted_candidates.map(x=>x.index),[2,3,4]);
 eq("exact consumed indices",o.source_dispositions.filter(x=>x.consumed).map(x=>x.index),[0,2,3,4]);
 eq("exact explicit uninvoked",o.source_dispositions[1].status,"EXPLICIT_UNINVOKED");eq("uninvoked source remains unconsumed",o.source_dispositions[1].consumed,false);
 eq("seven complete public types",o.admitted_full_types,7);eq("seven ordered audits",o.admitted_ordered_audits,7);
 eq("derived provider count",156+o.admitted_candidates.length,159);eq("derived consumed count",1071+o.source_dispositions.filter(x=>x.consumed).length,1075);
 eq("exact new source objects",o.admitted_candidates.reduce((n,x)=>n+x.object.bytes,0),752584);
 eq("exact total object bytes",82999824+o.admitted_candidates.reduce((n,x)=>n+x.object.bytes,0),83752408);
 const ins={plan:d.plan,prior_providers:d.providers,prior_consumption:d.current,prior_adoption:d.priorAdoption,observation:d.observation,observer_input:d.observerInput,member_readback:d.readback};
 eq("exact8 immutable input names",Object.keys(I.input.documents).sort(),[...Object.keys(ins),"prior_observer_error_history"].sort());
 for(const[k,w]of Object.entries(ins))eq("exact whole input "+k,I.input.documents[k],w.pin);
 eq("retained Native16 error input",I.input.documents.prior_observer_error_history,b.prior_native16_observer_history.error_history);
 ck("source remains pure",!/\b(?:fetch|import|process|tools|eval)\s*\(|\b(?:globalThis|XMLHttpRequest|WebSocket|setTimeout)\b/.test(src));
 return{schema:"P196_FINITE196_NATIVE21_ROOT_ADOPTER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.matched),actual_adopter_invocations:0};
}