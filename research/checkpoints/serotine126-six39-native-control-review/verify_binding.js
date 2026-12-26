function reviewSix39Binding(data,H) {
 const checks=[];
 const normalize=x=>Array.isArray(x)?x.map(normalize):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
 const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(text,p,label)=>{const x=H.pin(text);ck(label+".bytes",x.bytes===p.bytes);ck(label+".sha256",x.sha256===p.sha256);ck(label+".git",x.git_blob_sha1===(p.git_blob??p.git_blob_sha1));};
 const forward=(text,ps)=>{for(const p of ps){const o=p.offset_utf16;if(text.slice(o,o+p.before.length)!==p.before)throw Error("bad delta at "+o);text=text.slice(0,o)+p.after+text.slice(o+p.before.length);}return text;};
 const inverse=(text,ps)=>forward(text,[...ps].reverse().map(p=>({...p,before:p.after,after:p.before})));
 for(const [name,delta] of Object.entries(data.metadataDelta.changed)){
  const before=data.before[name],after=data.after[name];pin(before,delta.baseline,"before."+name);pin(after,delta.result,"after."+name);
  ck("forward."+name,forward(before,delta.patches)===after);ck("inverse."+name,inverse(after,delta.patches)===before);
 }
 ck("scope.onlyTwoReadinessChanges",eq({...data.scope,cuts_custody_ready:false,additional_original_inputs_ready:false},data.oldScope));
 ck("scope.stillUnfrozen",data.scope.status==="UNFROZEN"&&data.scope.source_commit===null&&data.scope.activation_base===null&&data.scope.root_control_review===null&&data.scope.independent_control_review===null);
 ck("scope.custodyNowReady",data.scope.cuts_custody_ready===true&&data.scope.additional_original_inputs_ready===true);
 ck("scope.targetsUnchanged",eq(data.scope.targets,data.oldScope.targets));
 const c=data.controller;
 const receipt=/"modules":self\.accepted,"endpoint_count":(\d+),"explicit_imported_types":(\d+),\s*"strict_compilations":(\d+),"official_same_object_replays":(\d+),"imported_audit_processes":(\d+),\s*"native_processes":(\d+)/.exec(c);
 ck("receipt.corrected",!!receipt&&eq(receipt.slice(1).map(Number),[39,39,6,6,6,18]));
 const changed=Object.keys(data.defs).filter(k=>data.defs[k]!==data.oldDefs[k]);
 ck("functions.onlyExecuteReceiptChanged",eq(changed,["NativeGate.execute"]));
 for(const name of Object.keys(data.defs).filter(k=>k!=="NativeGate.execute"))ck("unchanged."+name,data.defs[name]===data.oldDefs[name]);
 const original=data.oldDefs["NativeGate.execute"],fresh=data.defs["NativeGate.execute"],r=data.delta.controller_changes.aggregate_receipt.exact_delta.patches[0];
 ck("execute.exactReceiptReplacement",original.split(r.before).length===2&&original.replace(r.before,r.after)===fresh);
 ck("execute.exactReceiptInverse",fresh.split(r.after).length===2&&fresh.replace(r.after,r.before)===original);
 ck("allSevenRoleNames",eq(Object.keys(data.contract.roles).sort(),["controller","adapter","continuation_adapter","workflow","project_closure","original_import_bindings","additional_adapter"].sort()));
 for(const [role,p] of Object.entries(data.contract.roles)){
  pin(data.roles[role],p,"role."+role);
  const path=p.path.slice(data.prefix.length+1),entry=data.flat[path];
  ck("tree.role."+role,entry?.sha===p.git_blob&&entry?.size===p.bytes&&entry?.type==="blob");
 }
 const inputMatch=/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/.exec(c);
 if(!inputMatch)throw Error("missing input map");
 const inputPins=JSON.parse(inputMatch[1]);
 for(const name of ["PROJECT_CLOSURE.json","CUTS_INTAKE.json","ADDITIONAL_GIT_BINDINGS.json"]){
  const a=H.pin(data.after[name]);ck("newInputPin."+name,a.sha256===inputPins[name].sha256&&a.bytes===inputPins[name].bytes);
 }
 const slot=data.slot,spec=data.spec,intake=data.intake,place=data.place,chunk=data.chunk;
 ck("descriptor.schema",spec.schema==="p196-r95-original-standalone-module-intake-v1"&&spec.status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED");
 ck("descriptor.fixedExpected",eq(spec.expected,slot.expected)&&eq(spec.expected,data.fixedCase.expected));
 ck("descriptor.fixedObject",spec.object.bytes===slot.object_expected.bytes&&spec.object.sha256===slot.object_expected.sha256&&eq(slot.object_expected,data.fixedCase.object));
 ck("descriptor.partialCohort",spec.original_cohort_status==="FAILED"&&spec.cohort_receipt===null&&spec.partial_cohort_evidence.full_cohort_acceptance===null);
 ck("descriptor.nullTrace",spec.trace===null&&spec.canonical_replay_key===null&&spec.old_builds===0&&spec.old_replays===0);
 ck("descriptor.archiveExact",eq(spec.archive,slot.archive));
 ck("descriptor.reportExact",eq(spec.intake_review,slot.intake_review));
 ck("descriptor.stageCounts",["stage_receipts","stage_logs","stage_started"].every(k=>spec[k].length===3));
 ck("descriptor.onlyAcceptedBound",eq(spec.partial_cohort_evidence.accepted_modules,[slot.module])&&spec.partial_cohort_evidence.successful_stages===3);
 ck("descriptor.failedForward",spec.partial_cohort_evidence.failed_stage==="02-compile"&&spec.partial_cohort_evidence.failed_module.endsWith(".OuterElevenNineNineNineEighteenPressure")&&spec.partial_cohort_evidence.failed_object===null&&spec.partial_cohort_evidence.failed_replay===null&&spec.partial_cohort_evidence.failed_audit===null);
 ck("descriptor.unattemptedQ9",spec.partial_cohort_evidence.unattempted_module.endsWith(".OuterElevenNineFifthTupleNinePhysical")&&spec.partial_cohort_evidence.unattempted_compile===null&&spec.partial_cohort_evidence.unattempted_object===null);
 ck("archive.storage",spec.archive.storage_schema==="p196-bound385c-chunk-only-storage-v1"&&spec.archive.format==="zip");
 ck("archive.noWholeBlob",spec.archive.path===null&&spec.archive.git_blob===null&&spec.archive.whole_blob_status==="ABSENT");
 ck("archive.exactIdentity",spec.archive.bytes===54774022&&spec.archive.sha256==="46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08"&&spec.archive.commit==="413a9dd1136d30a6715560a3ec14f75df0809bd3");
 ck("archive.acquisitionCount",eq(spec.archive.original_artifact_acquisitions,{prior:0,current:1,total:1}));
 ck("archive.metadataExact",Object.entries(data.fixedCase.original_artifact_metadata).every(([k,v])=>eq(spec.original_artifact_metadata[k],v)));
 ck("intake.schema",intake.schema===data.fixedCase.report_schema&&intake.status===data.fixedCase.report_status);
 ck("intake.noBlocker",intake.checks_failed===0&&eq(intake.blockers,[]));
 ck("intake.acceptedPartition",intake.accepted_module_count===1&&intake.accepted_endpoint_count===2&&intake.original_successful_stages===3&&intake.original_failed_stages===1&&intake.unattempted_module_count===1&&intake.original_cohort_status==="FAILED");
 function contains(x,v){if(eq(x,v))return true;if(Array.isArray(x))return x.some(y=>contains(y,v));if(x&&typeof x==="object")return Object.values(x).some(y=>contains(y,v));return false;}
 for(const [key,value] of Object.entries({module:slot.module,run:slot.expected.run_id,head:slot.expected.source_commit,sourceSHA:slot.expected.source.sha256,objectSHA:slot.object_expected.sha256}))ck("intake.binds."+key,contains(intake,value));
 ck("intake.oneCore",intake.core_validator_invocations===1&&intake.intake_operation_accounting.core_invocations===1&&intake.intake_operation_accounting.storage_invocations===1);
 ck("intake.honestInterruptedCarrierRead",intake.intake_operation_accounting.verified_existing_carrier_reads===27&&intake.intake_operation_accounting.total_recorded_read_intents===28&&intake.intake_operation_accounting.earlier_carrier_request_response_unknown===1);
 ck("intake.noNewNative",intake.new_native_calls===0&&intake.intake_operation_accounting.accepted_proof_replays===0);
 ck("placement.counts",place.entries.length===33&&place.required_file_count===33&&place.original_chunk_files===27&&place.storage_metadata_files===4&&place.intake_report_files===1&&place.descriptor_files===1);
 const grafts=data.grafts.grafts;
 ck("placement.graftCount",grafts.length===33&&data.grafts.graft_count===33);
 ck("placement.exactGraftSet",eq(place.entries.map(e=>e.local_file).sort(),grafts.map(g=>g.path).sort()));
 for(const e of place.entries){
  const g=grafts.find(g=>g.path===e.local_file),t=data.flat[e.local_file];
  ck("graft.origin."+e.local_file,!!g&&g.origin.commit===e.commit&&g.origin.path===e.path&&g.bytes===e.bytes&&g.sha256===e.sha256&&g.git_blob===e.git_blob);
  ck("graft.actualTree."+e.local_file,t?.type==="blob"&&t.sha===e.git_blob&&t.size===e.bytes);
 }
 ck("chunks.count27",chunk.chunk_count===27&&chunk.chunks.length===27&&chunk.chunk_bytes===2097152);
 ck("chunks.original",chunk.original.run_id===51857840855&&chunk.original.conclusion==="failure"&&chunk.original.head_sha===slot.expected.source_commit);
 let offset=0;
 for(let i=0;i<chunk.chunks.length;i++){
  const q=chunk.chunks[i],size=i<26?2097152:248070,local="original_bound385c_chunks/part-"+String(i).padStart(4,"0")+".bin",entry=place.entries.find(e=>e.local_file===local);
  ck("chunk."+i+".contiguous",q.index===i&&q.offset===offset&&q.bytes===size);
  ck("chunk."+i+".placement",!!entry&&q.git_blob===entry.git_blob&&q.sha256===entry.sha256&&q.bytes===entry.bytes);
  offset+=size;
 }
 ck("chunks.exactTotal",offset===54774022&&chunk.bytes===54774022&&chunk.sha256===spec.archive.sha256&&chunk.computed_original_zip_git_blob===spec.archive.computed_git_blob);
 ck("chunkMetadata.onlyComputedWholeBlob",chunk.original_zip_git_blob===null&&chunk.original_zip_path===null&&chunk.original_zip_git_blob_status==="ABSENT"&&chunk.computed_original_zip_git_blob_status==="COMPUTED_ONLY");
 const oldGrafts=data.oldAdditional.grafts,newGrafts=data.additional.grafts;
 ck("additional.oldGraftsPreserved",eq(newGrafts.slice(0,oldGrafts.length),oldGrafts));
 ck("additional.only33Added",newGrafts.length===oldGrafts.length+33);
 for(const t of data.scope.targets){
  for(const role of ["source","audit"]){
   const path=t[role+"_path"].slice(data.prefix.length+1),entry=data.flat[path];
   ck("sourceTree."+t.module+"."+role,entry?.sha===t[role+"_git_blob"]&&entry?.size===t[role+"_bytes"]);
  }
  const p=t.original_source_review,entry=data.flat[p.local_file];
  ck("reviewTree."+t.module,entry?.sha===p.git_blob&&entry?.size===p.bytes);
 }
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
