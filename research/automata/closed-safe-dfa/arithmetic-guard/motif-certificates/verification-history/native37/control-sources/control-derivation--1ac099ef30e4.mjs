function deriveNative37Controls(d,H){
 const must=(v,m)=>{if(!v)throw Error(m)},eq=(a,b)=>H.equal(a,b);
 for(const[k,w]of Object.entries(d))if(w&&typeof w==="object"&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole input "+k);
 const old=d.original_manifest36.data,z=d.zero36.data,rb=d.zero36_readback.data;
 must(eq(z.controller,d.original_controller36.pin)&&eq(z.manifest,d.original_manifest36.pin)&&eq(z.workflow,d.original_workflow36.pin),"Exact failed Native36 controls");
 must(z.status==="ROOT_CLOSED_ORIGINAL_INPUT_VALIDATION_FAILURE_ZERO_SOURCE_ENTRY"&&eq(z.findings,[]),"Root zero-entry closure");
 must(eq(z.original_failure,d.failure36.pin)&&eq(z.original_result,d.result36.pin)&&eq(z.original_inventory,d.inventory36.pin)&&eq(z.member_readback,d.member_readback36.pin),"Whole actual original36 evidence");
 must(eq(z.unchanged_authority,{providers:d.actual195.pin,current:d.current1130.pin,ratification:d.ratification34.pin}),"Actual195 authority unchanged");
 must(z.counts.selected_sources===9&&z.counts.proven_unentered_sources===9&&Object.entries(z.counts).filter(([k])=>!["selected_sources","proven_unentered_sources"].includes(k)).every(([,v])=>v===0),"Exact zero source/type/provider/runtime entries");
 must(eq(old.counts,{copied_providers:195,copied_object_bytes:105690600,new_sources:9,source_bytes:173535,drivers:9,driver_bytes:17402,public_types:28,ordered_audits:28}),"Same frozen nine/28 cohort");
 must(eq(z.source_dispositions,old.build_order.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.public_type_audit.source,status:"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE",consumed:false}))),"All nine exact untouched source and type identities");
 must(z.source_dispositions.every(t=>!d.current1130.data.excluded_source_ids.includes(t.source.git_blob)),"No selected source consumed");
 must(eq(d.observer_source34.pin,d.observer_entry34.data.source)&&eq(d.observer_source34.pin,d.adoption34.data.observer)&&eq(d.observer_source34.pin,d.ratification34.data.observer.source),"Actual observer SOURCE identity");
 must(eq(old.baseline.native34_observer,d.adoption34.data.observer_result),"Measured old manifest RESULT role defect");
 must(rb.schema==="P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1"&&rb.status==="ALL_PATHS_MATCH"&&rb.commit===d.zero36_checkpoint&&rb.paths===125&&rb.mismatches===0&&rb.checks.every(x=>x.matched===true),"Exact complete physical CP762");
 const m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE37_MANIFEST_V1";
 m.checkpoint_root="research/checkpoints/494839-finite196-native37";
 m.workflow_path=".github/workflows/research-494839-finite196-native37-once.yml";
 m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.native34_observer=d.observer_source34.pin;
 Object.assign(m.baseline,{
  native36_zero_entry_closure:d.zero36.pin,native36_zero_entry_failure:d.failure36.pin,
  native36_zero_entry_result:d.result36.pin,native36_zero_entry_inventory:d.inventory36.pin,
  native36_zero_entry_member_readback:d.member_readback36.pin,native36_zero_entry_original_log_receipt:d.log_receipt36.pin,
  native36_original_manifest:d.original_manifest36.pin,
  native36_zero_entry_checkpoint:d.zero36_checkpoint,native36_zero_entry_checkpoint_readback:d.zero36_readback.pin
 });
 m.native36_zero_entry_history={closure:d.zero36.pin,history:z,new_adoption_created:false,normal_observer_invoked:false,old_original_route:"CLOSED_NO_REENTRY"};
 m.validation_data_preflight={
  required:true,scope:"Complete exact validate_inputs function and all historical/current require predicates",
  engine:"CPython with full pinned immutable offline document cache",
  required_cases:["Exact original Native36 failure","Exact source/result-binding repair","Complete final Native37 validation"],
  before_native_activation:true,subject_compilation:false,provider_restore:false,
  Root_owned_execution_and_release:true,JavaScript_static_checks_are_not_Python_predicate_evaluation:true
 };
 m.qualification+=" Native36 failed its exact current34 observation predicate because baseline.native34_observer named the result instead of the source; controller validation ended before any provider restore, runtime, source or type processing. Its complete three original files and Root zero-entry closure remain separate, with no observer, adopter or new adoption. Native37 retains the same nine source/driver/API/peer tuples and actual195/current1130 authority. The only measured authority correction selects the exact observer source; the observation result remains separately bound. Root must preserve a real complete Python validation result for original failure, minimal repair and the exact final controller before any new native activation.";
 const manifestText=JSON.stringify(m,null,2)+"\n",manifestPin=H.textPin(manifestText);
 const j=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 const physicalPaths={};
 for(const[k,w]of [["native36_zero_entry_closure",d.zero36],["native36_zero_entry_failure",d.failure36],["native36_zero_entry_result",d.result36],["native36_zero_entry_inventory",d.inventory36],["native36_zero_entry_member_readback",d.member_readback36]]){
  const rows=rb.checks.filter(r=>r.sha===w.pin.git_blob&&r.matched===true);
  must(rows.length===1,"One physical history path "+k);physicalPaths[k]=rows[0].path;
 }
 const block=[
 '    zero36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_closure"]))',
 '    failure36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_failure"]))',
 '    result36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_result"]))',
 '    inventory36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_inventory"]))',
 '    member_readback36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_member_readback"]))',
 '    manifest36 = json.loads(get_blob(m["baseline"]["native36_original_manifest"]))',
 '    log_receipt36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_original_log_receipt"]))',
 '    checkpoint_readback36 = json.loads(get_blob(m["baseline"]["native36_zero_entry_checkpoint_readback"]))',
 '    require(zero36 == '+j(z)+',',
 '        "Whole exact Root-closed Native36 validation failure; no inferred source or type entry")',
 '    require(failure36 == '+j(d.failure36.data)+' and',
 '        failure36["error_type"] == "RuntimeError" and',
 '        failure36["message"] == "Exact one completed valid current observation; genuine whole current-byte candidate partition" and',
 '        failure36["consumed_markers"] == [] and failure36["automatic_retry_allowed"] is False,',
 '        "Measured source-versus-result binding failure remains literal")',
 '    require(result36 == '+j(d.result36.data)+' and inventory36 == '+j(d.inventory36.data)+' and',
 '        result36["inventory"] == m["baseline"]["native36_zero_entry_inventory"] and',
 '        result36["raw_tree"] == inventory36["raw_tree"] == zero36["raw_tree"] and',
 '        result36["members"] == inventory36["file_count"] == inventory36["unique_blob_count"] == 3 and',
 '        inventory36["files"] == zero36["original_members"] and inventory36["total_bytes"] == 5947,',
 '        "Exact three original Native36 files; no invented batch/source/type evidence")',
 '    require(member_readback36 == '+j(d.member_readback36.data)+' and',
 '        member_readback36["members"] == inventory36["files"] and',
 '        member_readback36["result"] == m["baseline"]["native36_zero_entry_result"] and',
 '        member_readback36["inventory"] == m["baseline"]["native36_zero_entry_inventory"] and',
 '        member_readback36["findings"] == [] and all(row["pass"] is True for row in member_readback36["checks"]),',
 '        "Whole original36 bytes remain read/hash-qualified independently of source qualification")',
 '    for original_member36 in inventory36["files"]:',
 '        get_blob(original_member36["pin"])',
 '    require(manifest36["build_order"] == m["build_order"] and',
 '        manifest36["public_type_audits_by_module"] == m["public_type_audits_by_module"] and',
 '        manifest36["counts"] == m["counts"] and manifest36["limits"] == m["limits"] and',
 '        manifest36["runtime"] == m["runtime"] and manifest36["current_consumption"] == m["current_consumption"] and',
 '        zero36["unchanged_authority"] == {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],"ratification":m["baseline"]["native34_ratification"]} and',
 '        zero36["source_dispositions"] == [{"index":t["index"],"module":t["module"],"source":t["source"],"driver":t["public_type_audit"]["source"],"status":"NO_SOURCE_ENTRY_INPUT_VALIDATION_FAILURE","consumed":False} for t in m["build_order"]] and',
 '        all(row["source"]["git_blob"] not in m["current_consumption"]["excluded_source_ids"] for row in zero36["source_dispositions"]) and',
 '        m["native36_zero_entry_history"] == {"closure":m["baseline"]["native36_zero_entry_closure"],"history":zero36,"new_adoption_created":False,"normal_observer_invoked":False,"old_original_route":"CLOSED_NO_REENTRY"},',
 '        "Same nine untouched mathematical source/type packets and literal actual195 authority")',
 '    require(log_receipt36 == '+j(d.log_receipt36.data)+' and',
 '        log_receipt36["actual_requests"] == log_receipt36["complete_results"] == 1 and',
 '        log_receipt36["original_log"] == zero36["original_log"] and',
 '        zero36["execution"]["observer_invocations"] == zero36["execution"]["adopter_invocations"] == 0,',
 '        "Original36 log acquired once; no old observer/adopter or normal-source replay")',
 '    require(checkpoint_readback36["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and',
 '        checkpoint_readback36["status"] == "ALL_PATHS_MATCH" and',
 '        checkpoint_readback36["commit"] == m["baseline"]["native36_zero_entry_checkpoint"] and',
 '        checkpoint_readback36["paths"] == 125 and checkpoint_readback36["mismatches"] == 0 and',
 '        all(row["matched"] is True for row in checkpoint_readback36["checks"]),',
 '        "Complete physical CP762 original36 failure history")',
 '    physical_history_paths36 = '+j(physicalPaths),
 '    for history_key36, history_path36 in physical_history_paths36.items():',
 '        require(any(row["path"] == history_path36 and row["sha"] == m["baseline"][history_key36]["git_blob"] and row["matched"] is True for row in checkpoint_readback36["checks"]),',
 '            "Exact physical Native36 zero-entry history " + history_key36)',
 '',
 ].join("\n")+"\n";
 const make=(old,mutate,schema)=>{let s=old;const edits=[];
  const one=(before,after,label)=>{const at=s.indexOf(before);must(at>=0&&s.indexOf(before,at+before.length)<0,"Unique "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);};
  const all=(before,after,label)=>{let cursor=0,count=0;for(;;){const at=s.indexOf(before,cursor);if(at<0)break;if(/\d/.test(s[at+before.length]||"")){cursor=at+before.length;continue;}edits.push({label:label+" #"+(++count),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cursor=at+after.length;}must(count>0,"Present "+label);};
  mutate({one,all,get:()=>s});let forward=old,reverse=s;
  for(const e of edits){must(forward.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Forward region");forward=forward.slice(0,e.at_utf16)+e.after+forward.slice(e.at_utf16+e.before.length);}
  for(const e of [...edits].reverse()){must(reverse.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Inverse region");reverse=reverse.slice(0,e.at_utf16)+e.before+reverse.slice(e.at_utf16+e.after.length);}
  must(forward===s&&reverse===old,"Whole exact inverse");
  return{source:s,inverse:{schema,before:H.textPin(old),after:H.textPin(s),before_utf8:old,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true}};
 };
 const controller=make(d.original_controller36.raw,e=>{
  e.all("native36","native37","fresh route without numeric protocol replacement");
  e.all("NATIVE36","NATIVE37","fresh current schema");
  e.one("MANIFEST_PIN="+JSON.stringify(d.original_manifest36.pin),"MANIFEST_PIN="+JSON.stringify(manifestPin),"exact corrected manifest binding");
  e.one('    available = {p["module"] for p in providers}',block+'    available = {p["module"] for p in providers}',"complete separate zero-entry36 history before source intake");
 },"P196_NATIVE37_CONTROLLER_WHOLE_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.original_workflow36.raw,e=>{
  e.all("native36","native37","fresh first-run workflow route");
  e.all("NATIVE36","NATIVE37","fresh syntax-only marker");
  e.one(JSON.stringify(d.original_controller36.pin),JSON.stringify(cp),"exact complete controller pin");
 },"P196_NATIVE37_WORKFLOW_WHOLE_INVERSE_V1");
 const publisher=make(d.original_publisher36.raw,e=>{
  e.all("Native36","Native37","fresh publisher function");
  e.all("native36","native37","fresh publisher stores/paths");
  e.all("NATIVE36","NATIVE37","fresh activation schema");
 },"P196_NATIVE37_PUBLISHER_WHOLE_INVERSE_V1");
 const manifestInverse={schema:"P196_NATIVE37_MANIFEST_WHOLE_INVERSE_V1",before:d.original_manifest36.pin,after:manifestPin,before_utf8:d.original_manifest36.raw,after_utf8:manifestText,ordered_edits:[{label:"Fresh route plus one measured source/result field correction and separate complete zero36 history; exact nine subjects unchanged",at_utf16:0,before:d.original_manifest36.raw,after:manifestText}],forward_exact:true,inverse_exact:true};
 const unchanged=["build_order","public_type_audits_by_module","counts","limits","runtime","current_consumption","current_parent_qualification"];
 must(unchanged.every(k=>eq(old[k],m[k])),"Every mathematical/source/runtime/budget/current array literal");
 must((d.original_controller36.raw.match(/native311-runtime-/g)||[]).length===(controller.source.match(/native311-runtime-/g)||[]).length,"Numeric runtime protocol unchanged");
 return {manifest:m,manifestText,controller,workflow,publisher,manifestInverse,zeroEntryBlock:block,physicalPaths,
  counts:m.counts,unchanged_manifest_fields:unchanged,
  derivation:{schema:"P196_NATIVE37_CONTROL_DERIVATION_V1",status:"UNENTERED_PENDING_ROOT_REAL_FULL_PYTHON_VALIDATION",
  prior_controller:d.original_controller36.pin,prior_manifest:d.original_manifest36.pin,zero36:d.zero36.pin,zero36_checkpoint:d.zero36_checkpoint,zero36_readback:d.zero36_readback.pin,
  manifest:manifestPin,controller:cp,workflow:H.textPin(workflow.source),publisher:H.textPin(publisher.source),zero_entry_block:H.textPin(block),
  execution:{actual_Python_evaluations:0,publisher_invocations:0,source_type_provider_runtime_invocations:0,original_endpoint_requests:0,observer_adopter_invocations:0}}};
}