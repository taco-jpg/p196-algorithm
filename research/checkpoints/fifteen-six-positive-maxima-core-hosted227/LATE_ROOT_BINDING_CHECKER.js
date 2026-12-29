function verify227LateRootBindings(files,baseline,priorFiles,H) {
 const checks=[],small=x=>{const s=JSON.stringify(x);return s&&s.length>1200?{whole_value:H.fingerprint(s)}:x;};
 function ck(label,a,b){const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass,actual:small(a),expected:small(b)});if(!pass)throw Object.assign(Error(label),{checks});}
 const obj=p=>JSON.parse(files[p]),input=obj("INPUT_BINDINGS.json"),template=obj("ACTIVATION.TEMPLATE.json"),late=obj("LATE_ROOT_ACCOUNTING_AND_SOURCE_PUBLICATION.json"),history=obj("PRESERVED_HISTORY.json");
 const make=new Function(files["METADATA_INVERSE_REFERENCE.js"]+";return makeMetadataInverse;")();
 const delta=obj("EXACT_CONTROLLER_DELTA.json");
 for(const path of ["ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","PRESERVED_HISTORY.json"]){
  const record=delta.metadata.find(x=>x.after_path===path);
  ck("metadata current full inverse "+path,make(baseline[path],files[path],H.fingerprint),Object.fromEntries(Object.entries(record).filter(([k])=>!["before_path","after_path"].includes(k))));
 }
 for(const key of ["activation_template","preserved_history","preparation_accounting","late_Root_observation"])ck("whole current INPUT pin "+key,H.fingerprint(files[input.pin_paths[key]]),input.pins[key]);
 ck("known lower latest preparation observation",input.accounting.latest_observed_known_lower_bound,"5553.3050077439926");
 for(const record of obj("EXACT_LATE_ROOT_BINDING_DELTA.json").documents)ck("late Root exact inverse "+record.path,make(priorFiles[record.path],files[record.path],H.fingerprint),Object.fromEntries(Object.entries(record).filter(([k])=>k!=="path")));
 ck("latest exact total remains null",late.exact_total_seconds,null);ck("latest permanent70705 unknown",late.unknown_remainder,"UNQUANTIFIED");
 ck("frozen earlier5473 retained",input.accounting.previous_frozen_observation,"5473.0021431139926");
 ck("actual225/226 unique reported charges",late.actual_admissions.map(x=>[x.scope,x.wrapper_seconds,x.already_counted_once]),[[225,"25.799398720",true],[226,"18.644550882",true]]);
 ck("no reconstructed223 charge",late.no_inferred_component_cost_from_aggregate_difference,true);
 ck("earlier223 is historical",input.accounting.pending223.historical_only,true);
 ck("late no-native-pending report",late.Root_reports_no_native_pending,true);
 ck("fresh current task remains null",template.task,null);
 ck("fresh operative known lower remains null",template.prior_accounting.all_column50_known_lower_bound_seconds,null);
 ck("current template latest aggregate",template.latest_root_accounting_observation.known_lower_bound_seconds,"5553.3050077439926");
 ck("current history latest aggregate",history.latest_observation.known_lower_bound_seconds,"5553.3050077439926");
 ck("root227 exact current source publication",late.source227_publication.commit,"b6bb7973a0caa0bff655a82d2e92266d5d3367de");
 ck("unchanged genuine227 main in publication",late.source227_publication.main,H.fingerprint(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1);
 ck("template publication join",template.reused_genuine_source_peer.publication,late.source227_publication);
 ck("input publication join",input.reused_source_peer.publication,late.source227_publication);
 ck("latest history retains old event prefix",history.events.slice(0,JSON.parse(priorFiles["PRESERVED_HISTORY.json"]).events.length),JSON.parse(priorFiles["PRESERVED_HISTORY.json"]).events);
 ck("code/query/provider delta absent",late.runner_or_workflow_changes===0&&late.selected_provider_or_target_changes===0,true);
 return {schema:"p196-native227-late-Root-current-binding-comparisons-v1",checks,count:checks.length,failed:checks.filter(x=>!x.pass),native:0,old_suite:0,source_proof_suite:0};
}