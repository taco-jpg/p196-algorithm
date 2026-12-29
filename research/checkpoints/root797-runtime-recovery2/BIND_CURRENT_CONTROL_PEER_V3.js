function bindReviewedControlPeer(scope,peer,peerRaw){
const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),cf=load("root"+scope+"_controller_files"),i=JSON.parse(cf["INPUT_BINDINGS.json"]),checks=load("root"+scope+"_root_custody_binding_checks").slice(),memo=new Map();
const fp=s=>{if(!memo.has(s))memo.set(s,H.fingerprint(s));return memo.get(s);},eq=(a,b)=>H.canon(a)===H.canon(b),ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail?{detail}:{})});store("root"+scope+"_current_peer_binding_checks",checks);if(!pass)throw Error(scope+": "+name);};
for(const [name,p]of Object.entries(i.pins)){const path=i.pin_paths[name];ck("complete current input binding "+name,typeof cf[path]==="string"&&["bytes","sha256","git_blob_sha1"].every(k=>fp(cf[path])[k]===p[k]),path);}
const t=eval("("+load("root516_python_data_literal_parser_code")+")")(cf["HOSTED_RUNNER.py"].match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1]);
ck("sole current target",t.length===1);
for(const [field,source]of [["approved_runner","HOSTED_RUNNER.py"],["approved_workflow","HOSTED_WORKFLOW.yml.txt"],["approved_inputs","INPUT_BINDINGS.json"],["approved_activation_template","ACTIVATION.TEMPLATE.json"]])ck("genuine peer binds "+field,["bytes","sha256","git_blob_sha1"].every(k=>fp(cf[source])[k]===(peer[field]||peer[field.replace(/^approved_/,"")])[k]));
ck("peer binds current complete descriptor",peer.candidate_descriptor.git_blob_sha1===load("root"+scope+"_control_descriptor_pin").git_blob_sha1);
if(peer.schema==="p196-238repair02-genuine-current-control-review-v1"){
ck("peer has no unresolved findings",scope==="238r2"&&peer.status==="PASS_CURRENT_CONTROLS_DISABLED_FRESH_ROOT_AUTHORITY_REQUIRED"&&peer.current_failed===0&&peer.current_comparisons===331&&peer.current_assessments===16&&peer.candidate_corrections_requested===0&&peer.native_admission===false&&peer.activation_requirements.Root_only===true&&peer.activation_requirements.actor.owner==="bowen"&&peer.activation_requirements.actor.agentNumber===797&&["fresh_task","fresh_fence","fresh_expiry","fresh_activation","latest_operative_ledger"].every(k=>peer.activation_requirements[k]===null)&&peer.activation_requirements.required_peer_alias===load("root"+scope+"_control_descriptor").proposed_root+"/CURRENT_CONTROL_REVIEW.json"&&peer.activation_requirements.alias_must_equal_this_main_body===true);
}else{
ck("peer has no unresolved findings",peer.findings ? (peer.findings.unresolved.length===0&&peer.current_control_approval===true&&peer.current_source_admitted===false) : ((peer.status==="PASS_CURRENT_CONTROLS_DISABLED_FRESH_ROOT_AUTHORITY_REQUIRED"&&peer.failed===0&&peer.candidate_corrections===0&&peer.activation_requirements.activation_authorized_by_this_review===false)||(peer.status==="PASS_CURRENT_CONTROLS_FRESH_ROOT_ACTIVATION_REQUIRED"&&peer.current_failed===0&&peer.current_passed===peer.current_comparisons&&peer.candidate_corrections===0&&peer.authority.owner==="bowen"&&peer.authority.agentNumber===797&&["task","fence","expiry","grant","activation","operative_ledger"].every(k=>peer.authority[k]===null)&&peer.authority.root_publication_and_actual_activation_required===true)));
}
const a=JSON.parse(cf["ACTIVATION.TEMPLATE.json"]),m=JSON.parse(cf["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
ck("native target order exact",eq(a.target_order,[t[0].module])&&eq(m.target_order,[t[0].module])&&a.maximum_new_targets===1);
ck("complete36 provider closure",m.complete===true&&m.unresolved.length===0&&m.objects.length===36);
ck("same full manifest activation pin",eq(a.closed_manifest_pin,[fp(cf["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(cf["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
ck("fresh disabled authority",a.enabled===false&&a.task===null&&a.activation_id===null&&a.current_control_review_pin===null);
ck("current full2 literal and4plus4 query gates",t[0].source_queries.length===4&&t[0].audit_queries.length===4&&t[0].literal_declarations===2);
ck("permanent unknown",a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&a.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
store("root"+scope+"_root_custody_binding_checks",checks);store("root"+scope+"_current_control_review_raw",peerRaw);
return{scope,checks:checks.length,module:t[0].module,peer:fp(peerRaw)};
}
