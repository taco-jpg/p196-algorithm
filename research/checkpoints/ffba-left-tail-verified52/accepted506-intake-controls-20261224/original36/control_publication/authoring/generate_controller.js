function buildCompletion36Runner(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected unique runner replacement: "+a.slice(0,100));return s.replace(a,b);};
 const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing "+k);return s.replace(re,()=>k+" = "+v);};
 const pyj=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 let s=p.baseline;
 s=one(s,'"""Reuse exact488; check29 pending sources and64 endpoints."""','"""Reuse exact501; check'+p.moduleCount+' pending sources and'+p.endpointCount+' endpoints."""');
 s=s.replaceAll("completion35","completion36").replaceAll("Completion35","Completion36").replaceAll("completion34","completion35").replaceAll("Completion34","Completion35");
 for(const[a,b]of[["accepted488","accepted501"],["Reviewed488","Reviewed501"],["exact488","exact501"],["core488","core501"],["CORE488_SHA","CORE501_SHA"],["intake_reuse488.py","intake_reuse501.py"]])s=s.replaceAll(a,b);
 for(const[k,v]of Object.entries({INTAKE_ADAPTER_SHA:p.intakeAdapterSha,INTAKE_REVIEW_SHA:p.intakeReviewSha,SOURCE_REVIEW_SHA:p.sourceReviewSha,MANIFEST_SHA:p.manifestSha,REGISTRY_SHA:p.registrySha,SOURCE_TREE_BINDING_SHA:p.sourceBindingSha,SOURCE_COMMIT:p.sourceCommit,SOURCE_TREE:p.sourceTree,SOURCE_PREFIX:p.sourcePrefix}))s=set(s,k,JSON.stringify(v));
 s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 488,29,64","ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 501,"+p.moduleCount+","+p.endpointCount);
 s=set(s,"ACCEPTED_CONTEXT",pyj(p.acceptedContext));s=set(s,"TARGET_SCOPE",pyj(p.targetScope));s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.targets));
 s=s.replaceAll("b266d0093f25fd899cbbfb24daa60e409aa0c32ab22dc0071f5ece185382bc53",p.originalBindingsSha);
 s=one(s,'s["status"] == "PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"','s["status"] == '+JSON.stringify(p.sourceReviewStatus));
 s=one(s,'r["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"','r["status"] == '+JSON.stringify(p.intakeReviewStatus));
 s=one(s,'target["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"','target["status"] == '+JSON.stringify(p.manifestStatus));
 s=one(s,'b["status"] == "ALL633_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == '+JSON.stringify(p.bindingStatus));
 s=one(s,'b["parents"] == '+JSON.stringify(p.priorSourceParents),'b["parents"] == '+JSON.stringify(p.sourceParents));
 s=one(s,'b["base_tree"] == "d00b4251cf28fadb259fe2f138b8e3ffce14ff87"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
 s=one(s,'len(b["new_registry_roots"]) == 5','len(b["new_registry_roots"]) == '+p.rootCount);
 s=one(s,'len(b["accepted_direct_dependencies"]) == 20','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 s=one(s,'len(b["actual_tree_file_readbacks"]) == 633','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 s=one(s,'b["source_packet_utf8_bytes"] == 8811792','b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 633','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 20','direct == review["accepted_direct_dependencies"] and len(direct) == '+p.directAcceptedCount);
 s=one(s,'"Exact64 registry differs"','"Exact'+p.endpointCount+' registry differs"');
 return s;
}

function buildCompletion36Validator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique validator replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion35","completion36").replaceAll("Completion35","Completion36").replaceAll("completion34","completion35").replaceAll("accepted488","accepted501").replaceAll("core488","core501");
 s=one(s,'len({r["path"] for r in rows})==1574','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==29","len(targets)=="+p.moduleCount);
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==64','sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 s=one(s,'len(core["pairs"])==488','len(core["pairs"])==501');
 s=s.replaceAll("be9b4c5451a2384b93e1c89634f89a3f445c0c05de80f8197f8b501dd23ff8ae",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="'+p.priorParserRelative+'"','PARSER_RELATIVE=="'+p.parserRelative+'"');
 s=s.replaceAll("17852346797",String(p.artifactId)).replaceAll("496036075",String(p.artifactBytes)).replaceAll("7c2ef9d240a5281231fe24d728afd8b1201cf504439ef26fc1255508297ec599",p.artifactSha);
 s=one(s,"len(intake_rows)==932","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c",p.coreSha).replaceAll("b266d0093f25fd899cbbfb24daa60e409aa0c32ab22dc0071f5ece185382bc53",p.originalBindingsSha);
 s=one(s,'"intake_files":932','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":29,"endpoints":64,"accepted_pairs":488','"new_modules":'+p.moduleCount+',"endpoints":'+p.endpointCount+',"accepted_pairs":501');
 return s;
}

function buildCompletion36Workflow(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique workflow replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion35","completion36").replaceAll("Completion35","Completion36").replaceAll("completion34","completion35").replaceAll("exact488","exact501").replaceAll("accepted488","accepted501").replaceAll("EXACT488","EXACT501").replaceAll("Reuse488","Reuse501");
 s=one(s,"the exact29 source cohort","the exact"+p.moduleCount+" source cohort");
 s=one(s,'control["accepted_pairs"]==488','control["accepted_pairs"]==501');
 s=one(s,'control["new_modules"]==29 and control["new_endpoint_audits"]==64','control["new_modules"]=='+p.moduleCount+' and control["new_endpoint_audits"]=='+p.endpointCount);
 s=one(s,"Verify29 new modules and64 endpoints","Verify"+p.moduleCount+" new modules and"+p.endpointCount+" endpoints");
 s=s.replaceAll("17852346797",String(p.artifactId)).replaceAll("496036075",String(p.artifactBytes)).replaceAll("7c2ef9d240a5281231fe24d728afd8b1201cf504439ef26fc1255508297ec599",p.artifactSha);
 s=one(s,"e9e2a4bd960cf8d8ec937f83c508b36512ed0f95a4b54d31b9bb624f79dd1f86",p.controlManifestSha);
 s=one(s,"EXACT501_AND_COMPLETION35_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT501_AND_COMPLETION36_ACTUAL_CHECKOUT_INPUTS_PASS");
 s=one(s,"          if-no-files-found: error\n          compression-level: 0\n          retention-days: 90\n","          if-no-files-found: error\n          compression-level: 6\n          retention-days: 90\n");
 return s;
}

function buildCompletion36OptionalValidator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique optional-validator replacement: "+a);return s.replace(a,b);};
 const t=p.optionalToolkit;
 if(!t||!/^([0-9a-f]{64})$/.test(t.exporterSha)||!/^([0-9a-f]{64})$/.test(t.suffixSha))throw Error("Incomplete optional-toolkit pins");
 const helper=[
  "def original_workflow_from_exact_optional(candidate):",
  " suffix="+JSON.stringify(t.suffix),
  " marker=\"      - name: Save original closure and all proof and failure records\\n\"",
  " identifier=\"        id: original_proof_artifact\\n\"",
  " assert sha(suffix.encode())=="+JSON.stringify(t.suffixSha),
  " assert len(re.findall(r\"^      - name:\",suffix,re.M))==2",
  " assert candidate.endswith(suffix),\"Optional output steps differ from the exact reviewed suffix\"",
  " prefix=candidate[:-len(suffix)]",
  " assert prefix.count(marker+identifier)==1,\"Original evidence upload identifier differs\"",
  " assert prefix.count(identifier)==1,\"Unexpected original evidence upload identifier\"",
  " return prefix.replace(marker+identifier,marker)",
  ""
 ].join("\n");
 let s=buildCompletion36Validator(p);
 s=one(s,"def main():",helper+"\ndef main():");
 s=one(s,' wf=workflow.decode("utf-8")',[
  ' candidate_wf=workflow.decode("utf-8")',
  ' wf=original_workflow_from_exact_optional(candidate_wf)',
  ' optional_exporter_relative='+JSON.stringify(t.relativePath),
  ' optional_exporter=frozen(ROOT/optional_exporter_relative,'+JSON.stringify(t.exporterSha)+')',
  ' assert any(r["path"]==optional_exporter_relative and r["sha256"]=='+JSON.stringify(t.exporterSha)+' and r["bytes"]==len(optional_exporter) for r in rows)',
 ].join("\n"));
 s=one(s,'"workflow_sha256":sha(workflow),','"workflow_sha256":sha(workflow),"original_workflow_after_optional_inverse_sha256":sha(wf.encode()),"exact_optional_output_steps":2,"optional_exporter_sha256":'+JSON.stringify(t.exporterSha)+',');
 return s;
}

function buildCompletion36ControlManifest(p){
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==(8+(p.optionalToolkit?1:0)))throw Error("Partition differs");
 if(p.optionalToolkit&&p.controlRows.filter(r=>r.path===p.optionalToolkit.path&&r.sha256===p.optionalToolkit.sha256&&r.bytes===p.optionalToolkit.bytes).length!==1)throw Error("Missing exact optional exporter execution input");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return{schema:"p196-exact501-completion36-controls/v1",status:p.final?"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING":"DRAFT_UNBOUND_INTAKE_AND_PUBLICATION_PINS",prior_terminal_run:51802970569,prior_gate_receipt_sha256:"ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca",scope:p.moduleCount+" reviewed sources and"+p.endpointCount+" imported endpoints; exact501 original accepted source/object/import tuples reused with no accepted proof execution",accepted_pairs:501,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION36_STATIC_STEP",files:rows,p196_decided:false};
}
