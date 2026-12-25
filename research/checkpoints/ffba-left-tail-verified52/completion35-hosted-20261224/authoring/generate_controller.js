function buildCompletion35Runner(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected unique runner replacement: "+a.slice(0,100));return s.replace(a,b);};
 const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing "+k);return s.replace(re,()=>k+" = "+v);};
 const pyj=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 let s=p.baseline;
 s=one(s,'"""Reuse exact486; check27 pending sources and57 endpoints."""','"""Reuse exact488; check'+p.moduleCount+' pending sources and'+p.endpointCount+' endpoints."""');
 s=s.replaceAll("completion34","completion35").replaceAll("Completion34","Completion35").replaceAll("completion33","completion34").replaceAll("Completion33","Completion34");
 for(const[a,b]of[["accepted486","accepted488"],["Reviewed486","Reviewed488"],["exact486","exact488"],["core486","core488"],["CORE486_SHA","CORE488_SHA"],["intake_reuse486.py","intake_reuse488.py"]])s=s.replaceAll(a,b);
 for(const[k,v]of Object.entries({INTAKE_ADAPTER_SHA:p.intakeAdapterSha,INTAKE_REVIEW_SHA:p.intakeReviewSha,SOURCE_REVIEW_SHA:p.sourceReviewSha,MANIFEST_SHA:p.manifestSha,REGISTRY_SHA:p.registrySha,SOURCE_TREE_BINDING_SHA:p.sourceBindingSha,SOURCE_COMMIT:p.sourceCommit,SOURCE_TREE:p.sourceTree,SOURCE_PREFIX:p.sourcePrefix}))s=set(s,k,JSON.stringify(v));
 s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 486,27,57","ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 488,"+p.moduleCount+","+p.endpointCount);
 s=set(s,"ACCEPTED_CONTEXT",pyj(p.acceptedContext));s=set(s,"TARGET_SCOPE",pyj(p.targetScope));s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.targets));
 s=s.replaceAll("56756447d2f2fbc56f31c2d1e133a6addd8e6b19afa668fbe29c43381b25e0d6",p.originalBindingsSha);
 s=one(s,'s["status"] == "PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"','s["status"] == '+JSON.stringify(p.sourceReviewStatus));
 s=one(s,'r["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"','r["status"] == '+JSON.stringify(p.intakeReviewStatus));
 s=one(s,'target["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"','target["status"] == '+JSON.stringify(p.manifestStatus));
 s=one(s,'b["status"] == "ALL465_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == '+JSON.stringify(p.bindingStatus));
 s=one(s,'b["parents"] == '+JSON.stringify(p.priorSourceParents),'b["parents"] == '+JSON.stringify(p.sourceParents));
 s=one(s,'b["base_tree"] == "8f955ab3d43ad208a2f91ebac7382ae5ec3ea445"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
 s=one(s,'len(b["new_registry_roots"]) == 2','len(b["new_registry_roots"]) == '+p.rootCount);
 s=one(s,'len(b["accepted_direct_dependencies"]) == 17','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 s=one(s,'len(b["actual_tree_file_readbacks"]) == 465','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 s=one(s,'b["source_packet_utf8_bytes"] == 6745885','b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 465','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 17','direct == review["accepted_direct_dependencies"] and len(direct) == '+p.directAcceptedCount);
 s=one(s,'"Exact57 registry differs"','"Exact'+p.endpointCount+' registry differs"');
 return s;
}

function buildCompletion35Validator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique validator replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion34","completion35").replaceAll("Completion34","Completion35").replaceAll("completion33","completion34").replaceAll("accepted486","accepted488").replaceAll("core486","core488");
 s=one(s,'len({r["path"] for r in rows})==1368','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==27","len(targets)=="+p.moduleCount);
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==57','sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 s=one(s,'len(core["pairs"])==486','len(core["pairs"])==488');
 s=s.replaceAll("bf608b6fe7a29bcc2dba5f2fff16dd1cd83f499f527c85ad4b742dda85188d3c",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="'+p.priorParserRelative+'"','PARSER_RELATIVE=="'+p.parserRelative+'"');
 s=s.replaceAll("17847905705",String(p.artifactId)).replaceAll("462905302",String(p.artifactBytes)).replaceAll("45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21",p.artifactSha);
 s=one(s,"len(intake_rows)==894","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee",p.coreSha).replaceAll("56756447d2f2fbc56f31c2d1e133a6addd8e6b19afa668fbe29c43381b25e0d6",p.originalBindingsSha);
 s=one(s,'"intake_files":894','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":27,"endpoints":57,"accepted_pairs":486','"new_modules":'+p.moduleCount+',"endpoints":'+p.endpointCount+',"accepted_pairs":488');
 return s;
}

function buildCompletion35Workflow(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique workflow replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion34","completion35").replaceAll("Completion34","Completion35").replaceAll("completion33","completion34").replaceAll("exact486","exact488").replaceAll("accepted486","accepted488").replaceAll("EXACT486","EXACT488").replaceAll("Reuse486","Reuse488");
 s=one(s,"the exact27 source cohort","the exact"+p.moduleCount+" source cohort");
 s=one(s,'control["accepted_pairs"]==486','control["accepted_pairs"]==488');
 s=one(s,'control["new_modules"]==27 and control["new_endpoint_audits"]==57','control["new_modules"]=='+p.moduleCount+' and control["new_endpoint_audits"]=='+p.endpointCount);
 s=one(s,"Verify27 new modules and57 endpoints","Verify"+p.moduleCount+" new modules and"+p.endpointCount+" endpoints");
 s=s.replaceAll("17847905705",String(p.artifactId)).replaceAll("462905302",String(p.artifactBytes)).replaceAll("45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21",p.artifactSha);
 s=one(s,"385bcc23f9b0c42252b10fb70c9f6b27a42f0ad0991b41d584066b86af75a9f6",p.controlManifestSha);
 s=one(s,"EXACT488_AND_COMPLETION34_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT488_AND_COMPLETION35_ACTUAL_CHECKOUT_INPUTS_PASS");
 return s;
}

function buildCompletion35ControlManifest(p){
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==8)throw Error("Partition differs");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return{schema:"p196-exact488-completion35-controls/v1",status:p.final?"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING":"DRAFT_UNBOUND_INTAKE_AND_PUBLICATION_PINS",prior_terminal_run:51794174954,prior_gate_receipt_sha256:"be9b4c5451a2384b93e1c89634f89a3f445c0c05de80f8197f8b501dd23ff8ae",scope:p.moduleCount+" reviewed sources and"+p.endpointCount+" imported endpoints; exact488 original accepted source/object/import tuples reused with no accepted proof execution",accepted_pairs:488,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION35_STATIC_STEP",files:rows,p196_decided:false};
}
