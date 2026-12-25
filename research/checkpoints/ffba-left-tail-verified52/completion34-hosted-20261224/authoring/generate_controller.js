function buildCompletion34Runner(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected unique runner replacement: "+a.slice(0,100));return s.replace(a,b);};
 const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing "+k);return s.replace(re,()=>k+" = "+v);};
 const pyj=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 let s=p.baseline;
 s=one(s,'"""Reuse exact470; check33 pending sources and68 endpoints."""','"""Reuse exact486; check'+p.moduleCount+' pending sources and'+p.endpointCount+' endpoints."""');
 s=s.replaceAll("completion33","completion34").replaceAll("Completion33","Completion34").replaceAll("completion32","completion33").replaceAll("Completion32","Completion33");
 for(const[a,b]of[["accepted470","accepted486"],["Reviewed470","Reviewed486"],["exact470","exact486"],["core470","core486"],["CORE470_SHA","CORE486_SHA"],["intake_reuse470.py","intake_reuse486.py"]])s=s.replaceAll(a,b);
 for(const[k,v]of Object.entries({INTAKE_ADAPTER_SHA:p.intakeAdapterSha,INTAKE_REVIEW_SHA:p.intakeReviewSha,SOURCE_REVIEW_SHA:p.sourceReviewSha,MANIFEST_SHA:p.manifestSha,REGISTRY_SHA:p.registrySha,SOURCE_TREE_BINDING_SHA:p.sourceBindingSha,SOURCE_COMMIT:p.sourceCommit,SOURCE_TREE:p.sourceTree,SOURCE_PREFIX:p.sourcePrefix}))s=set(s,k,JSON.stringify(v));
 s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 470,33,68","ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 486,"+p.moduleCount+","+p.endpointCount);
 s=set(s,"ACCEPTED_CONTEXT",pyj(p.acceptedContext));s=set(s,"TARGET_SCOPE",pyj(p.targetScope));s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.targets));
 s=s.replaceAll("928d68479c6b8c3af8c3ae7f6a5d28c9fdc88fd39a164d203198fd3a0f80e4df",p.originalBindingsSha);
 s=one(s,'s["status"] == "PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"','s["status"] == '+JSON.stringify(p.sourceReviewStatus));
 s=one(s,'r["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"','r["status"] == '+JSON.stringify(p.intakeReviewStatus));
 s=one(s,'target["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"','target["status"] == '+JSON.stringify(p.manifestStatus));
 s=one(s,'b["status"] == "ALL321_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == '+JSON.stringify(p.bindingStatus));
 s=one(s,'b["parents"] == '+JSON.stringify(p.priorSourceParents),'b["parents"] == '+JSON.stringify(p.sourceParents));
 s=one(s,'b["base_tree"] == "691515ac40020a66b91d1bf3bc7ab300b6f53e11"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
 s=one(s,'len(b["new_registry_roots"]) == 4','len(b["new_registry_roots"]) == '+p.rootCount);
 s=one(s,'len(b["accepted_direct_dependencies"]) == 18','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 s=one(s,'len(b["actual_tree_file_readbacks"]) == 321','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 s=one(s,'b["source_packet_utf8_bytes"] == 4933002','b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 321','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 18','direct == review["accepted_direct_dependencies"] and len(direct) == '+p.directAcceptedCount);
 s=one(s,'"Exact68 registry differs"','"Exact'+p.endpointCount+' registry differs"');
 return s;
}

function buildCompletion34Validator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique validator replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion33","completion34").replaceAll("Completion33","Completion34").replaceAll("completion32","completion33").replaceAll("accepted470","accepted486").replaceAll("core470","core486");
 s=one(s,'len({r["path"] for r in rows})==1175','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==33","len(targets)=="+p.moduleCount);
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==68','sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 s=one(s,'len(core["pairs"])==470','len(core["pairs"])==486');
 s=s.replaceAll("70eb0dbb3709635e297adf330dbc972f603539e70504af816460cdb94f07d1f2",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="'+p.priorParserRelative+'"','PARSER_RELATIVE=="'+p.parserRelative+'"');
 s=s.replaceAll("17844436344",String(p.artifactId)).replaceAll("422200168",String(p.artifactBytes)).replaceAll("77a40f93258641836a6eabc4003abbcb9719b5189186d9bd47cc28145e4bf236",p.artifactSha);
 s=one(s,"len(intake_rows)==845","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("884bdabb59ba1bb1dac9a6e22b8645d32106e699766e1231eb0f192ebf29f168",p.coreSha).replaceAll("928d68479c6b8c3af8c3ae7f6a5d28c9fdc88fd39a164d203198fd3a0f80e4df",p.originalBindingsSha);
 s=one(s,'"intake_files":845','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":33,"endpoints":68,"accepted_pairs":470','"new_modules":'+p.moduleCount+',"endpoints":'+p.endpointCount+',"accepted_pairs":486');
 return s;
}

function buildCompletion34Workflow(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique workflow replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion33","completion34").replaceAll("Completion33","Completion34").replaceAll("completion32","completion33").replaceAll("exact470","exact486").replaceAll("accepted470","accepted486").replaceAll("EXACT470","EXACT486").replaceAll("Reuse470","Reuse486");
 s=one(s,"the exact33 source cohort","the exact"+p.moduleCount+" source cohort");
 s=one(s,'control["accepted_pairs"]==470','control["accepted_pairs"]==486');
 s=one(s,'control["new_modules"]==33 and control["new_endpoint_audits"]==68','control["new_modules"]=='+p.moduleCount+' and control["new_endpoint_audits"]=='+p.endpointCount);
 s=one(s,"Verify33 new modules and68 endpoints","Verify"+p.moduleCount+" new modules and"+p.endpointCount+" endpoints");
 s=s.replaceAll("17844436344",String(p.artifactId)).replaceAll("422200168",String(p.artifactBytes)).replaceAll("77a40f93258641836a6eabc4003abbcb9719b5189186d9bd47cc28145e4bf236",p.artifactSha);
 s=one(s,"fa105fa3d601b3aeef58e6ef06080493fd2450a089da30f5b8a0cadd6d1673f4",p.controlManifestSha);
 s=one(s,"EXACT486_AND_COMPLETION33_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT486_AND_COMPLETION34_ACTUAL_CHECKOUT_INPUTS_PASS");
 return s;
}

function buildCompletion34ControlManifest(p){
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==8)throw Error("Partition differs");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return{schema:"p196-exact486-completion34-controls/v1",status:p.final?"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING":"DRAFT_UNBOUND_INTAKE_AND_PUBLICATION_PINS",prior_terminal_run:51783003146,prior_gate_receipt_sha256:"bf608b6fe7a29bcc2dba5f2fff16dd1cd83f499f527c85ad4b742dda85188d3c",scope:p.moduleCount+" reviewed sources and"+p.endpointCount+" imported endpoints; exact486 original accepted source/object/import tuples reused with no accepted proof execution",accepted_pairs:486,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION34_STATIC_STEP",files:rows,p196_decided:false};
}
