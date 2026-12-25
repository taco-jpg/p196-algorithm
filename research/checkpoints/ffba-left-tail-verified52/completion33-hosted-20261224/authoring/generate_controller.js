function buildCompletion33Runner(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected unique runner replacement: "+a.slice(0,100));return s.replace(a,b);};
 const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing "+k);return s.replace(re,()=>k+" = "+v);};
 const pyj=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 let s=p.baseline;
 s=one(s,'"""Reuse exact461; check33 pending sources and63 endpoints."""',`"""Reuse exact470; check${p.moduleCount} pending sources and${p.endpointCount} endpoints."""`);
 s=s.replaceAll("completion32","completion33").replaceAll("Completion32","Completion33");
 s=s.replaceAll("completion31","completion32").replaceAll("Completion31","Completion32");
 for(const[a,b]of[["accepted461","accepted470"],["Reviewed461","Reviewed470"],["exact461","exact470"],["core461","core470"],["CORE461_SHA","CORE470_SHA"],["intake_reuse461.py","intake_reuse470.py"]])s=s.replaceAll(a,b);
 for(const[k,v]of Object.entries({INTAKE_ADAPTER_SHA:p.intakeAdapterSha,INTAKE_REVIEW_SHA:p.intakeReviewSha,SOURCE_REVIEW_SHA:p.sourceReviewSha,MANIFEST_SHA:p.manifestSha,REGISTRY_SHA:p.registrySha,SOURCE_TREE_BINDING_SHA:p.sourceBindingSha,SOURCE_COMMIT:p.sourceCommit,SOURCE_TREE:p.sourceTree,SOURCE_PREFIX:p.sourcePrefix}))s=set(s,k,JSON.stringify(v));
 s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 461,33,63",`ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 470,${p.moduleCount},${p.endpointCount}`);
 s=set(s,"ACCEPTED_CONTEXT",pyj(p.acceptedContext));s=set(s,"TARGET_SCOPE",pyj(p.targetScope));s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.targets));
 s=s.replaceAll("3e7dd41c330c7049c4fb6e2d33b72605edd0112effe3745184a1f5e1f7cd028f",p.originalBindingsSha);
 s=one(s,'s["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"','s["status"] == '+JSON.stringify(p.sourceReviewStatus));
 s=one(s,'target["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"','target["status"] == '+JSON.stringify(p.manifestStatus));
 s=one(s,'b["status"] == "ALL176_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == '+JSON.stringify(p.bindingStatus));
 s=one(s,'b["parents"] == '+JSON.stringify(p.priorSourceParents),'b["parents"] == '+JSON.stringify(p.sourceParents));
 s=one(s,'b["base_tree"] == "b1ffdbae448bf67a33e15f06f1450cdce88d4254"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
 s=one(s,'len(b["new_registry_roots"]) == 4','len(b["new_registry_roots"]) == '+p.rootCount);
 s=one(s,'len(b["accepted_direct_dependencies"]) == 25','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 s=one(s,'len(b["actual_tree_file_readbacks"]) == 176','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 s=one(s,'b["source_packet_utf8_bytes"] == 3077045','b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 176','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 25','direct == review["accepted_direct_dependencies"] and len(direct) == '+p.directAcceptedCount);
 s=one(s,'"Exact63 registry differs"',JSON.stringify("Exact"+p.endpointCount+" registry differs"));
 return s;
}

function buildCompletion33Validator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique validator replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion32","completion33").replaceAll("Completion32","Completion33").replaceAll("completion31","completion32").replaceAll("accepted461","accepted470").replaceAll("core461","core470");
 s=one(s,'len({r["path"] for r in rows})==979','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==33","len(targets)=="+p.moduleCount);
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==63','sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 s=one(s,'len(core["pairs"])==461','len(core["pairs"])==470');
 s=s.replaceAll("8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="'+p.priorParserRelative+'"','PARSER_RELATIVE=="'+p.parserRelative+'"');
 s=s.replaceAll("17841401048",String(p.artifactId)).replaceAll("392606497",String(p.artifactBytes)).replaceAll("e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848",p.artifactSha);
 s=one(s,"len(intake_rows)==794","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("b9b6f42f571d3e979fa1b1615b8c49ffaf5502055b5ae1cda837623e68ad6ab5",p.coreSha).replaceAll("3e7dd41c330c7049c4fb6e2d33b72605edd0112effe3745184a1f5e1f7cd028f",p.originalBindingsSha);
 s=one(s,'"intake_files":794','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":33,"endpoints":63,"accepted_pairs":461',`"new_modules":${p.moduleCount},"endpoints":${p.endpointCount},"accepted_pairs":470`);
 return s;
}

function buildCompletion33Workflow(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique workflow replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion32","completion33").replaceAll("Completion32","Completion33").replaceAll("completion31","completion32").replaceAll("exact461","exact470").replaceAll("accepted461","accepted470").replaceAll("EXACT461","EXACT470").replaceAll("Reuse461","Reuse470");
 s=one(s,"the exact33 source cohort","the exact"+p.moduleCount+" source cohort");
 s=one(s,'control["accepted_pairs"]==461','control["accepted_pairs"]==470');
 s=one(s,'control["new_modules"]==33 and control["new_endpoint_audits"]==63',`control["new_modules"]==${p.moduleCount} and control["new_endpoint_audits"]==${p.endpointCount}`);
 s=one(s,"Verify33 new modules and63 endpoints",`Verify${p.moduleCount} new modules and${p.endpointCount} endpoints`);
 s=s.replaceAll("17841401048",String(p.artifactId)).replaceAll("392606497",String(p.artifactBytes)).replaceAll("e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848",p.artifactSha);
 s=one(s,"5e7b88194555d88533848d9e14c40def48e64f674c6b99a9745db34a8c869f1e",p.controlManifestSha);
 s=one(s,"EXACT470_AND_COMPLETION32_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT470_AND_COMPLETION33_ACTUAL_CHECKOUT_INPUTS_PASS");
 return s;
}

function buildCompletion33ControlManifest(p){
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==8)throw Error("Partition differs");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return{schema:"p196-exact470-completion33-controls/v1",status:p.final?"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING":"DRAFT_UNBOUND_INTAKE_AND_PUBLICATION_PINS",prior_terminal_run:51774222974,prior_gate_receipt_sha256:"70eb0dbb3709635e297adf330dbc972f603539e70504af816460cdb94f07d1f2",scope:`${p.moduleCount} reviewed sources and${p.endpointCount} imported endpoints; exact470 original accepted source/object/import tuples reused with no accepted proof execution`,accepted_pairs:470,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION33_STATIC_STEP",files:rows,p196_decided:false};
}
