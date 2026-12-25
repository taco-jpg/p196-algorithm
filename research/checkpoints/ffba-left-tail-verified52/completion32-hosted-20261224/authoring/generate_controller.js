function buildCompletion32Runner(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected unique runner replacement: "+a.slice(0,100));return s.replace(a,b);};
 const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing "+k);return s.replace(re,()=>k+" = "+v);};
 const pyj=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 let s=p.baseline;
 s=one(s,'"""Reuse exact444; check45 pending sources and80 endpoints."""',`"""Reuse exact461; check${p.moduleCount} pending sources and${p.endpointCount} endpoints."""`);
 s=s.replaceAll("completion31","completion32").replaceAll("Completion31","Completion32");
 s=s.replaceAll("completion30","completion31").replaceAll("Completion30","Completion31");
 for(const [a,b]of [["accepted444","accepted461"],["Reviewed444","Reviewed461"],["exact444","exact461"],["core444","core461"],["CORE444_SHA","CORE461_SHA"],["intake_reuse444.py","intake_reuse461.py"]])s=s.replaceAll(a,b);
 for(const [k,v]of Object.entries({INTAKE_ADAPTER_SHA:p.intakeAdapterSha,INTAKE_REVIEW_SHA:p.intakeReviewSha,SOURCE_REVIEW_SHA:p.sourceReviewSha,MANIFEST_SHA:p.manifestSha,REGISTRY_SHA:p.registrySha,SOURCE_TREE_BINDING_SHA:p.sourceBindingSha,SOURCE_COMMIT:p.sourceCommit,SOURCE_TREE:p.sourceTree,SOURCE_PREFIX:p.sourcePrefix}))s=set(s,k,JSON.stringify(v));
 s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 444,45,80",`ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 461,${p.moduleCount},${p.endpointCount}`);
 s=set(s,"ACCEPTED_CONTEXT",pyj(p.acceptedContext));s=set(s,"TARGET_SCOPE",pyj(p.targetScope));s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.targets));
 s=s.replaceAll("468376e96f59b4362a09818b335c8e25b332c414acd8638bdcd16b51452f2b8e",p.originalBindingsSha);
 s=one(s,'b["status"] == "ALL101_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == '+JSON.stringify(p.bindingStatus));
 s=one(s,'b["parents"] == '+JSON.stringify(p.priorSourceParents),'b["parents"] == '+JSON.stringify(p.sourceParents));
 s=one(s,'b["base_tree"] == "6829628ef8494626652be5c168a2123d04b093ac"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
 s=one(s,'len(b["new_registry_roots"]) == 6','len(b["new_registry_roots"]) == '+p.rootCount);
 s=one(s,'len(b["accepted_direct_dependencies"]) == 30','len(b["accepted_direct_dependencies"]) == '+p.directAcceptedCount);
 s=one(s,'len(b["actual_tree_file_readbacks"]) == 101','len(b["actual_tree_file_readbacks"]) == '+p.sourceFileCount);
 s=one(s,'b["source_packet_utf8_bytes"] == 1813757','b["source_packet_utf8_bytes"] == '+p.sourceBytes);
 s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 101','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+p.sourceFileCount);
 s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 30','direct == review["accepted_direct_dependencies"] and len(direct) == '+p.directAcceptedCount);
 s=one(s,'target["schema"] == "p196-source-only-completion32-v1"','target["schema"] == '+JSON.stringify(p.manifestSchema));
 s=one(s,"    reviewed_projection = [dict({k:r[k] for k in [\"module\",\"source_sha256\",\n        \"source_utf8_bytes\",\"imports\",\"endpoints\"]},scope=r[\"provenance\"][\"scope\"]) for r in rows]","    reviewed_projection = [{k:r[k] for k in [\"module\",\"source_path\",\"target_source_path\",\n        \"source_sha256\",\"source_utf8_bytes\",\"imports\",\"endpoints\"]} for r in rows]");
 s=one(s,'"Exact80 registry differs"',JSON.stringify("Exact"+p.endpointCount+" registry differs"));
 s=one(s,'b["math_credit"] == '+JSON.stringify(p.priorBindingMathCredit),'b["math_credit"] == '+JSON.stringify(p.bindingMathCredit));
 return s;
}

function buildCompletion32Validator(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique validator replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion31","completion32").replaceAll("Completion31","Completion32").replaceAll("completion30","completion31").replaceAll("accepted444","accepted461").replaceAll("core444","core461");
 s=one(s,'len({r["path"] for r in rows})==866','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==45","len(targets)=="+p.moduleCount);
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==80','sum(len(r["endpoints"]) for r in targets)=='+p.endpointCount);
 s=one(s,'len(core["pairs"])==444','len(core["pairs"])==461');
 s=s.replaceAll("59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="'+p.priorParserRelative+'"','PARSER_RELATIVE=="'+p.parserRelative+'"');
 s=s.replaceAll("17837690759",String(p.artifactId)).replaceAll("357648625",String(p.artifactBytes)).replaceAll("19c9151f5f01b8bed53e0539bc19ebd223f6921de4ee858c317af9e716d2d7b9",p.artifactSha);
 s=one(s,"len(intake_rows)==756","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("98d054e45e981c1632920c326552ed9fae2e47a426c2eedbd01d184c5781c205",p.coreSha).replaceAll("468376e96f59b4362a09818b335c8e25b332c414acd8638bdcd16b51452f2b8e",p.originalBindingsSha);
 s=one(s,'"intake_files":756','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":45,"endpoints":80,"accepted_pairs":444',`"new_modules":${p.moduleCount},"endpoints":${p.endpointCount},"accepted_pairs":461`);
 return s;
}

function buildCompletion32ControlManifest(p){
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(x=>x.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==p.sourceCount||p.intakeRows.length!==p.intakeCount||p.controlRows.length!==8)throw Error("Partition differs");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return{schema:"p196-exact461-completion32-controls/v1",status:"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING",prior_terminal_run:51765564354,prior_gate_receipt_sha256:"8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c",scope:`${p.moduleCount} reviewed sources and${p.endpointCount} imported endpoints; exact461 original accepted source/object/import tuples reused with no accepted proof execution`,accepted_pairs:461,new_modules:p.moduleCount,new_endpoint_audits:p.endpointCount,accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,source_commit:p.sourceCommit,source_tree:p.sourceTree,source_tree_binding_sha256:p.sourceBindingSha,blocking_hosted_static_validation:true,hosted_static_validator_sha256:p.validatorSha,native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION32_STATIC_STEP",files:rows,p196_decided:false};
}

function buildCompletion32Workflow(p){
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique workflow replacement: "+a);return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion31","completion32").replaceAll("Completion31","Completion32").replaceAll("completion30","completion31").replaceAll("exact444","exact461").replaceAll("accepted444","accepted461").replaceAll("EXACT444","EXACT461").replaceAll("Reuse444","Reuse461");
 s=one(s,"the exact45 source cohort","the exact"+p.moduleCount+" source cohort");
 s=one(s,'control["accepted_pairs"]==444','control["accepted_pairs"]==461');
 s=one(s,'control["new_modules"]==45 and control["new_endpoint_audits"]==80',`control["new_modules"]==${p.moduleCount} and control["new_endpoint_audits"]==${p.endpointCount}`);
 s=one(s,"Verify45 new modules and80 endpoints",`Verify${p.moduleCount} new modules and${p.endpointCount} endpoints`);
 s=s.replaceAll("17837690759",String(p.artifactId)).replaceAll("357648625",String(p.artifactBytes)).replaceAll("19c9151f5f01b8bed53e0539bc19ebd223f6921de4ee858c317af9e716d2d7b9",p.artifactSha);
 s=one(s,"e98a52db16ca90b5c04ef20969c237cc9b17837686446734bb4f98210a9dd7fd",p.controlManifestSha);
 s=one(s,"EXACT461_AND_COMPLETION31_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT461_AND_COMPLETION32_ACTUAL_CHECKOUT_INPUTS_PASS");
 return s;
}
