function buildCompletion31Runner(p) {
  const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected one exact replacement: "+a.slice(0,90));return s.replace(a,b);};
  const set=(s,k,v)=>{const re=new RegExp("^"+k.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+" = .*","m");if(!re.test(s))throw Error("Missing assignment "+k);return s.replace(re,()=>k+" = "+v);};
  const pyj=o=>"json.loads("+JSON.stringify(JSON.stringify(o))+")";
  let s=p.baseline;
  s=one(s,'"""Reuse exact439; check36 pending sources and68 endpoints."""','"""Reuse exact444; check45 pending sources and80 endpoints."""');
  s=s.replaceAll("completion30","completion31").replaceAll("Completion30","Completion31");
  s=s.replaceAll("completion29","completion30").replaceAll("Completion29","Completion30");
  for(const [a,b] of [["accepted439","accepted444"],["Reviewed439","Reviewed444"],["exact439","exact444"],["core439","core444"],["CORE439_SHA","CORE444_SHA"],["intake_reuse439.py","intake_reuse444.py"]]) s=s.replaceAll(a,b);
  s=set(s,"INTAKE_ADAPTER_SHA",JSON.stringify(p.intakeAdapterSha));
  s=set(s,"INTAKE_REVIEW_SHA",JSON.stringify(p.intakeReviewSha));
  s=set(s,"SOURCE_REVIEW_SHA",JSON.stringify(p.sourceReviewSha));
  s=set(s,"MANIFEST_SHA",JSON.stringify(p.manifestSha));
  s=set(s,"REGISTRY_SHA",JSON.stringify(p.registrySha));
  s=set(s,"SOURCE_TREE_BINDING_SHA",JSON.stringify(p.sourceBindingSha));
  s=set(s,"SOURCE_COMMIT",JSON.stringify(p.sourceCommit));
  s=set(s,"SOURCE_TREE",JSON.stringify(p.sourceTree));
  s=set(s,"SOURCE_PREFIX",JSON.stringify(p.sourcePrefix));
  s=one(s,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 439,36,68","ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 444,45,80");
  s=set(s,"ACCEPTED_CONTEXT",pyj(p.manifest.accepted_context));
  s=set(s,"TARGET_SCOPE",pyj(p.manifest.scope));
  s=set(s,"REVIEWED_TARGET_ROWS",pyj(p.manifest.targets));
  s=s.replaceAll("9b2d365cd07518f0382a72aeb66205787175fb85fa87b5bb7a0b3358fee7949d",p.originalBindingsSha);
  s=one(s,'b["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS"','b["status"] == "ALL101_EXACT_ACTUAL_TREE_BINDINGS_PASS"');
  s=one(s,'b["parents"] == ["3118bbc53f4dea2bf8b5d8bbe714d3bfb73e3512"]','b["parents"] == '+JSON.stringify(p.sourceParents));
  s=one(s,'b["base_tree"] == "dea04ed9b9219490871656371aba1379b5b63594"','b["base_tree"] == '+JSON.stringify(p.sourceBaseTree));
  s=one(s,'len(b["new_registry_roots"]) == 3','len(b["new_registry_roots"]) == 6');
  s=one(s,'len(b["accepted_direct_dependencies"]) == 24','len(b["accepted_direct_dependencies"]) == 30');
  s=one(s,'len(b["actual_tree_file_readbacks"]) == 117','len(b["actual_tree_file_readbacks"]) == 101');
  s=one(s,'b["frozen_utf8_bytes"] == 1309626','b["frozen_utf8_bytes"] == 1813757');
  s=one(s,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 117','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 101');
  s=one(s,'direct == review["accepted_direct_dependencies"] and len(direct) == 24','direct == review["accepted_direct_dependencies"] and len(direct) == 30');
  s=one(s,'"Exact68 registry differs"','"Exact80 registry differs"');

  for (const [oldKey,newKey] of [["actual_tree","source_tree"],["accepted_pairs","accepted_count"],["new_endpoint_audit_count","endpoint_audit_count"],["frozen_file_count","source_packet_file_count"],["frozen_utf8_bytes","source_packet_utf8_bytes"]])
    s=s.replaceAll('b["'+oldKey+'"]','b["'+newKey+'"]');
  s=one(s,'b["math_credit"] == "Source transport, complete public declaration interfaces, original outcome lineage, and exact immutable content binding only. Selected Lean proofs and endpoint audits remain pending."','b["math_credit"] == '+JSON.stringify(p.sourceBindingMathCredit));
  return s;
}

function buildCompletion31Validator(p) {
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected one validator replacement: "+a.slice(0,90));return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion30","completion31").replaceAll("Completion30","Completion31");
 s=s.replaceAll("completion29","completion30").replaceAll("accepted439","accepted444").replaceAll("core439","core444");
 s=one(s,'len({r["path"] for r in rows})==824','len({r["path"] for r in rows})=='+p.executionPins);
 s=one(s,"len(targets)==36","len(targets)==45");
 s=one(s,'sum(len(r["endpoints"]) for r in targets)==68','sum(len(r["endpoints"]) for r in targets)==80');
 s=one(s,'len(core["pairs"])==439','len(core["pairs"])==444');
 s=s.replaceAll("b796752d9d8446c7757b419d48c5332a3d8e99d1767c54f2da6efd35b2b9d79e",p.gateSha);
 s=one(s,'PARSER_RELATIVE=="prior426/', 'PARSER_RELATIVE=="prior439/prior426/');
 s=s.replaceAll("17834065800",String(p.artifactId)).replaceAll("339026645",String(p.artifactBytes)).replaceAll("9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d",p.artifactSha);
 s=one(s,"len(intake_rows)==698","len(intake_rows)=="+p.intakeFiles);
 s=s.replaceAll("dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7",p.coreSha);
 s=s.replaceAll("9b2d365cd07518f0382a72aeb66205787175fb85fa87b5bb7a0b3358fee7949d",p.originalBindingsSha);
 s=one(s,'"intake_files":698','"intake_files":'+p.intakeFiles);
 s=one(s,'"new_modules":36,"endpoints":68,"accepted_pairs":439','"new_modules":45,"endpoints":80,"accepted_pairs":444');
 s=one(s,'binding["frozen_utf8_bytes"]','binding["source_packet_utf8_bytes"]');
 return s;
}

function buildCompletion31Workflow(p) {
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Expected one workflow replacement: "+a.slice(0,90));return s.replace(a,b);};
 let s=p.baseline;
 s=s.replaceAll("completion30","completion31").replaceAll("Completion30","Completion31");
 s=s.replaceAll("completion29","completion30").replaceAll("exact439","exact444").replaceAll("accepted439","accepted444").replaceAll("EXACT439","EXACT444").replaceAll("Reuse439","Reuse444");
 s=one(s,"the exact36 source cohort","the exact45 source cohort");
 s=one(s,'control["accepted_pairs"]==439','control["accepted_pairs"]==444');
 s=one(s,'control["new_modules"]==36 and control["new_endpoint_audits"]==68','control["new_modules"]==45 and control["new_endpoint_audits"]==80');
 s=one(s,'Verify36 new modules and68 endpoints','Verify45 new modules and80 endpoints');
 s=s.replaceAll("17834065800",String(p.artifactId)).replaceAll("339026645",String(p.artifactBytes)).replaceAll("9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d",p.artifactSha);
 s=one(s,"9b9b19f78f69f0947be405fe6e0158b20ed82822ef8b483c5015e4f465ef3863",p.controlManifestSha);
 s=one(s,"EXACT444_AND_COMPLETION30_ACTUAL_CHECKOUT_INPUTS_PASS","EXACT444_AND_COMPLETION31_ACTUAL_CHECKOUT_INPUTS_PASS");
 return s;
}

function buildCompletion31ControlManifest(p) {
 const rows=[...p.sourceRows,...p.intakeRows,...p.controlRows,p.downloader].sort((a,b)=>a.path.localeCompare(b.path));
 if(new Set(rows.map(r=>r.path)).size!==rows.length)throw Error("Duplicate execution input");
 if(p.sourceRows.length!==101||p.controlRows.length!==8||p.intakeRows.length!==p.intakeCount)throw Error("Partition differs");
 if(rows.some(r=>!/^([0-9a-f]{64})$/.test(r.sha256)||!Number.isInteger(r.bytes)||r.bytes<0))throw Error("Incomplete execution pin");
 return {
 schema:"p196-exact444-completion31-controls/v1",
 status:"STATIC_INPUTS_ONLY_PROOF_GATE_PENDING",
 prior_terminal_run:51755670342,
 prior_gate_receipt_sha256:"59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024",
 scope:"45 reviewed sources and80 imported endpoints; exact444 original accepted source/object/import tuples reused with no accepted proof execution",
 accepted_pairs:444,new_modules:45,new_endpoint_audits:80,
 accepted_source_compilations:0,accepted_object_replays:0,new_queries:0,
 source_commit:"b22d15729847a0c1426bcc9da8dc617343092abc",
 source_tree:"27020c645fe9eb7608f9560f4957c5024ef07a1d",
 source_tree_binding_sha256:p.sourceBindingSha,
 blocking_hosted_static_validation:true,
 hosted_static_validator_sha256:p.validatorSha,
 native_validator_execution:"FIRST_CURRENT_CONTROLLER_EXECUTION_IN_BLOCKING_HOSTED_COMPLETION31_STATIC_STEP",
 files:rows,p196_decided:false
 };
}

export { buildCompletion31Runner, buildCompletion31Validator, buildCompletion31Workflow, buildCompletion31ControlManifest };
