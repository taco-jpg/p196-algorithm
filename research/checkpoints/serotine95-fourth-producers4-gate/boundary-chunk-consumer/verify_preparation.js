/* Static source/control checks; no payload or native execution. */
function verifyBoundaryChunkConsumer(I,H){
 const checks=[],check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
 const C=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(C).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+C(v[k])).join(",")+"}";
 const omit=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 const apply=(s,ps,rev=false)=>{for(const p of rev?[...ps].reverse():ps){const a=rev?p.after:p.before,b=rev?p.before:p.after;if(s.slice(p.offset,p.offset+a.length)!==a)throw Error(p.name);s=s.slice(0,p.offset)+b+s.slice(p.offset+a.length);}return s;};
 const blocks=s=>{const ls=s.split("\n"),r={};for(let i=0;i<ls.length;i++){const m=/^( *)def (\w+)\(/.exec(ls[i]);if(!m)continue;const n=m[1].length;let j=i+1;for(;j<ls.length;j++)if(ls[j].trim()&&ls[j].match(/^ */)[0].length<=n)break;const k=n+":"+m[2];if(r[k])throw Error(k);r[k]=ls.slice(i,j).join("\n").trimEnd()+"\n";}return r;};
 check("actual_baseline_sha",H.pin(I.before).sha256==="5319c13f0ce5569bc3fe41f74c6b79939b79f4afdb116fa36616c7ad49b10b80");
 check("six_patch_forward",I.patches.length===6&&apply(I.before,I.patches)===I.after);
 check("whole_inverse",apply(I.after,I.patches,true)===I.before);
 check("workflow_unchanged",H.pin(I.workflow).sha256==="831c56f5724fda64c95d6a1dd9ffec9c178c35c7ed157fcd32213444eda92058");
 const a=blocks(I.after),b=blocks(I.before),changed=new Set(["0:boundary_spec","0:additional_specs","0:original_standalone_zip"]),functions=[];
 for(const [name,body] of Object.entries(b)){const same=a[name]===body;check("function_"+name,changed.has(name)?!same:same);functions.push({name,changed:!same,before:H.pin(body),after:H.pin(a[name])});}
 check("one_new_helper",C(Object.keys(a).filter(k=>!(k in b)))===C(["0:boundary_chunk_zip"]));
 const native=s=>s.slice(s.indexOf("class NativeGate:"),s.indexOf("\ndef execute(",s.indexOf("class NativeGate:")));
 check("whole_NativeGate_unchanged",native(I.before).length>1000&&native(I.before)===native(I.after));
 const tail=s=>s.slice(s.indexOf('    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]'));
 check("all_zip_and_manifest_checks_unchanged",tail(a["0:original_standalone_zip"])===tail(b["0:original_standalone_zip"]));
 check("legacy_cache_branch_unchanged",a["0:original_standalone_zip"].includes('    else:\n        cache_key=(binding["commit"],binding["path"],binding["sha256"])'));
 check("legacy_archive_read_unchanged",a["0:original_standalone_zip"].includes('    else:\n        raw=bound_origin(binding)'));
 for(const n of ["BRANCH","BOUNDARY_EXPECTED_SOURCE","BOUNDARY_OBJECT","ADDITIONAL_MODULES","EXPECTED_OLD_MODULES","EXPECTED_MODULES","EXPECTED_ENDPOINTS","ALLOWED","FLAGS","CAP","BUDGET","CLOSURE_SHA","PROVIDER_SHA","VERIFIER_SHA"]){
  const p=new RegExp("^"+n+"\\s*=.+$","m");check("constant_"+n,I.before.match(p)[0]===I.after.match(p)[0]);
 }
 const sk=["source_commit","source_snapshot_commit","boundary_intake_sha256","full_closure_sha256","boundary_archive_storage_schema"];
 check("scope_only_five_fields",C(omit(I.scope,sk))===C(omit(I.oldScope,sk)));
 check("actual_source_snapshot",I.after.includes('SOURCE_PACKET_COMMIT="'+I.sourceSnapshot+'"')&&I.scope.source_commit===I.sourceSnapshot&&I.scope.source_snapshot_commit===I.sourceSnapshot);
 check("fixed_counts",C([I.scope.new_module_count,I.scope.new_endpoint_count,I.scope.new_native_stage_count,I.scope.old_module_count])===C([3,6,9,9]));
 check("unfrozen_null_controls",I.scope.status==="UNFROZEN"&&I.scope.root_control_review===null&&I.scope.peer_control_review===null&&I.scope.activation_base===null);
 check("boundary_not_ready",I.scope.raw_boundary_acceptance_ready===false&&I.scope.boundary_descriptor_binding===null);
 check("metadata_scope_pins",I.scope.boundary_intake_sha256===H.pin(I.newFiles["BOUNDARY_INTAKE.json"]).sha256&&I.scope.full_closure_sha256===H.pin(I.newFiles["DEPENDENCY_CLOSURE.json"]).sha256);
 const slot=JSON.parse(I.newFiles["BOUNDARY_INTAKE.json"]),oldSlot=JSON.parse(I.oldFiles["BOUNDARY_INTAKE.json"]),ks=["planned_local_files","required_before_freeze","fixed_reader","pending_storage"];
 check("source_acceptance_and_slot_preserved",C(omit(slot,ks))===C(omit(oldSlot,ks)));
 for(const k of ["descriptor_binding","carrier_commit","archive","intake_review","intake_review_schema","intake_review_status","expected_native_head","expected_original_source_packet_commit"])check("pending_"+k,slot[k]===null);
 for(const [n,k] of [["SOURCE_MANIFEST.json","boundary_input"],["ORIGINAL_INPUTS.json","pending_boundary_input"]]){
  const old=JSON.parse(I.oldFiles[n]),now=JSON.parse(I.newFiles[n]);check(n+"_only_slot",C(omit(old,[k]))===C(omit(now,[k])));check(n+"_slot_exact",C(now[k])===C(slot));
 }
 const oldGraph=JSON.parse(I.oldFiles["DEPENDENCY_CLOSURE.json"]),graph=JSON.parse(I.newFiles["DEPENDENCY_CLOSURE.json"]);
 check("dependency_graph_unchanged",C(omit(graph,["boundary_storage_requirement"]))===C(oldGraph));
 check("all_target_types_and_pins_unchanged",C(I.scope.targets)===C(I.oldScope.targets)&&I.scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===6);
 const constant=n=>JSON.parse(I.after.match(new RegExp("^"+n+"=json\\.loads\\(r\\\"\\\"\\\"(.*)\\\"\\\"\\\"\\)","m"))[1]);
 check("original_matches_producer",C(constant("BOUNDARY_CHUNK_ORIGINAL"))===C(I.producerOriginal));
 check("recovery_matches_producer",C(constant("BOUNDARY_CHUNK_RECOVERY"))===C(I.producerRecovery));
 const h=a["0:boundary_chunk_zip"];
 for(const [n,needles] of Object.entries(I.required)){check("reader_"+n,needles.every(s=>h.includes(s)));}
 check("no_payload_endpoint_or_native_in_helper",!/\b(subprocess|urllib|requests|GITHUB_TOKEN|Popen|exec|eval)\b/.test(h)&&!h.includes("actions/artifacts"));
 check("only_three_metadata_and_one_chunk_read_sites",(h.match(/bound_origin\(/g)||[]).length===4&&!h.includes("bound_origin(binding)"));
 check("full_chunk_geometry",26*2097152+155944===54681896&&Math.ceil(54681896/2097152)===27);
 return {schema:"p196-fixed-boundary-chunk-consumer-author-checks-v1",status:"STATIC_CONTROL_PREPARATION_PASS",
 checks_passed:checks.length,checks_failed:0,checks,functions,new_function:{name:"0:boundary_chunk_zip",pin:H.pin(h)},
 existing_callables:Object.keys(b).length,unchanged_existing_callables:functions.filter(x=>!x.changed).length,changed_existing_callables:3,
 python_execution:false,original_payload_reads:0,intake_validator_invocations:0,native_calls:0,
 limits:"Static source/control checks only; no original carrier, descriptor, payload or native verification is claimed."};
}
