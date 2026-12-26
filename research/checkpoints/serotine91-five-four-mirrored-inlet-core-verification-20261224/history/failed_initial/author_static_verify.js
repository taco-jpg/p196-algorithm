function verifyProposal(p, baseline, H) {
  const checks=[];
  function ok(name,value){if(!value)throw Error(name);checks.push(name);}
  function eq(name,a,b){ok(name,JSON.stringify(a)===JSON.stringify(b));}
  function pin(raw){const b=H.utf8(raw);return {bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};}
  const f=p.files, sourcePacket=JSON.parse(f["source/SOURCE_PACKET.json"]);
  const review=JSON.parse(f["reviews/support_source_review.json"]), meta=JSON.parse(f["source/ENDPOINTS.json"]);
  const input=JSON.parse(f["input.json"]),control=JSON.parse(f["CONTROL_PREVIEW.json"]),row=input.module;
  const foundation="P196.Foundations.LychrelDigitSums", target="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore";
  for(const [name,desc] of Object.entries(sourcePacket.files)){
    eq("source-packet/"+name+"/bytes",H.utf8(desc.content).length,desc.bytes);
    eq("source-packet/"+name+"/sha256",pin(desc.content).sha256,desc.sha256);
    eq("source-packet/"+name+"/git",pin(desc.content).git_blob,desc.git_blob);
  }
  eq("source-owner/packet",pin(f["source/SOURCE_PACKET.json"]).git_blob,"3aa7840789aef83472e3552bb3d609948b7a2778");
  eq("source-owner/review",pin(f["reviews/support_source_review.json"]).git_blob,"79f6547a1afedbc90712d5259e5ef2b164220027");
  eq("source/exact-body",f["sources/ElevenFiveFourMirroredInletCore.lean.txt"],sourcePacket.files["ElevenFiveFourMirroredInletCore.lean.txt"].content);
  eq("audit/exact-body",f[row.audit_path],sourcePacket.files["ImportedAudit.lean.txt"].content);
  eq("source/review-pin",pin(f["sources/ElevenFiveFourMirroredInletCore.lean.txt"]),review.source);
  eq("audit/review-pin",pin(f[row.audit_path]),review.audit);
  eq("review/status",review.status,"PASS_COMPLETE_SOURCE_API_FULL2_SAME_PHYSICAL_ROWS_NO_NATIVE");
  eq("review/count",review.check_count,190);eq("review/findings",review.finding_count,18);
  eq("review/full2",review.full_type_audits,2);
  eq("review/module",review.module,target);eq("metadata/module",meta.module,target);
  for(const k of ["module","imports","endpoints","type_examples","audit_header","audit_layout"])
    eq("current-source-metadata/"+k,row[k],meta[k]);
  eq("source/only-foundation-import",row.imports,[foundation]);
  eq("source/reviewed-endpoints",row.endpoints,review.endpoints);
  eq("audit/full-render",f[row.audit_path],row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
  eq("audit/two-endpoints",row.endpoints.length,2);eq("audit/two-examples",row.type_examples.length,2);
  eq("audit/two-literal-examples",(f[row.audit_path].match(/^example(?:\s|:|$)/gm)||[]).length,2);
  eq("audit/two-axiom-prints",(f[row.audit_path].match(/^#print axioms /gm)||[]).length,2);
  eq("source/no-invented-commit",row.original_source_commit,null);
  eq("control/no-invented-commit",control.modules[0].original_source_commit,null);
  eq("control/exact-row",control.modules,[row]);
  eq("control/single-old-map",Object.keys(control.dependencies),[foundation]);
  eq("control/old-map",control.dependencies,input.dependencies);
  eq("control/source-origin",control.source_origin,input.source_origin);
  eq("control/no-old-compile",control.dependency_compilations,0);
  eq("control/no-old-replay",control.dependency_replays,0);
  eq("control/precomputed-pin",pin(f["CONTROL_PREVIEW.json"]),p.control_pin);
  ok("control/no-pending-execution-binding",!f["CONTROL_PREVIEW.json"].includes("PENDING"));
  for(const [name,pp] of Object.entries(p.prepared_file_pins)){
    eq("prepared-file/"+name,control.files[name],{bytes:pp.bytes,sha256:pp.sha256});
  }
  eq("prepared-file/count",Object.keys(control.files).length,15);
  eq("prepared-file/exact-set",Object.keys(control.files),Object.keys(p.prepared_file_pins).sort());
  for(const name of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"]){
    eq("inherited/"+name+"/full-bytes",f[name],baseline[name].raw);
    eq("inherited/"+name+"/pin",pin(f[name]),baseline[name].pin);
  }
  const helper=f["successor_gate.py"];
  const rs=helper.slice(helper.indexOf("def run_stage("),helper.indexOf("\ndef execute(")).trimEnd()+"\n";
  eq("runtime/run_stage-bytes",H.utf8(rs).length,2118);
  eq("runtime/run_stage-sha256",pin(rs).sha256,"a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2");
  const d=f["mirrored_inlet_core_gate.py"],old=baseline["q16_reviewed_closure_gate.py"].raw;
  const native=s=>s.slice(s.indexOf("            before = h.NATIVE_PROCESSES"),s.indexOf("            result = {"));
  eq("driver/native-block-unchanged",native(d),native(old));
  eq("driver/native-block-bytes",H.utf8(native(d)).length,1015);
  eq("driver/native-block-hash",pin(native(d)).sha256,"8d6af0750b0ff715a9b51babe27bb7e08f6d2d6941f49318d124b8004b802224");
  for(const n of ["digest","load","expected_audit"]){
    const span=s=>{const a=s.indexOf("def "+n+"("),e=s.indexOf("\ndef ",a+4);return s.slice(a,e);};
    eq("driver/unchanged-function/"+n,span(d),span(old));
  }
  let reversed=d.slice(p.driver_derivation.prefix_replacement.new_prefix.length);
  for(const recipe of [...p.driver_derivation.changes].reverse()){
    eq("driver/reverse-count/"+recipe.old.slice(0,45),reversed.split(recipe.new).length-1,recipe.count);
    reversed=reversed.split(recipe.new).join(recipe.old);
  }
  eq("driver/exact-reversal",reversed,old.slice(old.indexOf("def digest(")));
  eq("driver/three-stage-calls",(d.match(/h\.run_stage\(/g)||[]).length,3);
  ok("driver/foundation-identity-pinned",d.includes("control[\"dependencies\"][FOUNDATION] == FOUNDATION_IDENTITY"));
  ok("driver/exact-new-count",d.includes("h.NATIVE_PROCESSES == 3"));
  ok("driver/new-target-object-absent",d.includes('h.require(not obj.exists(), "New target object must be absent")'));
  ok("driver/no-old-route-symbols",!/\b(?:DIRECT_NATIVE|GENERIC|PREFIX|FORK_PARENTS|ADDED_BATCH)\b/.test(d));
  ok("driver/no-old-count-status",!d.includes("SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS"));
  ok("driver/same-object-replay",native(d).includes('[checker, "-v", current]'));
  ok("driver/runtime-before-and-after",d.split("h.validate_runtime(args, control)").length-1===2);
  ok("driver/failure-record-preservation",d.includes('"completed_records": records')&&d.includes('"accepted_modules": accepted'));
  const prep=f["prepare_packet.py"];
  ok("prepare/only-git-blob-source",prep.includes('"/git/blobs/" + git_blob'));
  ok("prepare/no-provider-proof-archive",!prep.includes("/actions/artifacts/"));
  ok("prepare/no-native-import",!/\bsubprocess\b|\bos\.system\b|\brun_stage\s*\(/.test(prep));
  ok("prepare/no-privileged-command",!/\bsudo\b|\bchown\b/.test(prep));
  ok("prepare/hosted-branch-and-repository",prep.includes('os.environ.get("GITHUB_ACTIONS") == "true"')&&prep.includes('os.environ.get("GITHUB_REF_NAME") == BRANCH')&&prep.includes('os.environ.get("GITHUB_REPOSITORY") == REPOSITORY'));
  ok("prepare/no-redirect-token-forwarding",prep.includes("class NoRedirect")&&prep.includes('raise ValueError("Unexpected redirect'));
  ok("prepare/three-suffixes",prep.includes('for suffix in [".lean", ".olean", ".trace"]:'));
  ok("prepare/pinned-size-sha-git",prep.includes('["bytes", "sha256", "git_blob"]'));
  ok("prepare/accepted-foundation-descriptor",prep.includes('descriptor["sha256"] == origin["accepted_identity"][identity_key]'));
  ok("prepare/fresh-output",prep.includes('require(not out.exists(),'));
  ok("prepare/create-only-copies",prep.includes('path.open("xb")'));
  ok("prepare/symlink-guard",prep.includes('p.is_symlink()'));
  ok("prepare/payload-hash-and-membership",prep.includes("args.expected_manifest")&&prep.includes('actual == set(manifest["files"]) | {"payload_manifest.json"}'));
  ok("prepare/expected-control",prep.includes('pin(control_raw)["sha256"] == args.expected_control'));
  ok("prepare/preserve-failure",prep.includes('"status": "FAILED"')&&prep.includes('"copied_git_blobs": completed'));
  const o=JSON.parse(f["FOUNDATION_ORIGIN.json"]);
  eq("foundation/original-carrier",o.carrier,"17b2cf7b36f12dc5536cda75ca7510ac842755c3");
  eq("foundation/accepted-map",o.accepted_identity,control.dependencies[foundation]);
  for(const [suffix,kind] of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
    eq("foundation/"+suffix+"/accepted",o.material[suffix].sha256,o.accepted_identity[kind]);
    eq("foundation/"+suffix+"/prepared",p.prepared_file_pins["work/P196/Foundations/LychrelDigitSums"+suffix],
       {bytes:o.material[suffix].bytes,sha256:o.material[suffix].sha256,git_blob:o.material[suffix].git_blob});
  }
  const w=f["workflow.template.yml"];
  ok("workflow/read-only-repository",w.includes("contents: read")&&!w.includes("contents: write"));
  ok("workflow/actions-read",w.includes("actions: read"));
  ok("workflow/no-persisted-checkout-credential",w.includes("persist-credentials: false"));
  ok("workflow/runtime-only-provider-artifact",(w.match(/\/actions\/artifacts\/(\d+)\/zip/g)||[]).join("")==="/actions/artifacts/17786433755/zip");
  ok("workflow/no-repository-publisher",!w.includes("publish_evidence.py")&&!/\bgit push\b|\bgh api\b/.test(w));
  eq("workflow/exact-two-narrow-setup-commands",w.split("\n").filter(x=>x.trim().startsWith("sudo ")).map(x=>x.trim()),
    ['sudo mkdir -p /workspace/scratch/ffba608bf883','sudo chown "$USER" /workspace/scratch/ffba608bf883']);
  ok("workflow/unchanged-checkout-action",w.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683"));
  ok("workflow/unchanged-artifact-action",w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
  ok("workflow/unchanged-job-budget",w.includes("timeout-minutes: 210"));
  ok("workflow/preflight-only",w.includes("--prepare-only"));
  eq("workflow/control-placeholder-count",(w.match(/__PREPARED_CONTROL_SHA256__/g)||[]).length,3);
  eq("workflow/manifest-placeholder-count",(w.match(/__PAYLOAD_MANIFEST_SHA256__/g)||[]).length,1);
  ok("workflow/upload-always",/name: Preserve every original[\s\S]*?if: always\(\)/.test(w));
  ok("workflow/failure-logs-preserved",["prepare.log","preflight.log","runtime.log","gate.log","job-outcomes.json"].every(x=>w.includes("r91-mirrored-inlet-"+x)));
  ok("workflow/no-unrelated-U4-execution",!/\bu4\b|swapped.r.four/i.test(w));
  ok("outcomes/no-acceptance-claim",f["save_job_outcomes.py"].includes('"canonical_acceptance_claimed": False'));
  ok("outcomes/no-overwrite",f["save_job_outcomes.py"].includes('output.open("x"'));
  return {schema:"p196-mirrored-inlet-author-static-checks-v1",status:"PASS_STATIC_TEXT_HASH_BINDINGS_NO_NATIVE",check_count:checks.length,checks,
    executions:{javascript_static_checks:true,python_ast:false,generated_preparer:false,generated_driver:false,lean:false,checker:false,old_native:0,ref_changes:0},
    limitations:["Python AST and YAML execution were not available during the workspace outage. Root performs independent controller review before publication or activation."]};
}
function verifyFrozenProposal(packet,H) {
  const files=Object.fromEntries(Object.entries(packet.files).map(([n,x])=>[n,x.content]));
  const derivation=JSON.parse(files["CONTROLLER_DERIVATION.json"]);
  const baseline={};
  for(const n of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"])
    baseline[n]={raw:packet.review_baseline[n].content,pin:{bytes:packet.review_baseline[n].bytes,sha256:packet.review_baseline[n].sha256,git_blob:packet.review_baseline[n].git_blob}};
  baseline["q16_reviewed_closure_gate.py"]={raw:packet.review_baseline.driver.content,pin:derivation.baseline_driver};
  const context={files,control_pin:packet.expected_prepared_control,prepared_file_pins:packet.prepared_file_pins,
    driver_derivation:{prefix_replacement:derivation.driver_prefix,changes:derivation.driver_replacements}};
  const staticResult=verifyProposal(context,baseline,H),checks=[];
  function ok(n,v){if(!v)throw Error(n);checks.push(n);}
  const manifest=JSON.parse(files["payload_manifest.json"]);
  for(const [n,x] of Object.entries(packet.files)){
    const b=H.utf8(x.content);
    ok("final-file/"+n+"/bytes",b.length===x.bytes);
    ok("final-file/"+n+"/sha256",H.sha256(b)===x.sha256);
    ok("final-file/"+n+"/git",H.gitBlob(b)===x.git_blob);
    if(n!=="payload_manifest.json")ok("final-manifest/"+n,manifest.files[n].bytes===x.bytes&&manifest.files[n].sha256===x.sha256);
  }
  ok("final-manifest/set",JSON.stringify(Object.keys(manifest.files).sort())===JSON.stringify(Object.keys(packet.files).filter(x=>x!=="payload_manifest.json").sort()));
  const rendered=files["workflow.template.yml"].split("__PAYLOAD_MANIFEST_SHA256__").join(packet.manifest.sha256).split("__PREPARED_CONTROL_SHA256__").join(packet.expected_prepared_control.sha256);
  ok("final-workflow/render",rendered===packet.workflow.content);
  ok("final-workflow/sha256",H.sha256(H.utf8(rendered))===packet.workflow.sha256);
  ok("final-workflow/git",H.gitBlob(H.utf8(rendered))===packet.workflow.git_blob);
  ok("final-scope/one-two-three-one-zero-two",JSON.stringify(packet.scope)===JSON.stringify({new_module_count:1,new_endpoint_count:2,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2}));
  return {static_result:staticResult,final_check_count:checks.length,final_checks:checks};
}

