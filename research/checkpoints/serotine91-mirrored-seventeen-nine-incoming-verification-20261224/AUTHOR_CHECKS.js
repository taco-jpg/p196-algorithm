function verifyE17R2(H,inputs,built) {
 const checks=[],P=s=>H.pinText(s),J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b);
 const require=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const baseline=JSON.parse(inputs.baseline_raw),packet=JSON.parse(inputs.source_packet_raw),review=JSON.parse(inputs.delta_review_raw);
 const baselineReview=JSON.parse(inputs.baseline_controller_review_raw),files=built.files,facts=built.facts;
 const module=facts.module,short=facts.short,prefix="targets/"+short+"/",spec=JSON.parse(files["input.json"]),row=spec.modules[0];
 const oldPacketRaw=packet.files["context/ORIGINAL_SOURCE_PACKET.json"].content,oldReviewRaw=packet.files["context/ORIGINAL_FULL_SOURCE_REVIEW.json"].content;
 const oldPacket=JSON.parse(oldPacketRaw),oldReview=JSON.parse(oldReviewRaw),source=files["sources/"+short+".lean.txt"],audit=files[row.audit_path];
 require("exact original controller identity",P(inputs.baseline_raw).git_blob==="f2c3b5c41877fffa713976499c500ff7a3736a8b");
 require("exact current source packet identity",P(inputs.source_packet_raw).git_blob==="2eccd41c8d283026e1e178e7df7234489f23df69");
 require("exact current independent delta report",P(inputs.delta_review_raw).git_blob==="707b59d016c8945aeaca66fa96cb15b68009a7e2");
 require("exact original independent controller report",P(inputs.baseline_controller_review_raw).git_blob==="ecdb5d1bfaf8725c41e8f2b9ffabaa09a78beb74");
 require("original controller 1245 passing checks",baselineReview.check_count===1245&&baselineReview.checks.length===1245&&baselineReview.all_checks_pass===true&&baselineReview.checks.every(x=>x.pass===true));
 require("original controller review binds exact proposal and payload",baselineReview.packet.git_blob===P(inputs.baseline_raw).git_blob&&baselineReview.payload_tree===baseline.computed_payload_tree);
 for(const [path,f] of Object.entries(baseline.files)){
  require("original controller leaf "+path,eq(P(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
  const current=files[path]===f.content,retained=files[built.history_prefix+path]===f.content;
  require("original controller body retained "+path,current||retained);
 }
 require("original complete 159-leaf tree",Object.keys(baseline.files).length===159&&H.computeGitTrees(Object.fromEntries(Object.entries(baseline.files).map(([p,f])=>[p,P(f.content)]))).root==="074efddc79eb475b8bd2b095fee7fb2c09701cbc");
 for(const [path,f] of Object.entries(packet.files))require("current source packet leaf "+path,eq(P(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
 const originalInput=JSON.parse(baseline.files["input.json"].content),oldRow=originalInput.modules[0];
 require("current source bytes exact",eq(P(source),packet.source)&&eq(P(source),review.source)&&P(source).bytes===13915);
 require("source packet body exact",source===packet.files[short+".lean.txt"].content);
 require("audit current original and review byte-exact",audit===baseline.files[row.audit_path].content&&audit===review.full_audit&&audit===oldReview.full_audit&&eq(P(audit),review.audit)&&P(audit).bytes===3630);
 const inserted="  all_goals unfold MirroredSeventeenRows\n",oldSource=oldPacket.files[short+".lean.txt"].content;
 require("source sole one-line inverse",source.split(inserted).length===2&&source.replace(inserted,"")===oldSource&&P(source).bytes-P(oldSource).bytes===41);
 require("current source direct Foundation-only import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
 require("current source no added proof placeholder",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
 require("original full source authority 210 plus 17",oldReview.check_count===210&&oldReview.checks.length===210&&oldReview.checks.every(x=>x.pass===true)&&oldReview.all_checks_pass===true&&oldReview.mathematical_finding_count===17&&oldReview.findings.length===17);
 require("original full source authority status",oldReview.status==="PASS_INDEPENDENT_SOURCE_API_REVIEW_CURRENT_R1_NATIVE_PENDING"&&oldReview.reviewer==="/root/support_witness_lean"&&oldReview.source_author==="/root"&&oldReview.source_correction_requested===false);
 require("original source review bytes and packet",eq(oldReview.source,P(oldSource))&&eq(oldReview.audit,P(audit))&&eq(oldReview.packet,P(oldPacketRaw)));
 require("current delta review 74 plus 8",review.check_count===74&&review.checks.length===74&&review.checks.every(x=>x.pass===true)&&review.all_checks_pass===true&&review.finding_count===8&&review.findings.length===8);
 require("current delta status and independent author roles",review.status==="PASS_INDEPENDENT_EXACT_SOURCE_DELTA_API_REVIEW_NATIVE_PENDING"&&review.reviewer==="/root/support_witness_lean"&&review.source_author==="/root");
 require("current and original review bind same module and endpoints",review.module===module&&oldReview.module===module&&eq(review.endpoints,row.endpoints)&&eq(oldReview.endpoints,row.endpoints));
 for(const key of ["bytes","sha256","git_blob"])require("delta binds original full review "+key,review.original_full_source_review[key]===P(oldReviewRaw)[key]);
 require("delta binds original packet/source/audit",eq(review.original_full_source_review.packet,P(oldPacketRaw))&&eq(review.original_full_source_review.source,P(oldSource))&&eq(review.original_full_source_review.audit,P(audit)));
 require("public full type and expanded example unchanged",review.full_endpoint_type===oldReview.full_endpoint_type+"\n"&&review.full_expanded_example===oldReview.full_expanded_example&&eq(review.public_arguments,oldReview.public_arguments)&&review.public_arguments.length===33);
 require("delta describes exact one insertion",review.delta.inserted_line===inserted&&review.delta.added_bytes===41&&review.delta.occurrences===1&&review.delta.changed_declaration==="scalar_mirrored_seven_rows");
 for(const key of ["public_statement_changed","public_proof_changed","full_audit_changed"])require("current delta leaves "+key,review.delta[key]===false);
 for(const [label,r] of [["current",review],["original",oldReview]])
  for(const key of ["lean_invocations","checker_invocations","old_native_invocations","new_native_invocations","provider_original_acquisitions","ref_mutations"])require(label+" source review zero "+key,r.execution[key]===0);
 const md=JSON.parse(files[prefix+"ENDPOINTS.json"]),oldMd=JSON.parse(baseline.files[prefix+"ENDPOINTS.json"].content);
 for(const key of ["schema","module","imports","endpoints","audit_header","type_examples","audit_layout","audit_query_order","audit"])require("unchanged full1 metadata "+key,eq(md[key],oldMd[key]));
 require("derived metadata source exact",eq(md.source,P(source)));
 require("metadata exact current and original authorities",eq(md.metadata_origin,{kind:"EXACT_UNCHANGED_FULL1_AUDIT_ORIGINAL_REVIEW_AND_R2_DELTA",source_packet:P(inputs.source_packet_raw),independent_source_review:P(inputs.delta_review_raw),original_source_packet:P(oldPacketRaw),original_full_source_review:P(oldReviewRaw),full_example_field:"full_expanded_example",full_audit_field:"full_audit"}));
 const rendered=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(x=>"#print axioms "+x+"\n").join("");
 require("complete literal audit renderer exact",rendered===audit&&row.endpoints.length===1&&row.type_examples.length===1);
 require("independent review full1 renderer exact",audit===oldMd.audit_header+review.full_expanded_example+"\n"+review.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 require("literal endpoint and print name remain identical",eq(row.endpoints,oldRow.endpoints)&&eq(row.audit_print_names,row.endpoints));
 require("input changed only current source identity and authority",eq({...row,source_bytes:oldRow.source_bytes,source_sha256:oldRow.source_sha256,source_origin:oldRow.source_origin},oldRow));
 for(const key of Object.keys(originalInput).filter(x=>!["modules","source_origins"].includes(x)))require("unchanged original input section "+key,eq(spec[key],originalInput[key]));
 require("single new full1 and sole old Foundation closure",spec.modules.length===1&&Object.keys(spec.dependencies).length===1&&eq(Object.keys(spec.dependencies),["P196.Foundations.LychrelDigitSums"])&&eq(spec.scope,{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2}));
 require("source authority original commit null",row.original_source_commit===null&&row.source_origin.source_owner_commit===null);
 require("same exact source origins map",eq(spec.source_origins[module],row.source_origin)&&row.source_origin.packet_blob===P(inputs.source_packet_raw).git_blob&&row.source_origin.review_blob===P(inputs.delta_review_raw).git_blob&&row.source_origin.original_full_review_blob===P(oldReviewRaw).git_blob);
 const perPath={};
 for(const r of built.recipes)(perPath[r.path]??=[]).push(r);
 for(const [path,recipes] of Object.entries(perPath)){
  let forward=baseline.files[path].content;
  for(const [i,r] of recipes.entries()){
   require("recipe current input "+path+" "+i,eq(P(forward),r.input)&&forward.split(r.before).length===2);
   forward=forward.replace(r.before,r.after);require("recipe output "+path+" "+i,eq(P(forward),r.output));
  }
  require("whole forward reconstruction "+path,forward===files[path]);
  let reverse=files[path];
  for(const [i,r] of [...recipes].reverse().entries()){
   require("inverse exact once "+path+" "+i,reverse.split(r.after).length===2);
   reverse=reverse.replace(r.after,r.before);
  }
  require("whole inverse reconstruction "+path,reverse===baseline.files[path].content);
 }
 require("exact narrow seven native-controller recipes",built.recipes.filter(x=>x.path.endsWith(".py")).length===7&&perPath[baseline.driver].length===2&&perPath[baseline.preparer].length===5);
 require("one data-only simulation recipe",perPath["reproduce_preparation.js"].length===1);
 function functions(code){const matches=[...code.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)],out={};for(let i=0;i<matches.length;i++){const end=i+1<matches.length?matches[i+1].index:code.length;out[matches[i][1]]=code.slice(matches[i].index,end).trimEnd()+"\n";}return out;}
 const preserved=[];
 for(const path of [baseline.driver,baseline.preparer]){
  const oldFunctions=functions(baseline.files[path].content),current=functions(files[path]);
  require("unchanged function membership "+path,eq(Object.keys(current),Object.keys(oldFunctions)));
  for(const [name,body] of Object.entries(oldFunctions)){
   if(path===baseline.preparer&&name==="main")continue;
   require("unchanged function "+path+" "+name,current[name]===body);preserved.push({file:path,name,pin:P(body)});
  }
 }
 for(const path of ["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json","export_console_evidence.py","save_job_outcomes.py","workflow.template.yml"])require("unchanged entire protected body "+path,files[path]===baseline.files[path].content);
 const engine=files["successor_gate.py"],gate=files[baseline.driver],prep=files[baseline.preparer];
 const runStage=functions(engine).run_stage;
 require("accepted run_stage 2118 exact",eq(P(runStage),baseline.preserved_native.run_stage));
 const ns=gate.indexOf('            records.append(h.run_stage("compile"'),ne=gate.indexOf("            axioms = h.parse_axioms",ns),native=gate.slice(ns,ne);
 require("actual native three-stage block 686 exact",ns>0&&ne>ns&&eq(P(native),baseline.preserved_native.native_stage_block));
 require("whole accepted engine 29007 exact",eq(P(engine),baseline.preserved_native.successor_gate));
 require("same runtime and fixed limits",engine.includes("MEMORY = 8 * 1024**3")&&engine.includes("SECONDS = 1200")&&engine.includes("ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}")&&gate.includes('LEAN_NUM_THREADS="1"')&&source.includes("set_option maxHeartbeats 4000000"));
 for(const guard of ['"All frozen sources and imports are required"','"Packet member set mismatch"','"Old dependencies must not execute"','"Only the exact accepted Foundation may be staged"','"Exactly three new native proof stages required"'])require("preserved driver guard "+guard,gate.includes(guard));
 require("strict payload membership preserved",prep.includes("==set(manifest['files'])|{'payload_manifest.json'}"));
 require("data-only preparer engine native counter guard",prep.includes("require(engine.NATIVE_PROCESSES==0,'Data validation cannot execute native')"));
 require("both source review guards present",prep.includes("original_review['check_count']==210")&&prep.includes("original_review['mathematical_finding_count']==17")&&prep.includes("review['check_count']==74")&&prep.includes("review['finding_count']==8"));
 require("source inverse is checked in actual preparer",prep.includes("source.decode().replace(inserted,'',1)==original_source.decode()"));
 require("current review extra provenance copied",prep.includes("('SOURCE_PACKET.json','ENDPOINTS.json','support_source_review.json','original_full_source_review.json')"));
 const failureManifest=JSON.parse(inputs.failure_files["MANIFEST.json"].content),failure=JSON.parse(inputs.failure_files["FAILURE.json"].content);
 require("all 32 original custody files present",Object.keys(inputs.failure_files).length===32&&Object.keys(failureManifest.files).length===31);
 for(const [path,f] of Object.entries(inputs.failure_files)){
  require("actual original custody identity "+path,eq(P(f.content),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
  require("actual original custody body preserved "+path,files[built.failure_prefix+path]===f.content);
  if(path!=="MANIFEST.json")require("actual original custody manifest binding "+path,eq(failureManifest.files[path],P(f.content)));
 }
 require("exact original candidate/run/job",failure.source_candidate==="dc3228a793e6d297925c73be0557c37d8326ec10"&&failure.run===51940486598&&failure.job===160589671444&&failure.attempt===1);
 require("original compile remains failure not acceptance",failure.compile.exit_code===1&&failure.compile.status==="FAIL"&&failure.compile.seconds===3.9245407119999527);
 require("original compile binds old source and unchanged audit",failure.compile.source_sha256===P(oldSource).sha256&&failure.compile.audit_source_sha256===P(audit).sha256);
 require("original seven exact diagnostic positions preserved",failure.diagnostics.length===7&&failure.diagnostics.every(x=>x.line===126&&x.column===29));
 require("original log exact",P(inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-run/modules/00-"+short+"/evidence/compile.log"].content).sha256===failure.compile.log_sha256);
 require("original root and decoder check counts preserved",failureManifest.root_checks===54&&failureManifest.decoder_checks===258);
 require("seven explicit absent members preserved",Object.keys(failureManifest.explicit_absent_members).length===7&&Object.values(failureManifest.explicit_absent_members).every(x=>x.status==="ABSENT"));
 require("original provider intake closed",failure.original_intake.log===1&&failure.original_intake.archive===0&&failure.original_intake.status==="CLOSED");
 const actualControl=inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/control.json"].content;
 const actualCopy=inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-prepare/packet/provenance/FOUNDATION_COPY_RECEIPT.json"].content;
 require("actual original prepared control is exact reviewed preview",actualControl===baseline.expected_prepared_control.content&&eq(P(actualControl),{bytes:baseline.expected_prepared_control.bytes,sha256:baseline.expected_prepared_control.sha256,git_blob:baseline.expected_prepared_control.git_blob}));
 require("actual original Foundation copy receipt exact",eq(P(actualCopy),baseline.expected_foundation_copy_receipt)&&P(actualCopy).bytes===893);
 const actualRunControl=inputs.failure_files["original/r91-mirrored-seventeen-nine-incoming-run/control.json"].content;
 require("original prepared and run controls have identical JSON values",eq(JSON.parse(actualControl),JSON.parse(actualRunControl)));
 require("actual baseline dependency map equals current",eq(JSON.parse(actualControl).dependencies,spec.dependencies));
 require("required primary is actual failure commit",facts.required_primary_parent==="d98927d625282d8a49329ebec7c886810a0fb6eb");
 require("existing branch expected head is actual failed candidate",facts.expected_failed_branch_head==="dc3228a793e6d297925c73be0557c37d8326ec10"&&facts.branch===baseline.branch);
 const template=files["workflow.template.yml"];
 for(const fragment of ["contents: read","actions: read","shell: bash","cancel-in-progress: false","timeout-minutes: 210","actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","actions/artifacts/17786433755/zip","sudo mkdir -p /workspace/scratch/ffba608bf883",'sudo chown "$USER" /workspace/scratch/ffba608bf883'])require("unchanged workflow guard "+fragment,template.includes(fragment));
 require("workflow exact expected placeholder multiplicities",template.split("__PAYLOAD_MANIFEST_SHA256__").length===2&&template.split("__PREPARED_CONTROL_SHA256__").length===4);
 require("all current file paths safe",Object.keys(files).every(p=>p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x==="."||x===".."||x==="")));
 const findings=[
  "The retry source adds one 41-byte unfolding line in the original private scalar classifier; all public statements, public proof bytes and the literal full1 audit remain unchanged.",
  "The exact original full source review (210 checks and 17 findings) and current independent delta review (74 checks and 8 findings) are both enforced by the actual preparer.",
  "The current delta report serializes its full_endpoint_type with one terminal LF, while the original report omits that LF. This precise documentary difference is checked explicitly; the actual public source and expanded audit are byte-identical.",
  "Seven reversible Python substitutions change only two driver authority literals and five preparer authority/provenance clauses. The complete driver main function is unchanged.",
  "The old accepted Foundation source/object/trace descriptors, native stage block, complete engine, run_stage, parser, runtime hydrator, resource limits and workflow template retain exact baseline bytes.",
  "All 159 original controller bodies remain current or exact history copies. All 32 actual original failure-custody files are preserved with seven absent statuses; original provider acquisition is not repeated.",
  "The actual 10046-byte original prepared control equals the original reviewed preview. The run control has the same JSON values despite ASCII-escaped serialization.",
  "Prepared staging is data-only text/pin simulation. No new object exists or is fabricated; the next compile, same-object replay and full audit remain exclusively Root-owned.",
  "Independent controller review and activation metadata must remain outside the strict payload directory.",
  "The required primary is the actual failure-custody commit d98927d6; the existing branch head must still equal dc3228 before Root's nonforce activation.",
  "No performance, compilation, replay, audit, canonical acceptance or native success claim is made for the repaired source."
 ];
 return {schema:"p196-e17-r2-author-controller-checks-v1",status:"PASS_EXACT_SOURCE_REVIEW_FAILURE_AND_CONTROLLER_DELTA_STATIC_CHECKS",
  controller_author:"/root/verification_route",independent_controller_review:false,source_author:"/root",source_independent_reviewer:"/root/support_witness_lean",
  baseline:P(inputs.baseline_raw),source_packet:P(inputs.source_packet_raw),source_delta_review:P(inputs.delta_review_raw),original_full_source_review:P(oldReviewRaw),
  source:P(source),audit:P(audit),scope:spec.scope,recipe_count:built.recipes.length,native_controller_recipes:7,data_only_simulation_recipes:1,
  preserved_functions:preserved,native_stage_block:P(native),run_stage:P(runStage),complete_engine:P(engine),
  original_failure_commit:facts.required_primary_parent,original_candidate:facts.expected_failed_branch_head,original_run:51940486598,
  original_custody_files:32,original_absent_members:7,original_provider_intake:{log:1,archive:0,status:"CLOSED"},
  checks_passed:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,
  execution:{pure_javascript_executed:true,generated_python_executed:false,python_ast_executed:false,host_executed:false,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,ref_mutations:0},
  limitations:["The controller has not executed. Static exact-text reconstruction and data-only preparation simulation require Root's independent final review before activation.","Already-approved Foundation binary descriptors are reused without reacquiring or recomputing their old object."]};
}
