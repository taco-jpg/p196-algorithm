(function reviewSourceData(input, H) {
  "use strict";
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (id, passed, details = null) => checks.push({id, passed: !!passed, details});
  const files=input.files, source=files["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"];
  const original=files["original/FailedR1.lean.txt"], audit=files["draft/FullTypeAudit.lean.txt"];
  const delta=JSON.parse(files["EXACT_SOURCE_DELTA.json"]), pt=JSON.parse(files["PUBLIC_TYPES.json"]);
  const prior=JSON.parse(files["history/GENUINE_R1_SOURCE_REVIEW.json"]);
  const priorControl=JSON.parse(files["history/GENUINE_R1_CONTROL_REVIEW.json"]);
  const mf=JSON.parse(files["authority/ACCEPTED_INPUTS43.json"]);
  const run=JSON.parse(files["original_failure/run.json"]), capture=JSON.parse(files["original_failure/ORIGINAL_FAILURE_CAPTURE.json"]);
  const packetRows=input.packet_tree.tree.filter(x=>x.type==="blob");
  const pins=Object.fromEntries(Object.entries(files).map(([p,s])=>[p,H.textPin(s)]));
  check("candidate.commit",input.commit.sha===input.candidate);
  check("candidate.tree",input.commit.tree.sha==="511a4f83397c795ebc8e187f56b8fc8f0aacef2e");
  check("candidate.sole_parent",eq(input.commit.parents.map(x=>x.sha),["5b3c2f7424cdb89b29cdf75cf77c613dcaf244b2"]));
  check("packet.nontruncated",input.packet_tree.truncated===false);
  check("packet.count15",packetRows.length===15 && Object.keys(files).length===15);
  check("packet.no_other_types",input.packet_tree.tree.every(x=>x.type==="blob" || x.type==="tree"));
  check("packet.complete_file_set",eq(packetRows.map(x=>x.path).sort(),Object.keys(files).sort()));
  for(const row of packetRows) {
    const pin=pins[row.path];
    check("body.bytes:"+row.path,pin.bytes===row.size,{actual:pin.bytes,expected:row.size});
    check("body.git_blob:"+row.path,pin.git_blob_sha1===row.sha);
    check("body.mode:"+row.path,row.mode==="100644");
    check("body.complete_readback:"+row.path,input.full_readbacks[row.path]===true);
  }
  const hexBytes = h=>Array.from({length:h.length/2},(_,i)=>parseInt(h.slice(2*i,2*i+2),16));
  function reconstructTree(rows,prefix="") {
    const entries=[], names=new Set();
    for(const r of rows) { const rel=r.path.slice(prefix.length); names.add(rel.split("/")[0]); }
    for(const name of names) {
      const exact=rows.find(x=>x.path===prefix+name);
      if(exact) entries.push({name,mode:"100644",sha:exact.sha,sort:name});
      else entries.push({name,mode:"40000",sha:reconstructTree(rows.filter(x=>x.path.startsWith(prefix+name+"/")),prefix+name+"/"),sort:name+"/"});
    }
    entries.sort((a,b)=>a.sort<b.sort?-1:a.sort>b.sort?1:0);
    const payload=[];
    for(const e of entries) payload.push(...H.utf8(e.mode+" "+e.name+"\0"),...hexBytes(e.sha));
    return H.sha1([...H.utf8("tree "+payload.length+"\0"),...payload]);
  }
  const reconstructedPacket=reconstructTree(packetRows);
  check("packet.whole_tree_hash",reconstructedPacket===input.packet_tree.sha,{computed:reconstructedPacket,actual:input.packet_tree.sha});
  for(const row of input.packet_tree.tree.filter(x=>x.type==="tree")) {
    const children=packetRows.filter(x=>x.path.startsWith(row.path+"/"));
    check("packet.child_tree:"+row.path,reconstructTree(children,row.path+"/")===row.sha && row.mode==="040000");
  }
  check("tree.root_to_research",input.root_tree.tree.find(x=>x.path==="research").sha===input.research_tree.sha);
  check("tree.research_to_checkpoints",input.research_tree.tree.find(x=>x.path==="checkpoints").sha===input.checkpoints_tree.sha);
  check("tree.checkpoints_to_packet",input.checkpoints_tree.tree.find(x=>x.path===input.root.split("/").at(-1)).sha===input.packet_tree.sha);
  check("tree.all_shallow_nontruncated",[input.root_tree,input.research_tree,input.checkpoints_tree].every(x=>x.truncated===false));
  check("compare.one_commit",input.compare.ahead_by===1 && input.compare.total_commits===1 && input.compare.status==="ahead");
  check("compare.exact15_additions",input.compare.files.length===15 && input.compare.files.every(x=>x.status==="added"&&x.filename.startsWith(input.root+"/")));
  check("compare.no_outside_edit",eq(input.compare.files.map(x=>x.filename.slice(input.root.length+1)).sort(),Object.keys(files).sort()));
  const bindings=JSON.parse(files["SOURCE_BINDINGS.json"]);
  check("source_bindings.count14",bindings.files.length===14);
  check("source_bindings.exact_set",eq(bindings.files.map(x=>x.path).sort(),Object.keys(files).filter(x=>x!=="SOURCE_BINDINGS.json").sort()));
  for(const row of bindings.files) for(const key of ["bytes","sha256","git_blob_sha1","mode"]) check("source_bindings."+key+":"+row.path,row[key]===pins[row.path][key]);
  check("source.expected_pin",pins["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"].bytes===32024 && pins["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"].sha256==="47864e415e128a6c41086f6c5785e248bb50a9e131e0046924e5174f3fa93c53");
  check("original.expected_pin",pins["original/FailedR1.lean.txt"].bytes===32087 && pins["original/FailedR1.lean.txt"].sha256==="d5fc96004c8c242e1d2358c24edfa62ecf94c0844f6bbc27606137a46f57c88a");
  check("audit.expected_pin",pins["draft/FullTypeAudit.lean.txt"].bytes===2476 && pins["draft/FullTypeAudit.lean.txt"].sha256==="44a82a759a9b1129a4cf940100816c4f5a61fbc7fde45c21fef08df776dafe71");
  check("delta.span_count3",delta.spans.length===3);
  check("delta.original_identity",eq(delta.original,pins["original/FailedR1.lean.txt"]));
  check("delta.repaired_identity",eq(delta.repaired,pins["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"]));
  check("delta.minus63bytes",delta.byte_difference===-63 && pins["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"].bytes-pins["original/FailedR1.lean.txt"].bytes===-63);
  let forward=original;
  const sequentialSpans=[];
  for(const sp of delta.spans) {
    check("delta.unique_old:"+sp.id,forward.split(sp.old).length-1===1);
    check("delta.current_text_offset:"+sp.id,forward.slice(sp.character_offset,sp.character_offset+sp.old.length)===sp.old);
    check("delta.old_identity:"+sp.id,eq(sp.old_identity,H.textPin(sp.old)));
    check("delta.new_identity:"+sp.id,eq(sp.new_identity,H.textPin(sp.new)));
    sequentialSpans.push({...sp,original_character_offset:original.indexOf(sp.old),offset_convention:"Current text immediately before this ordered substitution"});
    forward=forward.slice(0,sp.character_offset)+sp.new+forward.slice(sp.character_offset+sp.old.length);
  }
  check("delta.whole_forward",forward===source);
  let inverse=source;
  for(const sp of [...delta.spans].reverse()) {
    check("delta.reverse_current_text_offset:"+sp.id,inverse.slice(sp.character_offset,sp.character_offset+sp.new.length)===sp.new);
    inverse=inverse.slice(0,sp.character_offset)+sp.old+inverse.slice(sp.character_offset+sp.new.length);
  }
  check("delta.whole_inverse",inverse===original);
  check("delta.exact_commands",eq(delta.spans.map(x=>x.new),["    dsimp only [rRow, lowTen] at h","    dsimp only [qRow, lowTen] at h","    dsimp only [qRow, lowTen] at h"]));
  const starts = text=>[...text.matchAll(/^(?:private )?(?:theorem|def|structure|instance)\b.*$/gm)].map(m=>({offset:m.index,line:m[0]}));
  const decompose = text=>starts(text).map((x,i,all)=>{
    const end=i+1<all.length?all[i+1].offset:text.length, block=text.slice(x.offset,end);
    const structure=/^(?:private )?structure\b/.test(x.line);
    const split=structure?block.length:block.indexOf(":=");
    return {index:i,line:x.line,header:structure?block:block.slice(0,split),block,offset:x.offset,end};
  });
  const od=decompose(original),nd=decompose(source);
  check("declarations.count48",od.length===48 && nd.length===48);
  check("declarations.structures2",nd.filter(x=>/^(?:private )?structure\b/.test(x.line)).length===2);
  check("declarations.public_endpoint1",nd.filter(x=>/^theorem /.test(x.line)).length===1);
  for(let i=0;i<nd.length;i++){
    check("declaration.header:"+i,nd[i].header===od[i].header,{name:nd[i].line});
    if(!nd[i].line.startsWith("private theorem physical_eleventh")) check("declaration.whole_unchanged:"+i,nd[i].block===od[i].block);
  }
  const p0=original.indexOf("private theorem physical_eleventh"), p1=source.indexOf("private theorem physical_eleventh");
  const q0=original.indexOf("private theorem actual_growing_adjacent"), q1=source.indexOf("private theorem actual_growing_adjacent");
  check("proof.outside_private_prefix",original.slice(0,p0)===source.slice(0,p1));
  check("proof.outside_private_suffix",original.slice(q0)===source.slice(q1));
  check("proof.edits_only_private_body",delta.spans.every(x=>original.indexOf(x.old)>p0 && original.indexOf(x.old)<q0));
  const pub=source.indexOf("theorem actual196_"),oldpub=original.indexOf("theorem actual196_");
  check("proof.complete_public_suffix",source.slice(pub)===original.slice(oldpub));
  check("proof.r_equality_transport_preserved",source.includes("dsimp only [rRow, lowTen] at h\n    exact h.trans (ten_bit_one _ hTcutBound)"));
  check("proof.q_equality_symmetry_preserved",(source.match(/dsimp only \[qRow, lowTen\] at h\n    exact h\.symm/g)||[]).length===2);
  check("proof.prior_modulo_correction_preserved",source.includes("rw [hQLow9, hQDelay8, Nat.add_zero, Nat.add_zero,\n      Nat.mod_eq_of_lt"));
  check("proof.no_forbidden_tokens",!/\b(sorry|admit|axiom|native_decide)\b/.test(source));
  check("proof.options_unchanged",eq(source.match(/^set_option .*$/gm),original.match(/^set_option .*$/gm)));
  check("proof.limits_exact",source.includes("set_option maxRecDepth 1024\nset_option maxHeartbeats 8000000"));
  check("proof.imports_unchanged",eq(source.match(/^import .*$/gm),original.match(/^import .*$/gm)));
  check("proof.finite_prefix_exact",source.slice(0,p1)===original.slice(0,p0));
  check("proof.finite_certificates8_retained",(source.match(/^private theorem row_(?:11|12|13|14|15|16|17|18) : rowCheck \d+ = true := by\n  rfl/gm)||[]).length===8);
  check("public.source_complete_type_present",source.includes(pt.full_type+" := by"));
  check("public.literal_audit_present",audit.includes("example\n"+pt.full_literal_type+" :="));
  check("public.audit_text_exact",pt.full_audit_text===audit && prior.full_audit_text===audit);
  check("public.telescope_present",source.includes("\n"+pt.public_telescope+" :\n") && audit.includes("\n"+pt.public_telescope+" :\n"));
  for(const field of ["module","endpoint","original_binders","original_premises","new_premises","public_telescope","full_type","full_literal_type","full_audit_text","literal_support","exact_source_scope","scope"]) check("public.prior_field:"+field,eq(pt[field],prior[field]));
  check("public.original17_14_no_new",pt.original_binders===17&&pt.original_premises===14&&pt.new_premises===0&&pt.conclusion_implications===5);
  const binders=[];let depth=0,start=0;
  for(let i=0;i<pt.public_telescope.length;i++){const c=pt.public_telescope[i];if(c==="("){if(depth===0)start=i;depth++;}else if(c===")"){depth--;if(depth===0)binders.push(pt.public_telescope.slice(start,i+1));}}
  check("public.actual_binder_count17",binders.length===17);
  check("public.actual_premise_names",eq(binders.map(b=>b.match(/^\((\w+)/)[1]),["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  const tupleRE=/\((\d+), (\d+), (\d+), (\d+)\)/g;
  const tuples=text=>[...text.matchAll(tupleRE)].map(m=>m.slice(1).map(Number));
  const sourceTuples=tuples(source.slice(source.indexOf("def eleventhRows"),source.indexOf("def SeventeenEleventhSupport")));
  const auditTuples=tuples(audit);
  check("public.literal33_exact",sourceTuples.length===33&&eq(sourceTuples,pt.literal_support)&&eq(auditTuples,pt.literal_support));
  for(let i=0;i<33;i++)check("public.tuple:"+i,eq(sourceTuples[i],prior.literal_support[i]));
  check("public.predicate_full",source.includes("  (u, q9, q10, k) ∈ eleventhRows ∧ u ≠ 15 ∧\n    (u = 17 → q9 = 4 → q10 = 9 → k = 1)"));
  check("authority.genuine_prior_review_complete",input.genuine_prior_review===files["history/GENUINE_R1_SOURCE_REVIEW.json"]);
  check("authority.prior_review_status",prior.status==="PASS_ELEVENTH43_PROJECTION_NORMALIZATION_SOURCE_REVIEW_UNCOMPILED");
  check("authority.prior_source_pin",prior.source.sha256===pins["original/FailedR1.lean.txt"].sha256&&prior.source.bytes===32087);
  check("authority.prior_audit_pin",prior.audit.sha256===pins["draft/FullTypeAudit.lean.txt"].sha256&&prior.audit.bytes===2476);
  check("authority.original_control_body",input.genuine_native_control===files["history/GENUINE_R1_CONTROL_REVIEW.json"]);
  check("authority.manifest_genuine_pin",pins["authority/ACCEPTED_INPUTS43.json"].sha256===input.native_closure.sha256 && input.native_closure.expected_import_count===43);
  check("authority.prior_control_manifest_pin",priorControl.approved_immutable_input_sha256["accepted_imports.json"]===pins["authority/ACCEPTED_INPUTS43.json"].sha256);
  check("authority.prior_source_manifest_pin",prior.preservation.accepted43_manifest_sha256===pins["authority/ACCEPTED_INPUTS43.json"].sha256);
  check("authority.exact43_imports",mf.imports.length===43&&new Set(mf.imports.map(x=>x.module)).size===43);
  const known=new Set(mf.imports.map(x=>x.module)),std=new Set(mf.standard_imports);
  check("authority.closed_old43",mf.imports.every(x=>x.imports.every(d=>known.has(d)||std.has(d))));
  check("authority.target_import_root",eq(mf.accepted_roots,["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen"])&&mf.pending_roots.length===0);
  const selected=source.match(/^import (.*)$/m)[1];
  check("authority.selected_import_admitted",known.has(selected));
  check("authority.reuse_only",mf.old_source_compilations===0&&mf.old_replays===0&&mf.canonical_key_updates===0);
  for(const row of mf.imports){
    const objectPath=row.module.replaceAll(".","/")+".olean";
    check("authority.original_object_snapshot:"+row.module,run.accepted_import_snapshot[objectPath]===row.object.sha256);
    check("authority.original_link_object:"+row.module,run.accepted_import_links[objectPath].object_sha256===row.object.sha256);
    check("authority.pinned_source_object:"+row.module,Number.isSafeInteger(row.source.bytes)&&row.source.bytes>0&&/^[0-9a-f]{64}$/.test(row.source.sha256)&&Number.isSafeInteger(row.object.bytes)&&row.object.bytes>0&&/^[0-9a-f]{64}$/.test(row.object.sha256));
  }
  const projectionMap={
    "original/FailedR1.lean.txt":"r64-eight17-eleventh-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenEleventhSupport.lean",
    "draft/FullTypeAudit.lean.txt":"r64-eight17-eleventh-native/lean/Audits/OuterElevenTenEightSeventeenEleventhSupport.lean",
    "original_failure/compile.log":"r64-eight17-eleventh-native/evidence/OuterElevenTenEightSeventeenEleventhSupport.compile.log",
    "original_failure/run.json":"r64-eight17-eleventh-native/evidence/run.json"
  };
  for(const [local,projected] of Object.entries(projectionMap))check("failure.original_projected_body:"+local,files[local]===input.projected_originals[projected]);
  check("failure.capture_exact_original",input.original_capture===files["original_failure/ORIGINAL_FAILURE_CAPTURE.json"]);
  check("failure.identity",capture.run_id===51908317653&&capture.job_id===160487508690&&capture.attempt===1&&capture.head==="d45d080445969b24ee98dd98093ce29f8d23133b");
  check("failure.source_commit",run.source_commit===capture.head);
  check("failure.one_failed_compile",run.status==="failed"&&run.stages.length===1&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1&&run.stages[0].status==="failed");
  check("failure.duration_exact",run.stages[0].seconds===27.236916927999914);
  check("failure.zero_targets",run.targets.length===0&&run.native_processes_started===1);
  check("failure.zero_old_proofs",run.old_source_compilations===0&&run.old_replays===0);
  const post=run.stages[0].postcheck;
  check("failure.postchecks_passed",post.status==="passed"&&post.accepted_import_count===43&&post.actual_link_count===43&&post.failures.length===0&&post.mode_failures.length===0);
  check("failure.old_objects_preserved",post.restored_objects.status==="passed"&&post.restored_objects.count===43&&Object.keys(post.new_object_hashes).length===0);
  check("failure.runtime_preserved",post.runtime.status==="passed"&&post.runtime.actual_entries===5151&&post.runtime.declared_records===5145&&post.runtime.expected_records_sha256===post.runtime.actual_records_sha256&&post.runtime.missing.length===0&&post.runtime.extra.length===0&&post.runtime.changed.length===0);
  const log=files["original_failure/compile.log"];
  check("failure.log_pin",H.textPin(log).bytes===2193&&H.textPin(log).sha256==="90f4642106f7a6896ef8a3f27158b148249df7f6750b748e82cb378b2ce2cae2");
  check("failure.exact3_error_lines",eq([...log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1])),[552,558,563]));
  check("failure.all_change_errors",(log.match(/'change' tactic failed/g)||[]).length===3);
  check("failure.recovery_sorry_rejected",log.includes("sorryAx")&&capture.diagnosis.failed_recovery_sorryAx_rejected===true);
  check("failure.no_new_zip_custody_claim",capture.original_artifact.status==="UNACQUIRED_PENDING_REVIEWED_DATA_ONLY_COLLECTOR"&&capture.original_artifact.whole_zip_custody_complete===false);
  check("failure.original_request_counts",capture.original_joblog.acquisition_requests===1&&capture.original_artifact.original_acquisition_requests===0);
  const status=JSON.parse(files["STATUS.json"]);
  check("status.uncompiled",status.actual_Lean_compilation===false&&status.official_replay===false&&status.literal_audit_execution===false&&status.independent_review===false);
  check("status.no_new_actions",Object.values(status.actions).every(x=>x===0));
  const failed=checks.filter(x=>!x.passed);
  return {
    schema:1,kind:"INDEPENDENT_SOURCE_DATA_CHECKS_NOT_LEAN_EXECUTION",status:failed.length?"FAIL":"PASS",
    count:checks.length,passed:checks.length-failed.length,failed,
    all_checks:checks,computed:{
      source:pins["draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt"],
      audit:pins["draft/FullTypeAudit.lean.txt"],all15_body_bindings:pins,
      packet_tree:reconstructedPacket,complete_public_suffix:H.textPin(source.slice(pub)),
      declaration_headers:nd.map(x=>({name:x.line,header:x.header,identity:H.textPin(x.header)})),
      sequential_spans:sequentialSpans,public_binders:binders,
      original_compile:{run:capture.run_id,job:capture.job_id,seconds:run.stages[0].seconds,exit:run.stages[0].returncode},
      model_or_theorem_evaluation:false
    }
  };
})
