function verifyTwelfthZeroRepair({files:F, evidence:A}, H) {
  const checks=[];
  const C=(id,passed,details)=>checks.push({id,passed:!!passed,...(details===undefined?{}:{details})});
  const J=p=>{if(typeof F[p]!=="string")throw Error("missing complete input "+p);return JSON.parse(F[p]);};
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=s=>H.fingerprint(s);
  const core=r=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode});
  const P="historical/prior_four_source_repair/";
  const cfg={commit:"843d9f45c944cba4fdb0f9b76717e162a21fe8a8",tree:"9df093c1f89fb33ffd674071c8bf359f3f0073fb",parent:"87dc73741b099fce440942de0d965b8fc39a5bcc",root:"research/checkpoints/f86-eight18-twelfth-zero-quotient-index-repair-source-20261225",packet:"fdf9681d77adced94c7adfad713e76e01254f05f"};
  const manifest=J("SOURCE_MANIFEST.json"),rows=[...manifest.rows,{path:"SOURCE_MANIFEST.json",...fp(F["SOURCE_MANIFEST.json"])}].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const M=new Map(rows.map(r=>[r.path,r])), actual=new Map(A.current_packet.tree.map(r=>[r.path,r]));
  C("current_row_count",rows.length===176 && M.size===176);
  C("current_total_bytes",rows.reduce((n,r)=>n+r.bytes,0)===7124698);
  C("all_regular_safe_paths",rows.every(r=>r.mode==="100644" && !r.path.startsWith("/") && r.path.split("/").every(x=>x&&x!=="."&&x!=="..")));
  C("raw_current_commit",A.current_raw.sha===cfg.commit && A.current_raw.tree.sha===cfg.tree && eq(A.current_raw.parents.map(p=>p.sha),[cfg.parent]));
  C("actual_packet_complete",A.current_packet.sha===cfg.packet && A.current_packet.truncated===false && A.current_packet.tree.length===214);
  C("actual_blob_count",A.current_packet.tree.filter(r=>r.type==="blob").length===176);
  for(const r of rows) {
    const a=actual.get(r.path);
    C("git_leaf/"+r.path,!!a&&a.type==="blob"&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);
  }
  const built=H.buildGitTree(rows,H);
  C("reconstructed_current_packet",built.sha===cfg.packet&&built.blob_count===176);
  for(const t of built.trees.filter(t=>t.path!==""))C("git_directory/"+t.path,actual.get(t.path)?.type==="tree"&&actual.get(t.path)?.sha===t.sha);
  C("root_attachment",A.root_tree.sha===cfg.tree&&A.root_tree.tree.find(r=>r.path==="research")?.sha===A.research_tree.sha);
  C("research_attachment",A.research_tree.tree.find(r=>r.path==="checkpoints")?.sha===A.checkpoints_tree.sha);
  C("packet_attachment",A.checkpoints_tree.tree.find(r=>r.path===cfg.root.split("/").pop())?.sha===cfg.packet);
  C("attachment_trees_complete",[A.root_tree,A.research_tree,A.checkpoints_tree].every(t=>t.truncated===false));
  const changes=A.current_normal.files;
  C("exact_early_delta_count",changes.length===164&&changes.filter(c=>c.status==="added").length===162&&changes.filter(c=>c.status==="modified").length===2);
  C("no_outside_mutations",changes.every(c=>c.filename.startsWith(cfg.root+"/")&&["added","modified"].includes(c.status)));
  C("only_two_metadata_replacements",eq(changes.filter(c=>c.status==="modified").map(c=>c.filename.slice(cfg.root.length+1)).sort(),["ROOT_SCOPE.json","TARGETS.json"]));
  for(const c of changes)C("changed_git_binding/"+c.filename,actual.get(c.filename.slice(cfg.root.length+1))?.sha===c.sha);
  const rb=A.author_readback;
  C("author_readback_current_candidate",rb.candidate.commit===cfg.commit&&rb.candidate.packet_tree===cfg.packet&&rb.actual_files===176&&rb.total_bytes===7124698);
  C("author_readback_qualified_coverage",rb.coverage.fresh_complete_current_bodies===41&&rb.coverage.earlier_current_complete_body_reuses===14&&rb.coverage.historical_authenticated_complete_body_reuses===121);
  for(const r of rb.rows)C("author_readback_row/"+r.path,M.has(r.path)&&eq(core(r),core(M.get(r.path))));
  C("current_complete_inputs",Object.keys(F).length===75);
  for(const p of Object.keys(F).sort())C("complete_body/"+p,M.has(p)&&eq(fp(F[p]),core(M.get(p))));
  const bb=J("BODY_BINDINGS.json");
  C("body_map_self_exclusions",bb.rows.length===174&&!bb.rows.some(r=>["BODY_BINDINGS.json","SOURCE_MANIFEST.json"].includes(r.path)));
  for(const r of bb.rows)C("body_map/"+r.path,M.has(r.path)&&eq(core(r),core(M.get(r.path))));
  const inherited=J("INHERITED_BODY_BINDINGS.json"),priorMap=new Map(A.prior_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  C("prior_packet_authentic",inherited.origin_commit==="d9e136349acd69b5fe62822f8d880e8873009590"&&inherited.origin_packet==="291eb3be466611ac76e9a4a137f14b86663f58cc"&&A.prior_packet.sha===inherited.origin_packet&&A.prior_packet.truncated===false);
  C("all_original121_preserved",inherited.rows.length===121&&priorMap.size===121);
  for(const r of inherited.rows) {
    const rel=r.path.slice(P.length),a=priorMap.get(rel),c=M.get(r.path);
    C("prior121/"+rel,r.path.startsWith(P)&&!!a&&a.mode===r.mode&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&!!c&&eq(core(c),core(r)));
  }
  C("prior_packet_reconstructed",H.buildGitTree(inherited.rows.map(r=>({...r,path:r.path.slice(P.length)})),H).sha===inherited.origin_packet);
  const oldManifest=J(P+"SOURCE_MANIFEST.json");
  C("old_manifest120_plus_self",oldManifest.rows.length===120&&oldManifest.self_excluded===true);
  for(const r of oldManifest.rows)C("old_manifest/"+r.path,M.has(P+r.path)&&eq(core(r),core(M.get(P+r.path))));
  C("prior_genuine_review_parent",A.prior_review_commit.sha==="bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b"&&eq(A.prior_review_commit.parents.map(p=>p.sha),[inherited.origin_commit]));
  const targets=J("TARGETS.json"),delta=J("SOURCE_DELTA.json"),types=J("PUBLIC_TYPES.json");
  const specs={
    zero:{bytes:79652,sha256:"499f12959bf018ded038ed16c6fd8e3ad13e9197d9bed258f0e6f0ec0d634c0c",audit:4412,groups:17,declarations:106},
    thirteenth:{bytes:29065,sha256:"d92083bb3a3d5a275bce181be082a4f320737d9872023148e1d72737f5deff57",audit:5498,groups:3,declarations:28},
    exclusion:{bytes:30032,sha256:"4e34893314ae6c6d5d21309e9ee4eb13720e6b80d7204e376fa8e4b72cc72865",audit:5757,groups:2,declarations:33},
    joint:{bytes:77773,sha256:"ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46",audit:8441,groups:2,declarations:77}
  };
  function declarations(s) {
    const ms=[...s.matchAll(/^(?:private )?(theorem|def|structure|abbrev)\s+([A-Za-z0-9_']+)/gm)];
    return ms.map((m,i)=>({kind:m[1],name:m[2],start:m.index,body:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length).trimEnd()}));
  }
  const dec=(s,n)=>declarations(s).find(d=>d.name===n)?.body;
  const labelNormalize=(h,n)=>n==="incoming_prefix"?h.replace("(_hLW :","(hLW :").replace("(_hU :","(hU :"):n==="two_next_upper"?h.replace("(_hb :","(hb :"):h;
  function completeType(s,endpoint) {const marker="theorem "+endpoint.split(".").pop(),start=s.indexOf(marker)+marker.length,end=s.indexOf(":= by",start);if(start<marker.length||end<0)throw Error("type extraction");return s.slice(start,end).trimEnd();}
  function telescope(type) {let depth=0;for(let i=0;i<type.length;i++){const ch=type[i];if("([{".includes(ch))depth++;if(")]}".includes(ch))depth--;if(ch===":"&&depth===0)return type.slice(0,i).trimEnd();}throw Error("telescope");}
  const names=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  C("four_current_targets",eq(targets.map(t=>t.name),Object.keys(specs)));
  C("exact24groups",delta.groups.length===24&&delta.observed_diagnostic_sites===17&&delta.actual_error_messages===19);
  const expectedGroupNames=["three_011_scalar","three_111_scalar","q_from_nine_emission","a12_ten_cases","a13_nine_cases","one_predecessor_scalar","two_predecessor_scalar","two_next_one","two_next_zero","future_prefix_reflected_index","future_prefix_bounded_remainder","future_large_twelve_reflected_index","incoming_prefix_unused_hLW","incoming_prefix_unused_hU","two_next_upper_unused_hb","twelfth_one_reflected_index","twelfth_two_reflected_index"];
  C("exact_observed_group_selection",eq(delta.groups.filter(g=>g.target==="zero").map(g=>g.id),expectedGroupNames));
  const log=F["original_failure/TwelfthZero.compile.log"],diagnostics=[...log.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
  C("authentic_failed_source",fp(F["original_failure/TwelfthZero.Source.lean.txt"]).sha256==="861c595b2d0eba6c45e5548fea26ec01b5d13597f916e01b1869be0dee07c557");
  C("authentic_failed_log",fp(log).bytes===7634&&fp(log).sha256==="e09a8a55111f63eff6e70b0503c5d9f2feb1168deae579a1f00dee0acffe7839");
  C("all19_messages17_sites",diagnostics.length===19&&new Set(diagnostics).size===17&&eq([...new Set(diagnostics)].sort((a,b)=>a-b),delta.groups.filter(g=>g.target==="zero").flatMap(g=>g.diagnostic_lines).sort((a,b)=>a-b)));
  const perTarget=[];
  for(const t of targets) {
    const s=specs[t.name],cur=F[t.source.file],old=F[P+t.prior_current_source.file],audit=F[t.audit.file],gs=delta.groups.filter(g=>g.target===t.name);
    C(t.name+"/hard_source_identity",fp(cur).bytes===s.bytes&&fp(cur).sha256===s.sha256&&eq(fp(cur),core(t.source)));
    C(t.name+"/audit_identity",fp(audit).bytes===s.audit&&eq(fp(audit),core(t.audit))&&audit===F[P+t.audit.file]);
    C(t.name+"/scope_group_count",gs.length===s.groups&&t.groups===s.groups);
    let forward=old;
    for(const g of gs){const d=dec(forward,g.declaration);C(t.name+"/forward_unique/"+g.id,!!d&&d.split(g.old).length===2);if(d&&d.split(g.old).length===2)forward=forward.replace(d,d.replace(g.old,g.new));C(t.name+"/original_declaration/"+g.id,fp(dec(old,g.declaration)).sha256===g.full_original_declaration_sha256);}
    C(t.name+"/whole_forward",forward===cur);
    let inverse=cur;
    for(const g of [...gs].reverse()){const d=dec(inverse,g.declaration);C(t.name+"/inverse_unique/"+g.id,!!d&&d.split(g.new).length===2);if(d&&d.split(g.new).length===2)inverse=inverse.replace(d,d.replace(g.new,g.old));}
    C(t.name+"/whole_inverse",inverse===old);
    const od=declarations(old),nd=declarations(cur);
    C(t.name+"/declaration_inventory",od.length===s.declarations&&eq(od.map(d=>[d.kind,d.name]),nd.map(d=>[d.kind,d.name]))&&new Set(nd.map(d=>d.name)).size===nd.length);
    for(let i=0;i<od.length;i++){const a=od[i],b=nd[i],ai=a.body.indexOf(":="),bi=b.body.indexOf(":="),ah=ai<0?a.body:a.body.slice(0,ai),bh=bi<0?b.body:b.body.slice(0,bi);C(t.name+"/header/"+a.name,ah===labelNormalize(bh,a.name));if(!gs.some(g=>g.declaration===a.name))C(t.name+"/unchanged_body/"+a.name,a.body===b.body);}
    const oldPublic=old.slice(old.search(/^theorem actual196_/m)),newPublic=cur.slice(cur.search(/^theorem actual196_/m));
    C(t.name+"/entire_public_suffix",newPublic===oldPublic);
    const st=completeType(cur,t.endpoint),at=audit.slice(audit.indexOf("example")+7,audit.indexOf(":= by",audit.indexOf("example")+7)).trimEnd(),tel=telescope(st);
    C(t.name+"/exact_full_source_type",st===t.full_public_type&&st.startsWith("\n"));
    C(t.name+"/exact_literal_audit_type",at===t.full_literal_audit_type&&at.startsWith("\n"));
    C(t.name+"/complete_telescope",tel===t.public_telescope&&eq([...tel.matchAll(/\(([A-Za-z_][A-Za-z0-9_']*)\s*:/g)].map(m=>m[1]),names));
    C(t.name+"/original17_14_five",t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5&&st.slice(tel.length).includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
    const pt=types.targets.find(x=>x.name===t.name);
    C(t.name+"/operative_public_types",pt?.complete_source_type===st&&pt?.complete_literal_audit_type===at);
    C(t.name+"/audit_import_endpoint",audit.startsWith("import "+t.module+"\n")&&audit.includes("exact "+t.endpoint+"\n")&&audit.includes("#print axioms "+t.endpoint));
    C(t.name+"/imports_options_unchanged",eq(cur.split("\n").filter(l=>/^(import |set_option )/.test(l)),old.split("\n").filter(l=>/^(import |set_option )/.test(l))));
    C(t.name+"/source_stdout_contract",(cur.match(/^#print axioms /gm)||[]).length===t.compile_print_axioms&&(audit.match(/^#print axioms /gm)||[]).length===t.audit_print_axioms);
    C(t.name+"/no_unsafe_proof",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(cur)&&!/^set_option.*(?:warningAsError false|linter.*false)/m.test(cur));
    C(t.name+"/current_uncompiled",t.current_source_review===null&&t.object===null&&t.native_receipt===null);
    C(t.name+"/historical_status",t.actual_status===(t.name==="zero"?"ACTUAL_FAILED_COMPILE":"UNATTEMPTED_SUCCESSOR_STATIC_COPY_REPAIR"));
    const pr=J("prior_reviews/"+t.name+"/INDEPENDENT_SOURCE_REVIEW.json");
    C(t.name+"/genuine_prior_review",pr.status==="PASS_UNCOMPILED"&&pr.candidate.commit===inherited.origin_commit&&pr.source.sha256===fp(old).sha256&&pr.audit.sha256===fp(audit).sha256);
    C(t.name+"/prior_whole121_coverage",pr.whole_body_evidence.files===121&&pr.whole_body_evidence.all_current_whole_bodies_recovered_from_saved_Git===true&&pr.whole_body_evidence.packet_tree===inherited.origin_packet);
    C(t.name+"/prior_contract_exact",pr.complete_source_type===st&&pr.complete_literal_audit_type===at&&pr.public_telescope===tel);
    for(const g of gs.filter(g=>g.kind.startsWith("preventative_"))) {
      C(t.name+"/copied_failed_declaration/"+g.id,dec(old,g.declaration)===dec(F["original_failure/TwelfthZero.Source.lean.txt"],g.declaration));
      C(t.name+"/copied_fixed_declaration/"+g.id,dec(cur,g.declaration)===dec(F[targets[0].source.file],g.declaration));
    }
    perTarget.push({name:t.name,module:t.module,endpoint:t.endpoint,source:fp(cur),audit:fp(audit),declarations:nd.length,public_suffix:fp(newPublic),full_source_type:st,full_literal_audit_type:at,public_telescope:tel});
  }
  const z=F[targets[0].source.file],zo=F["original_failure/TwelfthZero.Source.lean.txt"];
  const closed=dec(z,"two_next_zero");
  C("closed_decide_context_shape",closed.includes("rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl |")&&closed.includes("all_goals rcases hbCases with rfl | rfl")&&closed.includes("all_goals rcases hcCases with rfl | rfl")&&closed.endsWith("all_goals revert hh he\n  all_goals decide")&&!closed.includes("Classical"));
  C("bounded_remainder_API_prior_available",(zo.match(/Nat\.mod_eq_of_lt/g)||[]).length===9);
  C("same_tailframe_and_public_witnesses",dec(z,"TailFrame")===dec(zo,"TailFrame")&&dec(z,targets[0].endpoint.split(".").pop())===dec(zo,targets[0].endpoint.split(".").pop()));
  for(const a of J("API_BINDINGS.json").private_apis)C("unchanged_carry_API/"+a.name,dec(F[a.original_file],a.name)===dec(F[a.current_file],a.name)&&eq(fp(dec(F[a.current_file],a.name)),a.whole_declaration));
  const inp=J("INPUT_BINDINGS.json"),oldInp=J(P+"INPUT_BINDINGS.json"),graph=J("EXACT_SOURCE_CLOSURE.json"),oldGraph=J(P+"EXACT_SOURCE_CLOSURE.json"),seven=J("authority/seven_admission/ROOT_NATIVE_ACCEPTANCE.json");
  C("current48boundary",inp.accepted_inputs===48&&inp.accepted_records.length===48&&inp.selected_new_modules===4&&inp.endpoints===4&&inp.prospective_native_stages===12);
  C("all_old47_records_unchanged",eq(inp.accepted_records.slice(0,47),oldInp.accepted_records));
  C("all_old_provider_maps_unchanged",eq(inp.accepted_provider_maps,oldInp.accepted_provider_maps));
  C("seven_root_authentic_parent",A.admission_commit.sha==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7"&&eq(A.admission_commit.parents.map(p=>p.sha),["55a1974406bc41c354db7e4a15c6d0ebf742566c"]));
  C("seven_genuine_prefix_only",seven.status==="GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION"&&seven.targets.length===1&&seven.admitted_scope.new_modules===1&&seven.admitted_scope.native_stages===3);
  const sr=inp.accepted_records[47],s=seven.targets[0];
  C("seven_exact_original_target",eq(sr.original_target_record,s)&&eq(sr.source,s.source));
  C("seven_original_object_binding",s.object.bytes===1721120&&s.object.sha256==="d00b627f507d801d439ee9ab4004214d846dd3f13c017968f4ce9896f0a32b7f"&&s.object.git_blob_sha1==="a1abae0f49e75e701353fc601b1288f2aafe11b5"&&sr.object.sha256===s.object.sha256);
  C("seven_modes_nulls_preserved",s.object.original_zip_mode===420&&sr.object.original_mode===420&&sr.trace_sha256===null&&sr.canonical_replay_key===null);
  C("seven_restore_only",!targets.some(t=>t.module===s.module)&&J("CURRENT_SEVEN_ADMISSION.json").seven_recompile===0&&J("CURRENT_SEVEN_ADMISSION.json").seven_replay===0);
  const r=J("authority/selected_custody/run.json"),f=J("ACTUAL_FAILURE_BINDING.json");
  C("original_run_identity",seven.original_run.run===51995445634&&seven.original_run.job===160763127793&&seven.original_run.attempt===1);
  C("original_aggregate_stays_failed",r.status==="failed"&&r.native_processes_started===4&&r.stages.length===4);
  C("original_three_prefix_stages",eq(r.stages.slice(0,3).map(s=>[s.module,s.stage,s.returncode]),["compile","official_replay","imported_audit"].map(k=>[seven.targets[0].module,k,0])));
  C("only_zero_compile_failed",r.stages[3].module===targets[0].module&&r.stages[3].stage==="compile"&&r.stages[3].returncode===1&&r.stages[3].log_sha256===fp(log).sha256);
  C("no_successor_attempts",!r.stages.some(s=>targets.slice(1).some(t=>t.module===s.module)));
  C("no_zero_object_replay_audit",f.failed_target_object===null&&f.failed_target_replay===null&&f.failed_target_audit===null&&Object.values(r.latest_postcheck.new_object_hashes).length===1&&Object.values(r.latest_postcheck.new_object_hashes)[0]===s.object.sha256);
  C("original47_runtime5151_preserved",r.failure_postcheck.status==="passed"&&r.failure_postcheck.accepted_import_count===47&&r.failure_import_modes.status==="passed"&&r.failure_runtime_postcheck.status==="passed"&&r.failure_runtime_postcheck.actual_entries===5151);
  C("original_endpoint_counters_unchanged",f.child_requests===0&&f.root_requests.log===1&&f.root_requests.artifact===0);
  C("unchanged_graph52_88_5",graph.nodes===52&&graph.project_edges===88&&graph.standard_edges===5&&graph.accepted_inputs===48&&graph.selected_new_modules===4&&eq(graph.graph,oldGraph.graph)&&eq(graph.edges,oldGraph.edges));
  const modules=new Set([...inp.accepted_records.map(r=>r.module),...targets.map(t=>t.module)]);
  C("exact_closure_union",modules.size===52&&eq([...modules].sort(),Object.keys(graph.graph).sort()));
  for(const a of inp.accepted_records){const b=graph.accepted_source_bindings[a.module],row=b?M.get(b.file):null;C("accepted_source/"+a.module,!!row&&row.sha256===a.source.sha256&&row.sha256===b.sha256&&row.bytes===b.bytes&&row.git_blob_sha1===b.git_blob_sha1);C("accepted_imports/"+a.module,eq(graph.graph[a.module],a.imports));}
  const edges=Object.entries(graph.graph).flatMap(([from,imports])=>imports.map(to=>({from,to,kind:modules.has(to)?"project":"standard"})));
  C("exact_all_edges",eq(edges.map(e=>H.canon(e)).sort(),graph.edges.map(e=>H.canon(e)).sort()));
  const seen=new Set(),active=new Set();let cycle=false;function visit(n){if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);seen.add(n);for(const v of graph.graph[n]||[])if(modules.has(v))visit(v);active.delete(n);}for(const t of targets)visit(t.module);
  C("connected_acyclic_closure",seen.size===52&&!cycle);
  for(const t of targets)C("target_imports/"+t.name,eq(graph.graph[t.module],F[t.source.file].split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/))));
  for(const q of J("COPY_PROPAGATION.json").later_exact_named_helper_scan){const b=F[q.local_copy.file];C("later_reference_only/"+q.target,fp(b).sha256===q.source.sha256&&q.source_edit===0);for(const c of q.copies)C("later_copy/"+q.target+"/"+c.name,c.only_prior_label_correction===true&&eq(fp(dec(b,c.name)),c.identity)&&dec(b,c.name)===dec(zo,c.name).replace("(hLW :","(_hLW :").replace("(hU :","(_hU :"));}
  C("authority_locator_reads",A.authority_reads.length===6&&A.authority_reads.every(r=>r.complete_body_equal===true&&r.returned_sha===r.git_blob_sha1));
  const scope=J("ROOT_SCOPE.json"),status=J("FINAL_STATUS.json");
  C("current_source_only",scope.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_REPAIR_PACKET"&&scope.independent_source_review===null&&status.current_independent_review===null);
  C("scope_no_execution",scope.native_processes_started===0&&scope.models_executed===0&&scope.ref_changes===0&&status.original_provider_requests===0);
  const recipe=J("DATA_INPUT_BINDINGS.json"),authorFiles=Object.fromEntries(recipe.whole_body_paths.map(p=>[p,F[p]]));
  C("author_exact66_inputs",recipe.whole_body_paths.length===66&&recipe.whole_body_paths.every(p=>typeof F[p]==="string"));
  const reproduced=eval(F["AUTHOR_DATA_CHECKER.js"]).check({files:authorFiles,rows});
  const saved=J("AUTHOR_DATA_CHECKS.json");
  C("author1241_exact_report",reproduced.check_count===1241&&reproduced.failed.length===0&&JSON.stringify(reproduced)===JSON.stringify(saved));
  return {schema:1,status:checks.every(c=>c.passed)?"PASS_INDEPENDENT_SOURCE_DATA_UNCOMPILED":"FAIL_INDEPENDENT_DATA",check_count:checks.length,failed:checks.filter(c=>!c.passed),checks,per_target:perTarget,author_reproduction:{check_count:reproduced.check_count,exact:JSON.stringify(reproduced)===JSON.stringify(saved),failed:reproduced.failed},execution:{lean:0,native:0,models:0,project_helpers:0,original_provider_requests:0,refs:0}};
}
