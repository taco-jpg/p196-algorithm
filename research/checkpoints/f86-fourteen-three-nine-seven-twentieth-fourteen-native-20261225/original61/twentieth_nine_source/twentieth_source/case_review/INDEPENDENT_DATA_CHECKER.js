"use strict";
function verifyCaseCurrentSource(files, supplemental, context, H) {
  const checks = [], ids = new Set(), fpCache = new Map();
  const J = p => JSON.parse(files[p]);
  const eq = (a,b) => H.canon(a) === H.canon(b);
  function check(id, pass, evidence) {
    if (ids.has(id)) throw new Error("Duplicate independent check: " + id);
    ids.add(id); checks.push({id, pass:!!pass, evidence:evidence === undefined ? null : evidence});
  }
  function pin(text) {
    if (!fpCache.has(text)) fpCache.set(text,H.fingerprint(text));
    return fpCache.get(text);
  }
  function samePin(id,text,want) {
    check(id+"/present",typeof text === "string");
    if(typeof text!=="string") return;
    const got=pin(text);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])
      if(want[k]!==undefined) check(id+"/"+k,got[k]===want[k],{actual:got[k],expected:want[k]});
  }
  function declarations(text) {
    const starts=Array.from(text.matchAll(/^(?:private\s+)?(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_']*)/gm));
    return starts.map((m,i)=>{
      let body=text.slice(m.index,starts[i+1]?.index??text.length);
      const doc=body.indexOf("\n/--"); if(doc>=0) body=body.slice(0,doc+1);
      const close=body.indexOf("\nend "); if(close>=0) body=body.slice(0,close+1);
      return {name:m[1],start:m.index,body,header:body.split(" := by")[0],private:m[0].startsWith("private ")};
    });
  }
  const manifest=J("SOURCE_MANIFEST.json"), rows=manifest.rows.map(r=>({...r,path:r.file??r.path}));
  rows.push({path:"SOURCE_MANIFEST.json",...pin(files["SOURCE_MANIFEST.json"])});
  check("packet/exact128",rows.length===128&&Object.keys(files).length===128);
  check("packet/unique_paths",new Set(rows.map(r=>r.path)).size===128);
  check("packet/total5026450",rows.reduce((a,r)=>a+r.bytes,0)===5026450);
  const actual=new Map(context.actual_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  check("git/nontruncated",context.actual_packet.truncated===false);
  check("git/151_entries",context.actual_packet.tree.length===151);
  check("git/128_blobs",actual.size===128);
  for(const r of rows) {
    samePin("packet/"+r.path,files[r.path],r);
    const a=actual.get(r.path);
    check("git/"+r.path+"/identity",!!a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode);
    check("git/"+r.path+"/regular",a?.type==="blob"&&a?.mode==="100644");
    const coverage=context.coverage[r.path];
    check("coverage/"+r.path,!!coverage&&coverage.git_blob_sha1===r.git_blob_sha1&&coverage.sha256===r.sha256&&coverage.bytes===r.bytes);
  }
  check("git/commit",context.actual_commit.sha==="47a745402c0fea72bf5bfaea94250811aace412b");
  check("git/sole_early_parent",eq(context.actual_commit.parents.map(r=>r.sha),["fe770911f671841bceffed03b4fc3b6905e86d1a"]));
  check("git/whole_tree",context.actual_commit.tree.sha==="e2e34bef9527ed855d206a3909baa836c61c699c");
  check("git/packet_tree",context.actual_packet.sha==="0a192944614b37753091e6901964ea5825857536");
  check("git/rebuilt_packet",H.buildGitTree(rows,H).sha===context.actual_packet.sha);
  check("git/path_spine",context.path_spine.length===3&&context.path_spine[0].parent===context.actual_commit.tree.sha&&context.path_spine.every((r,i)=>r.mode==="040000"&&(i===2?r.sha===context.actual_packet.sha:r.sha===context.path_spine[i+1].parent)));
  check("git/123_additions",context.changed_paths.filter(r=>r.status==="added").length===123);
  check("git/3_modifications",context.changed_paths.filter(r=>r.status==="modified").length===3);
  check("git/no_other_path_change",context.changed_paths.length===126&&context.changed_paths.every(r=>r.filename.startsWith(context.root+"/")));
  const binding=J("BODY_BINDINGS.json");
  for(const r of binding.rows) samePin("body_map/"+r.path,files[r.path],r);
  const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
  check("author/123_ordered_inputs",recipe.files.length===123&&new Set(recipe.files.map(r=>r.path)).size===123);
  for(const r of recipe.files) samePin("author_input/"+r.path,files[r.path],r);
  const delta=J("REPAIR_DELTA.json"),types=J("PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json");
  const old=files["history/f2ae/"+delta.baseline.file],source=files[delta.current.file],audit=files[delta.audit.file];
  samePin("source/current",source,{bytes:96184,sha256:"551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a",git_blob_sha1:"619566ea7f04b9980ccc777d31f96ca13fb701ad",mode:"100644"});
  samePin("source/old",old,{bytes:94061,sha256:"05d226b22823e1eac8e6a8314c0a5f16a1db02f9904d4d8836ca135b20d5c18a",git_blob_sha1:"ebd2d4ef3e3d4dd065c057eb83d1824130ae132f",mode:"100644"});
  samePin("audit/current",audit,{bytes:13914,sha256:"9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9",git_blob_sha1:"9ca5c0f49b0bcfcfc71544c4fa6409315537b7e2",mode:"100644"});
  const changed=["future_prefix_zero","future_zero_pair","future_sixteenth_nine","incoming_nine_bound","future_eighteen_eighteen_filter"];
  check("delta/exact_five",eq(delta.operations.map(x=>x.name),changed));
  let forward=old;
  for(const op of delta.operations) {
    check("delta/"+op.name+"/unique_before",forward.split(op.before).length===2);
    samePin("delta/"+op.name+"/before",op.before,op.before_identity);
    samePin("delta/"+op.name+"/after",op.after,op.after_identity);
    check("delta/"+op.name+"/same_header",op.before.split(" := by")[0]===op.after.split(" := by")[0]);
    forward=forward.replace(op.before,op.after);
  }
  check("delta/whole_forward",forward===source);
  let inverse=source;
  for(const op of delta.operations.slice().reverse()) {
    check("delta/"+op.name+"/unique_after",inverse.split(op.after).length===2);
    inverse=inverse.replace(op.after,op.before);
  }
  check("delta/whole_inverse",inverse===old);
  check("delta/net2123",pin(source).bytes-pin(old).bytes===2123);
  const ds=declarations(source),os=declarations(old),supplier=files["supplier/EighteenthSource.lean.txt"],ss=declarations(supplier);
  check("declarations/44",ds.length===44&&os.length===44);
  check("declarations/42_private",ds.filter(r=>r.private).length===42);
  check("declarations/same_order",eq(ds.map(r=>r.name),os.map(r=>r.name)));
  for(const o of os) {
    const n=ds.find(r=>r.name===o.name);
    check("declaration/"+o.name+"/header",n?.header===o.header);
    if(!changed.includes(o.name))check("declaration/"+o.name+"/whole_unchanged",n?.body===o.body);
  }
  const shared=os.filter(r=>r.private&&ss.some(s=>s.private&&s.name===r.name));
  check("copies/30_shared",shared.length===30);
  check("copies/prior26_same",shared.filter(r=>r.body===ss.find(s=>s.name===r.name).body).length===26);
  for(const o of shared)check("copies/current725d/"+o.name,ds.find(r=>r.name===o.name).body===ss.find(r=>r.name===o.name).body);
  const fifth=delta.operations[4],insert="  change carry B (L + 1) = 0 at hB0\n  change carry B 17 = 0 at hBl17\n  change carry C 17 = 0 at hCl17\n",anchor="  let C := nextColumns B (L + 1)\n";
  check("aliases/exact102bytes",pin(insert).bytes===102&&fifth.after===fifth.before.replace(anchor,anchor+insert));
  check("aliases/original_B",fifth.before.includes("let B := nextColumns q L"));
  check("aliases/original_C",fifth.before.includes("let C := nextColumns B (L + 1)"));
  for(const p of ["(hB0 : carry (nextColumns q L) (L + 1) = 0)","(hBl17 : carry (nextColumns q L) 17 = 0)","(hCl17 : carry (nextColumns (nextColumns q L) (L + 1)) 17 = 0)"])
    check("aliases/original_premise/"+p,fifth.before.includes(p)&&fifth.after.includes(p));
  const incoming=ds.find(r=>r.name==="incoming_nine_bound").body;
  const mod="  have hMod17 : (8 + carry P (W - 17)) % 10 = 8 + carry P (W - 17) :=\n    Nat.mod_eq_of_lt (by omega)\n  rw [hMod17] at emit17\n";
  check("modulo/exact126bytes",pin(mod).bytes===126&&incoming.includes(mod));
  check("modulo/before_P17",incoming.indexOf(mod)<incoming.indexOf("have hP17"));
  check("modulo/same_carry_bound",incoming.includes("have bit17")&&incoming.indexOf("have bit17")<incoming.indexOf(mod));

  const headers=J("DECLARATION_HEADERS.json"),oldHeaders=J("history/f2ae/DECLARATION_HEADERS.json");
  check("headers/all44",headers.headers.length===44&&oldHeaders.headers.length===44);
  for(let i=0;i<44;i++) {
    const n=headers.headers[i],o=oldHeaders.headers[i],decl=ds.find(r=>r.name===n.name);
    check("headers/"+n.name+"/exact",n.name===o.name&&n.header===o.header);
    samePin("headers/"+n.name+"/pin",n.header,n.identity);
    check("headers/"+n.name+"/actual_offset",H.utf8(source.slice(0,decl.start)).length===n.utf8_start&&source.slice(decl.start).startsWith(n.header));
  }
  const oldTypes=J("history/f2ae/PUBLIC_TYPES.json"),endpointName=types.endpoint.split(".").at(-1),marker="theorem "+endpointName;
  check("public/whole_suffix",source.slice(source.indexOf(marker))===old.slice(old.indexOf(marker)));
  check("public/audit_whole",audit===files["history/f2ae/draft/FullTypeAudit.lean.txt"]);
  for(const k of Object.keys(oldTypes).filter(k=>k!=="source"))check("public/metadata/"+k,eq(types[k],oldTypes[k]));
  check("public/source_type",source.includes(marker+types.complete_source_type+" := by"));
  check("public/literal_type",audit.includes("example"+types.complete_literal_audit_type+" := by"));
  check("public/initial_LFs",types.complete_source_type[0]==="\n"&&types.complete_literal_audit_type[0]==="\n");
  const telescope=types.complete_source_type.slice(0,types.complete_source_type.indexOf(" :\n    columnSum d L 4"));
  const names=Array.from(telescope.matchAll(/\(([A-Za-z_][A-Za-z0-9_]*)\s*:/g)).map(x=>x[1]);
  const expectedNames=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  check("public/exact17_binders",eq(names,expectedNames));
  check("public/exact14_premises",names.filter(n=>!["t","d","L"].includes(n)).length===14);
  const prefix="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  check("public/exact_five_implications",types.complete_source_type.includes(prefix));
  check("public/no_new_premise",scope.additional_public_premises.length===0&&scope.original_binders===17&&scope.original_premises===14&&scope.conclusion_implications===5);
  check("public/predicate_definition",source.includes(types.predicate_definition));
  const subst={q18:"(Q (columnSum d L) L 18)",x:"(columnSum d L 19)",v:"(T (columnSum d L) L 19)",w:"(R (columnSum d L) L 19)",q:"(Q (columnSum d L) L 19)",a:"(carry (columnSum d L) (L - 20))",b:"(carry (T (columnSum d L) L) (L - 20))",c:"(carry (R (columnSum d L) L) (L - 20))"};
  const literal="("+types.predicate_definition.replace(/\b(q18|x|v|w|q|a|b|c)\b/g,m=>subst[m])+")";
  check("public/predicate_literal_expansion",literal===types.predicate_literal_expansion);
  check("public/new_appendix_literal",types.new_appendix.replace(types.predicate_call,literal)===types.new_literal_appendix);
  check("public/full_prior_source",types.prior_complete_source_type===J("supplier_review/INDEPENDENT_SOURCE_REVIEW.json").complete_source_type);
  check("public/full_prior_literal",types.prior_complete_literal_audit_type===J("supplier_review/INDEPENDENT_SOURCE_REVIEW.json").complete_literal_audit_type);
  const publicBody=ds.find(r=>r.name===endpointName).body;
  check("public/retains_prior_result",publicBody.includes("refine ⟨hOld, ?_⟩"));
  for(const q of ["incoming_nine_bound","incoming_eighteenth_lower","grand_predecessor_nineteen_bound","future_eighteen_eighteen_filter"])
    check("same_history/call/"+q,publicBody.includes(q));
  const priorQual=J("history/f2ae/REPAIR_OPERATIONS.json");
  check("qualification/exact13",priorQual.operations.length===13);
  for(let i=0;i<priorQual.operations.length;i++)check("qualification/retained/"+i,source.includes(priorQual.operations[i].after));
  check("qualification/no_unqualified_output",!/(?<![.\w])output\b/.test(source.replace(/--[^\n]*/g,"")));
  check("source/no_admission_escape",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*(axiom|opaque)\s/m.test(source));
  check("source/imports_unchanged",eq(source.match(/^import .+$/gm),old.match(/^import .+$/gm)));
  check("source/options_unchanged",eq(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)));
  const copies=J("CURRENT_COPY_BINDINGS.json");
  check("copies/35_total",copies.copies.length===35&&copies.exact_copies===33&&copies.qualified_copies===2);
  for(const c of copies.copies) {
    const current=ds.find(r=>r.name===c.name),provider=declarations(files[c.provider_file]).find(r=>r.name===c.name);
    samePin("copy/"+c.name+"/current",current.body,c.current_copy_identity);
    samePin("copy/"+c.name+"/provider_declaration",provider.body,c.provider_identity);
    samePin("copy/"+c.name+"/provider_file",files[c.provider_file],c.provider_file_identity);
    const expected=c.kind.includes("QUALIFIED")?provider.body.replace(/\boutput(?= )/g,"DecimalDigits.output"):provider.body;
    check("copy/"+c.name+"/exact_text",current.body===expected);
    check("copy/"+c.name+"/start",H.utf8(source.slice(0,current.start)).length===c.current_start_utf8);
    check("copy/"+c.name+"/end",H.utf8(source.slice(0,current.start+current.body.length)).length===c.current_end_utf8);
  }
  const api=J("history/f2ae/original/API_BINDINGS.json"),apiNow=J("CURRENT_API_BINDINGS.json");
  check("api/15_historical_headers",api.headers.length===15);
  for(const r of api.headers) {
    let provider;
    if(r.provider_file.endsWith("Foundation.lean.txt"))provider=files["history/f2ae/reference/Foundation.lean.txt"];
    else if(r.name==="canonical_three_nongrowth_small")provider=supplemental["reference/Profiles.lean.txt"];
    else if(r.name.endsWith("seventeenth_support"))provider=supplemental["reference/OriginalSeventeenthSource.lean.txt"];
    else if(r.name.endsWith("eighteenth_support"))provider=files["history/f2ae/reference/EighteenthSource.lean.txt"];
    samePin("api/"+r.name+"/provider",provider,r.provider_identity);
    check("api/"+r.name+"/header",typeof provider==="string"&&provider.includes(r.header));
    samePin("api/"+r.name+"/header_pin",r.header,r.header_identity);
  }
  check("api/output_qualified_definition",files["history/f2ae/reference/Foundation.lean.txt"].includes(apiNow.exact_definition));
  check("api/shadowing_parent_preserved",files["history/f2ae/reference/Basic.lean.txt"].includes(apiNow.shadowing_parent.exact_header));
  const base=J("BASE_COMPLETE_BINDINGS.json");
  check("history/44_original_bodies",base.rows.length===44);
  for(const r of base.rows)samePin("history/f2ae/"+r.path,files["history/f2ae/"+r.path],r);
  check("history/rebuilt_f2ae",H.buildGitTree(base.rows,H).sha==="21616c5b673da57c6bdd7fbb9e72652ce50b6fa4");
  const external=J("history/f2ae/authority/BASE_COMPLETE_BINDINGS.json");
  check("history/external162_explicit",external.rows.length===162&&external.commit==="b0e20479ca9afa1836300287753c77c1e96da9a9");
  check("history/external_tree_reconstructs",H.buildGitTree(external.rows,H).sha===external.packet_tree);
  const graph=J("EXACT_SOURCE_CLOSURE.json"),historical=J("history/f2ae/original/EXACT_SOURCE_CLOSURE.json"),res=J("DEPENDENCY_RESOLUTION.json");
  check("closure/exact57_2_1",graph.accepted_inputs===57&&graph.pending_dependencies===2&&graph.new_modules===1&&graph.endpoints===1);
  check("closure/same_graph",eq(graph.graph,historical.graph));
  check("closure/60_nodes",graph.graph.length===60&&graph.total_nodes===60&&graph.minimal_reachable_nodes===60);
  check("closure/97_project",graph.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("P196.")).length,0)===97);
  check("closure/5_standard",graph.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("Std")).length,0)===5);
  const gm=new Map(graph.graph),visited=new Set(),stack=new Set();let cyclic=false;
  const visit=m=>{if(stack.has(m)){cyclic=true;return;}if(visited.has(m)||!gm.has(m))return;stack.add(m);gm.get(m).forEach(visit);stack.delete(m);visited.add(m);};
  visit(types.module);check("closure/minimal_reachable",visited.size===60&&!cyclic);
  check("closure/topological_unique",new Set(graph.topological_order).size===60);
  for(const [m,imports]of graph.graph) {
    check("closure/"+m+"/resolved",imports.every(i=>gm.has(i)||i.startsWith("Std")));
    check("closure/"+m+"/topology",imports.filter(i=>gm.has(i)).every(i=>graph.topological_order.indexOf(i)<graph.topological_order.indexOf(m)));
  }
  const accepted=J("current_context/accepted_imports.json"),input=J("INPUT_BINDINGS.json");
  check("accepted/57_records",accepted.imports.length===57&&input.records.length===57);
  check("accepted/unique",new Set(accepted.imports.map(r=>r.module)).size===57);
  samePin("accepted/full_manifest",files[input.full_records_file],input.full_records_identity);
  for(const r of input.records) {
    const a=accepted.imports[r.index];
    check("accepted/"+r.index+"/module",a.module===r.module);
    check("accepted/"+r.index+"/whole_record",pin(JSON.stringify(a)).sha256===r.full_record_sha256);
    check("accepted/"+r.index+"/source",eq(a.source,r.source));
    check("accepted/"+r.index+"/object",eq(a.object,r.object));
    check("accepted/"+r.index+"/imports",eq(a.imports,r.imports)&&eq(a.imports,gm.get(a.module)));
  }
  for(const r of historical.accepted_records) {
    const a=accepted.imports.find(x=>x.module===r.module);
    check("accepted/historical54/"+r.module+"/source",a?.source.sha256===r.source.sha256);
    check("accepted/historical54/"+r.module+"/object",a?.object.sha256===r.object.sha256);
    check("accepted/historical54/"+r.module+"/imports",eq(a?.imports,r.imports));
  }

  check("history/pending_labels_retained",res.historical_context.accepted===54&&res.historical_context.pending===5&&res.historical_labels_unchanged===true);
  const admissions=[
    ["current_context/Pair_ROOT_NATIVE_ACCEPTANCE.json",2,"452f4541cbfc80857650e75844b45e45605e5a744abeff5f9ce30491a837023e"],
    ["current_context/ThreeFifteenth_ROOT_NATIVE_ACCEPTANCE.json",1,"ac601c6424e01a5a3e5803c2a89404be145e5d1d71e068d423c8e2a010976bd1"]
  ];
  for(const [p,count,sha]of admissions) {
    const receipt=J(p);
    check("admission/"+p+"/exact_sha",pin(files[p]).sha256===sha);
    check("admission/"+p+"/genuine_status",receipt.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION");
    check("admission/"+p+"/scoped_count",receipt.accepted_modules===count&&receipt.accepted_endpoints===count&&receipt.targets.length===count);
    for(const target of receipt.targets) {
      const a=accepted.imports.find(r=>r.module===target.module);
      for(const k of ["bytes","sha256","git_blob_sha1","crc32","mode","original_zip_mode","original_permission_mode"]) {
        check("admission/"+target.module+"/source/"+k,a?.source[k]===target.source[k]);
        check("admission/"+target.module+"/object/"+k,a?.object[k]===target.object[k]);
      }
      check("admission/"+target.module+"/authority_locator",a.original_acceptance.sha256===sha);
    }
  }
  check("pending/exact_two",res.pending.length===2);
  for(const p of res.pending) {
    samePin("pending/"+p.module+"/source",files[p.source.file],p.source);
    samePin("pending/"+p.module+"/audit",files[p.audit.file],p.audit);
    const rv=J(p.source_review_file);
    check("pending/"+p.module+"/genuine_status",rv.schema===1&&rv.status==="PASS_UNCOMPILED");
    check("pending/"+p.module+"/source_binding",rv.source.sha256===p.source.sha256&&rv.source.bytes===p.source.bytes);
    check("pending/"+p.module+"/audit_binding",rv.audit.sha256===p.audit.sha256&&rv.audit.bytes===p.audit.bytes);
    check("pending/"+p.module+"/candidate",rv.candidate.commit===p.source_commit);
    check("pending/"+p.module+"/full_source_type",files[p.source.file].includes(rv.complete_source_type));
    check("pending/"+p.module+"/full_literal_type",files[p.audit.file].includes(rv.complete_literal_audit_type));
    check("pending/"+p.module+"/no_native",p.native_acceptance===null&&p.object===null);
  }
  const supplierReview=J("supplier_review/INDEPENDENT_SOURCE_REVIEW.json"),supplierRoot=J("supplier_root/ROOT_SOURCE_AUTHENTICATION.json");
  samePin("supplier/genuine_review",files["supplier_review/INDEPENDENT_SOURCE_REVIEW.json"],{bytes:52850,sha256:"4ee1a7ae794133f712dd4be88179f4bc58788bcdd7fd2aee36a63885660f60b4",git_blob_sha1:"d517aa00578846a74d025e97dd8a522b4c299945",mode:"100644"});
  check("supplier/725d_review_candidate",supplierReview.candidate.commit==="725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad");
  check("supplier/source_review_only",supplierReview.native_acceptance===null&&supplierReview.control_approval===false);
  samePin("supplier/root_authentication",files["supplier_root/ROOT_SOURCE_AUTHENTICATION.json"],{bytes:37993,sha256:"0c9e6755f68f902ced5ee7b2397595b4543fd86ee30be5d1eddb3bd80e32ca2e",git_blob_sha1:"59d55a602f09d4b0fc7c0973b48e73e0a7d147b8",mode:"100644"});
  check("supplier/root_uncompiled",supplierRoot.native_acceptance===false&&supplierRoot.source_only_uncompiled===true);
  const fail=J("ACTUAL_FAILURE_CLASSIFICATION.json"),log=files[fail.log_file];
  check("failure/actual_seventeenth_only",fail.run===52044631773&&fail.job===160921217986&&fail.attempt===1&&fail.observed_module.endsWith(".OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport"));
  samePin("failure/actual_log",log,{bytes:1124,sha256:"d38d0dd58d52a416debbe7870b476b41b5e542e8e668f93fd0bb623b984efc8b",git_blob_sha1:"b0e5941ba30ebfe12f24f78306c51ac66e19c01b",mode:"100644"});
  check("failure/case_static_only",fail.case_actual_native_failure===false&&fail.eighteenth_actual_native_failure===false&&fail.case_repair_is_static_propagation===true&&fail.additional_case_alias_is_static_only===true);
  check("failure/log_omega_and_sorry_preserved",log.includes("omega")&&log.includes("sorryAx"));
  const comp=J("finding/COMPLETE_SHARED_DECLARATION_COMPARISON.json");
  check("finding/prior_complete30",comp.common_private_count===30&&comp.exact_count===26&&comp.changed_count===4&&comp.rows.length===30);
  for(const c of comp.rows) {
    check("finding/"+c.name+"/old",pin(os.find(r=>r.name===c.name).body).sha256===c.current.sha256);
    check("finding/"+c.name+"/supplier",pin(ss.find(r=>r.name===c.name).body).sha256===c.supplier.sha256);
  }
  const reuse=J("REUSED_FILE_BINDINGS.json");
  check("reuse/unique_paths",new Set(reuse.rows.map(r=>r.path)).size===reuse.rows.length);
  for(const r of reuse.rows) samePin("reuse/"+r.path,files[r.path],r);
  const initial=J("author_history/INITIAL_AUTHOR_DATA_CHECKS.json"),history=J("author_history/AUTHOR_DATA_SELECTOR_CORRECTIONS.json");
  check("history/initial18_failures",initial.failed_count===18&&history.initial_failed===18);
  check("history/author_correction_no_source",history.source_changed===false&&history.audit_changed===false&&history.proof_or_model_execution===false);
  check("ownership/historical_snapshot_only",J("CURRENT_SOURCE_OWNERSHIP.json").is_live_lease_assertion===false);
  check("scope/current_exact",scope.exact_source_scope.new_modules===1&&scope.exact_source_scope.endpoints===1&&scope.status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_REPAIR_PACKET");
  check("scope/no_object",scope.native_acceptance===null&&scope.object===null&&scope.trace===null&&scope.canonical_replay_key===null);
  for(const k of ["native_runs","model_runs","project_helper_runs","original_acquisitions","ref_updates"])check("scope/zero_"+k,scope[k]===0);
  const authorFn=eval(files["AUTHOR_DATA_CHECKER.js"]+"\nverifyCaseSupplierRepair");
  const reproduced=authorFn(files,H),reproducedText=JSON.stringify(reproduced,null,2)+"\n";
  check("author/reproduced2673",reproduced.check_count===2673&&reproduced.failed_count===0);
  check("author/whole_report_equal",reproducedText===files["AUTHOR_DATA_CHECKS.json"]);
  return {
    schema:1,
    status:checks.every(c=>c.pass)?"PASS_INDEPENDENT_CASE_SOURCE_DATA_UNCOMPILED":"FAIL_INDEPENDENT_CASE_SOURCE_DATA",
    candidate:"47a745402c0fea72bf5bfaea94250811aace412b",
    check_count:checks.length,
    failed_count:checks.filter(c=>!c.pass).length,
    failed:checks.filter(c=>!c.pass),
    source:pin(source),audit:pin(audit),
    scope:{accepted_inputs:57,pending_inputs:2,new_modules:1,endpoints:1,total_nodes:60,project_edges:97,standard_edges:5},
    author_reproduction:{checks:2673,report:pin(reproducedText),whole_report_equal:reproducedText===files["AUTHOR_DATA_CHECKS.json"]},
    execution:{lean:0,native:0,model:0,project_helper:0,controller:0,original_endpoint:0,provider_acquisition:0,ref_updates:0},
    checks
  };
}
