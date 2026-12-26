function validate(files,input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error(id);};
 const p=x=>JSON.parse(files[x]);
 ok("input_schema",input.schema==="p196-head12-preimage-tail-review-input/v1");
 for(const r of input.file_bindings){
  ok("exists:"+r.path,typeof files[r.path]==="string");
  ok("sha:"+r.path,H.sha256(files[r.path])===r.sha256);
  ok("bytes:"+r.path,H.utf8(files[r.path]).length===r.utf8_bytes);
  ok("git:"+r.path,H.gitBlobOfText(files[r.path],H.utf8)===r.git_blob);
  const a=input.actual_leaves.find(x=>x.path===r.path);
  ok("actual_tree:"+r.path,!!a&&a.sha===r.git_blob&&a.size===r.utf8_bytes&&a.mode==="100644");
 }
 const man=p("manifest.json"),reg=p("registry.json"),api=p("api_contracts.json"),dep=p("dependency_bindings.json"),hdr=p("complete_headers.json"),core=p("evidence/accepted548/core548.json");
 const source=files[man.source_path],ins=H.inspectLeanSource(source);
 ok("fixed_source",H.sha256(source)==="1585e9600a9384974087d90c787d3196b584bd6b6f272ecd4b898b89bd9de3a4");
 ok("source_size",H.utf8(source).length===13446);
 ok("manifest37plusself",man.file_count===37&&man.files.length===37&&Object.keys(files).length===38);
 ok("inventory_bytes",man.total_bytes===man.files.reduce((n,r)=>n+r.bytes,0));
 for(const row of man.files)ok("manifest_member:"+row.path,H.sha256(files[row.path])===row.sha256&&H.utf8(files[row.path]).length===row.bytes);
 ok("imports",eq(ins.imports,reg.imports)&&eq(ins.imports,hdr.imports));
 ok("three_endpoint_audits",ins.audits.length===3&&eq(ins.audits,reg.endpoints.map(x=>x.name))&&eq(ins.audits,man.endpoints));
 ok("full_five_headers",Object.keys(ins.declarations).length===5&&eq(ins.declarations,hdr.declarations));
 for(const row of reg.endpoints)ok("public_header:"+row.name,ins.declarations[row.name]?.header===row.header);
 ok("no_new_axioms",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(source));
 ok("fixed_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 ok("core548",core.accepted_count===548&&core.pairs.length===548&&H.sha256(files["evidence/accepted548/core548.json"])===dep.accepted_core_sha256);
 ok("unique_core",new Set(core.pairs.map(x=>x.module)).size===548);
 ok("own_source_unaccepted",!core.pairs.some(x=>x.module===reg.module));
 ok("fifteen_supports",dep.accepted_support_tuples.length===15&&api.accepted_source_tuples.length===15);
 for(const row of dep.accepted_support_tuples){
  const tuple=core.pairs.find(x=>x.module===row.module),actual={module:row.module,source_sha256:row.source_sha256,object_sha256:row.object_sha256,imports:row.imports};
  ok("tuple:"+row.module,!!tuple&&tuple.module===actual.module&&tuple.source_sha256===actual.source_sha256&&tuple.object_sha256===actual.object_sha256&&eq(tuple.imports,actual.imports));
  ok("source:"+row.module,H.sha256(files[row.path])===row.source_sha256);
  ok("imports:"+row.module,eq(H.inspectLeanSource(files[row.path]).imports,row.imports));
 }
 ok("sole_direct_accepted",dep.direct_accepted_dependencies.length===1&&dep.direct_accepted_dependencies[0].module===ins.imports[0]);
 ok("nine_full_api_headers",api.theorem_headers.length===9);
 for(const row of api.theorem_headers){
  ok("api_sha:"+row.name,H.sha256(files[row.path])===row.source_sha256);
  ok("api_header:"+row.name,H.inspectLeanSource(files[row.path]).declarations[row.name]?.header===row.header);
 }
 ok("sixteen_full_definitions",api.definitions.length===16);
 for(const row of api.definitions)ok("definition:"+row.marker,H.sha256(files[row.path])===row.source_sha256&&files[row.path].includes(row.text));
 const parent=p("adopted_parent_review/review.json"),evidence=p("evidence/accepted548/review.json"),original=p("evidence/accepted548/new_original_pass.json");
 ok("full_parent_review",H.sha256(files["adopted_parent_review/review.json"])===dep.parent_full_review.sha256&&parent.checks_passed===150&&parent.source_sha256===dep.direct_accepted_dependencies[0].source_sha256);
 ok("accepted_original_authority",evidence.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&evidence.accepted_count===548&&evidence.qualified49c1_source_included===true&&evidence.checks_passed===282);
 ok("actual546_context",original.accepted_context.count===546&&dep.parent_original_native.actual_execution_accepted_count===546);
 ok("original_pass_identity",original.status===dep.parent_original_native.status&&original.receipt_sha256===dep.parent_original_native.receipt_sha256&&original.source_sha256===dep.direct_accepted_dependencies[0].source_sha256&&original.object_sha256===dep.direct_accepted_dependencies[0].object_sha256);
 ok("no_prior_replays",original.accepted_context.accepted_compilations===0&&original.accepted_context.accepted_replays===0);
 ok("three_standard_audits",Object.keys(original.axioms).length===3&&Object.values(original.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 const old=files["history/unexecuted_author_draft_349a.lean.txt"],oi=H.inspectLeanSource(old),hist=p("history/author_preflight.json");
 const headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 ok("preflight_exact_pins",H.sha256(old)===hist.original_sha256&&H.sha256(source)===hist.current_sha256);
 ok("preflight_all_headers",eq(headers(oi),headers(ins)));
 ok("preflight_imports_audits",eq(oi.imports,ins.imports)&&eq(oi.audits,ins.audits));
 ok("preflight_no_observed_failure",hist.before_first_publication===true&&hist.observed_compiler_failure===false);
 const get=(text,mark)=>{const s=text.indexOf(mark);if(s<0)throw Error(mark);const e=text.indexOf("\n\n",s);return text.slice(s,e<0?text.length:e);};
 const oldDef=get(files["support/RootEightPhaseThirtyThreeTwelveSources.lean"],"abbrev Phase33TwelveSourceTrace");
 const newDef=get(source,"abbrev Phase33TwelvePreimageTrace");
 const oldBody=oldDef.slice(oldDef.indexOf(":=")+2).trim(),newBody=newDef.slice(newDef.indexOf(":=")+2).trim();
 ok("whole_outer_witness_prefix",newBody.startsWith(oldBody+" ∧"));
 const anchors={
  actual_low_inlet:"phase32AfterSecond L u ((u+c)/10)",
  full_terminal:"(hmap : phase32Prefix U=(12::b::K)++[16])",
  actual_source_reverse:"(hTr : exitCarry T.reverse 0=c)",
  forward_port:"have hSf : exitCarry S c=0",
  source_low_quotient:"have hxdiv : x/10=c",
  output_low_quotient:"have hulow : (u+c)/10=q",
  neutral_exception:"have hnotneutral : ¬(x=9 ∧ d=1)",
  residual_whole:"phase32AfterSecond L u q=K++[16]",
  same_suffix:"obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne",
  prior_saved:"have hprior := hfull",
  old_nested_retained:"a,c,R,hQ31,rfl,hac,hp",
  staged_head_rewrite:"rw [h12] at hh",
  short_input:"cases T with",
  length_S_K:"have hSK : S.length=K.length",
  length_L_K:"have hLK : L.length=K.length",
  S_nonempty:"have hSne : S≠[]",
  L_nonempty:"have hLne : L≠[]"
 };for(const [name,t]of Object.entries(anchors))ok("math_boundary:"+name,source.includes(t));
 ok("three_ordered_parents",input.actual_commit.parents.length===3&&eq(input.actual_commit.parents.map(x=>x.sha),input.author_binding.parents));
 ok("actual_current_tree",input.actual_commit.tree.sha===input.author_binding.source_tree);
 ok("four_ancestor_deltas",input.ancestor_checks.length===4&&input.ancestor_checks.every(x=>x.siblings_unchanged));
 return {schema:"p196-head12-preimage-tail-data-validation/v1",status:"PASS",checks_passed:checks.length,checks,execution_context:"CLOUD_V8_TEXT_HASH_METADATA_ONLY",source_sha256:H.sha256(source),compiler_calls:0,kernel_replay_calls:0,intake_calls:0,archive_reads:0,object_bytes_read:0,numerical_enumerations:0};
}