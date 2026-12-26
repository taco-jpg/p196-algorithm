function validateA0aa(input,H) {
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const p=input.files,b=input.binding,c=input.commit,dep=JSON.parse(p["dependency_bindings.json"]),api=JSON.parse(p["api_contracts.json"]),src=p["RootEightPhaseFortyThreeTwoLateZero.lean"],ins=H.inspectLeanSource(src);
 const core605=JSON.parse(p["authority/core605.json"]),core607=JSON.parse(input.core607);
 add("source_exact",H.sha256(src)==="a0aa7e60699b8c0d720b932cc6e9b2401593e293d1742853afed00cc27a30bbc"&&H.utf8(src).length===14127);
 add("author_binding_exact",H.sha256(input.bindingText)==="abed005e16939cf23f2ccedfa396ce965152f473878ba4fd3e83d98aa979615c");
 add("manifest_exact",H.sha256(p["manifest.json"])==="68a488a0166fb9e5646492abf78643ac0a0270de916f2dee141a1bc03e3cdb9e");
 add("actual_commit_tree",c.sha===b.commit&&c.commit.tree.sha===b.tree);
 add("sole_exact_parent",c.parents.length===1&&c.parents[0].sha==="ee4a3cc4090107928167728f66b5787c38a67be6");
 add("exact_added_paths",c.files.length===64&&c.files.every(x=>x.status==="added"&&x.filename.startsWith(b.prefix+"/")));
 add("all64_files",Object.keys(p).length===64&&b.entries.length===64);
 for(const e of b.entries){const t=p[e.relative_path],r=c.files.find(x=>x.filename===e.path);
  add("file_content:"+e.relative_path,typeof t==="string"&&H.sha256(t)===e.sha256&&H.utf8(t).length===e.bytes);
  add("current_tree:"+e.relative_path,r&&r.sha===e.git_blob&&r.status==="added");
 }
 add("full_packet_bytes",Object.values(p).reduce((n,t)=>n+H.utf8(t).length,0)===1682185);
 add("historical605_exact",H.sha256(p["authority/core605.json"])==="f9c771457b7aaf543c5b2cad0375943b38c243889f9934631cfb727b540f9c19");
 add("current607_exact",H.sha256(input.core607)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 add("authority_counts",core605.accepted_count===605&&core607.accepted_count===607);
 add("twenty_four_full_sources",dep.support_sources.length===24);
 let ac=0,pe=0;
 for(const x of dep.support_sources){
  const t=p[x.path];add("supplier_source:"+x.module,H.sha256(t)===x.sha256&&H.utf8(t).length===x.bytes);
  add("supplier_imports:"+x.module,JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(x.imports));
  const a=core605.pairs.find(y=>y.module===x.module),n=core607.pairs.find(y=>y.module===x.module);
  if(x.accepted605_tuple){ac++;add("historical_tuple:"+x.module,JSON.stringify(a)===JSON.stringify(x.accepted605_tuple));add("current607_tuple:"+x.module,JSON.stringify(n)===JSON.stringify(x.accepted605_tuple));}
  else {pe++;add("pending_not_promoted:"+x.module,!a&&!n&&x.status==="SOURCE_ONLY_NATIVE_PENDING");}
 }
 add("fifteen_accepted_nine_pending",ac===15&&pe===9);
 add("thirty_six_full_apis",api.length===36);
 for(const x of api){const sup=dep.support_sources.find(y=>y.module===x.module),t=sup&&p[sup.path];
  add("api_source:"+x.name,sup&&sup.sha256===x.source_sha256&&sup.git_blob===x.source_git_blob);
  add("api_literal:"+x.name,t&&t.includes(x.text)&&H.sha256(x.text)===x.text_sha256);
 }
 add("one_direct_import",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroFollowing"]));
 add("five_bodies_three_audits",Object.keys(ins.declarations).length===5&&ins.audits.length===3);
 add("all_headers_exact",JSON.stringify(ins.declarations)===JSON.stringify(JSON.parse(p["complete_headers.json"])));
 add("no_proof_placeholder_or_query",!/\b(sorry|admit|axiom|native_decide)\b|#eval/.test(src));
 add("three_new_definitions",JSON.parse(p["complete_definitions.json"]).length===3);
 for(const x of dep.adopted_full_reviews)add("full_adopted_peer:"+x.path,H.sha256(p[x.path])===x.sha256&&H.utf8(p[x.path]).length===x.bytes);
 add("prior182f_cap_peer_exact",H.sha256(p["adopted_peers/composition_cap_peer.json"])==="40ede75a39e2b73ed73468f4b7f481c3fd74e941133d18432b5c4c51db0d2932");
 add("priorfb88_cap_peer_exact",H.sha256(p["adopted_peers/zero_following_cap_peer.json"])==="6671d8a671518987886842ebdf88227bce017318e26dd9d1135dd6f6ebf3c340");
 const rec=JSON.parse(p["accepted604/receipt.json"]),res=JSON.parse(p["accepted604/original_result.json"]);
 add("original604_receipt_exact",H.sha256(p["accepted604/receipt.json"])==="fbe5505b3c3ba5a13f9f092b66621a50ac9a2d192a3c5be85be2da73e8f531b6");
 add("original604_result_exact",H.sha256(p["accepted604/original_result.json"])==="c23c12a08c84a28413632f32871ed778f5d686345fe72a8bb2b9dac4e5e0367b");
 add("original604_source_tuple",rec.source_sha256==="e2dd99aed1d1d6e69e4cd8cb610fddadae1b795dff7c9b92c11c5f4c664fd5be"&&res.source_sha256===rec.source_sha256);
 add("original604_object_tuple",rec.olean_sha256==="b3bdd4177b93781d08d716faa89b8298edad5901d4ef9dc8762112328903b87f"&&res.object_sha256===rec.olean_sha256);
 add("original604_compile_checker_receipts",rec.passed===true&&rec.steps.length===2&&rec.steps.every(x=>x.exit_code===0)&&rec.axiom_audit_passed===true);
 add("actual604_context603",res.accepted_context.count===603);
 const raw=Object.values(ins.declarations).find(x=>x.header.startsWith("theorem phase46_phase48_seven_five_six_ports")).header;
 add("raw_preserves_two_complete_records",raw.includes("SixPhase46Sources W V A 1 0 ∧\n      SixPhase48Sources A.tail D E 1 0 ∧ SevenFiveSixPorts W A D E"));
 add("actual_reverse_ports_assumed",raw.includes("exitCarry A.tail.reverse 1=0")&&raw.includes("exitCarry E.tail.reverse 0=0"));
 add("whole_terminal4_retained",src.includes("have hres : sixPhase48Residual Y 5=H++[4]"));
 add("literal_low0_residual",api.find(x=>x.name==="sixPhase48Residual").text.includes("digits Y 0"));
 add("five_cons_witnesses_reflexive",(src.match(/=> exact ⟨[a-z],[A-Z],rfl⟩/g)||[]).length===5);
 add("both_aligned_head_aliases_explicit",src.includes("change n=w%10+(w+exitCarry P.reverse 1)%10 at hh")&&src.includes("change y=(z+1)%10+(z+exitCarry R.reverse 1)%10 at hh"));
 add("actual_N_and_Y_reverse_inlets",src.includes("exitCarry (n::O).reverse 1=(n+u)/10")&&src.includes("exitCarry (y::S).reverse 0=(y+s)/10"));
 add("five_actual_suffix_carries",["P.reverse 1","O.reverse 1","R.reverse 1","S.reverse 0","T.reverse 0"].every(t=>src.includes("exitCarry "+t)));
 add("bounded_and_nonempty_guards",["hWne rfl","hNne rfl","hZtwo","hYtwo","hHtwo"].every(t=>src.includes(t)));
 add("raw_constructor_eight_fields",src.includes("refine ⟨h46keep,h48keep,?_,?_,?_,?_,?_,?_,?_,?_⟩"));
 add("physical_preserves_both_parent_predicates",src.includes("TwoUniformFilteredTrace Q ∧ TwoZeroFollowingTrace Q ∧ TwoLateZeroPorts Q"));
 add("same_W_from_actual_Q45",src.includes("simpa only [h45,hUword,List.tail_cons] using hWfive"));
 add("same_L_from_saved_formula",src.includes("have hformula := hzero.2.1")&&src.includes("have hsum := hzero.1"));
 add("early_actual_row_projection",src.includes("hprior.1.2.2.2.2.2.2.2")&&src.includes("hEarly hLzero"));
 add("terminal2_full_prior_preserved",src.includes("SecondNineContinuationTrace Q ∧ TwoLateZeroTrace Q")&&src.includes("Q h P hrow12 h9"));
 add("new_module_does_not_call_physical_K6_wrapper",!src.includes("returning_phase43_six_later_heads"));
 add("no_source_change_recorded",H.sha256(input.subjectSource)===H.sha256(src));
 return {schema:"p196-independent-source-data-checks-v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",checks_count:checks.length,checks,execution:{compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,proof_replays:0,scalar_enumerations:0,ref_mutations:0}};
}