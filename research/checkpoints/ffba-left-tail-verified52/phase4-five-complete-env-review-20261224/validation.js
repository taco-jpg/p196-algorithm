function validatePhaseFourFive(input, sha256, utf8) {
  "use strict";
  const checks=[];
  const check=(name,ok,detail=null)=>checks.push({name,passed:ok===true,detail});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>Array.from(s.matchAll(/^import ([^\s]+)\s*$/gm),m=>m[1]);
  const header=(s,name)=>{
    const m=new RegExp("^theorem "+name+"\\b","m").exec(s);
    if(!m)return null;
    const stop=s.indexOf(" := by",m.index);
    return stop<0?null:s.slice(m.index,stop);
  };
  const withoutComments=s=>{
    let result="",depth=0,line=false;
    for(let n=0;n<s.length;n++){
      const pair=s.slice(n,n+2);
      if(line){if(s[n]==="\n"){line=false;result+="\n";}else result+=" ";continue;}
      if(depth){if(pair==="/-"){depth++;result+="  ";n++;}else if(pair==="-/"){depth--;result+="  ";n++;}else result+=s[n]==="\n"?"\n":" ";continue;}
      if(pair==="/-"){depth=1;result+="  ";n++;continue;}
      if(pair==="--"){line=true;result+="  ";n++;continue;}
      result+=s[n];
    }
    return result;
  };
  check("candidate_commit",input.candidate.sha==="c494341318448d039d24491951918eb26de55136");
  check("candidate_tree",input.candidate.tree.sha==="5dbddcd415c0a95c21ca194b755131c6d2d225de");
  check("candidate_parents",JSON.stringify(input.candidate.parents.map(x=>x.sha))===JSON.stringify(["3869bfce1be6d31a13d965044bd4b321f30528c9","c576a6869ab79a5b9689b1620739e630108e3484"]));
  check("candidate_prefix",input.prefix==="research/checkpoints/ffba-left-tail-verified52/phase4-five-complete-source-20261224");
  check("actual_packet_tree",input.packet_tree.sha==="962b9f3234d20861a5672c6e03f6549556eb6680"&&input.packet_tree.truncated===false);
  check("path_walk_final",input.path_walk.length===4&&input.path_walk[3].tree===input.packet_tree.sha);
  const actual=input.packet_tree.tree.filter(x=>x.type==="blob");
  check("six_author_files",actual.length===6&&input.author_files.length===6);
  check("author_paths_unique",new Set(input.author_files.map(x=>x.path)).size===6);
  for(const f of input.author_files){
    const row=actual.find(x=>x.path===f.path);
    check("actual_tree_blob:"+f.path,!!row&&row.sha===f.git_blob_sha&&row.mode==="100644");
    check("exact_utf8_size:"+f.path,!!row&&utf8(f.text).length===f.utf8_bytes&&row.size===f.utf8_bytes);
    check("exact_sha256:"+f.path,sha256(f.text)===f.sha256);
  }
  const file=p=>input.author_files.find(x=>x.path===p);
  const manifest=JSON.parse(file("manifest.json").text);
  const dep=JSON.parse(file("dependency_bindings.json").text);
  const endpoints=JSON.parse(file("endpoint_statements.json").text);
  const context=JSON.parse(file("source_review_context.json").text);
  const module=manifest.modules[0],s=input.source;
  check("manifest_scope",manifest.module_count===1&&manifest.endpoint_audit_count===3&&manifest.accepted_count===461&&manifest.p196_decided===false);
  check("source_only_status",manifest.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_COMPLETION32"&&context.compile==="PENDING"&&context.selected_in_completion32===false);
  check("module_identity",module.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFourFiveComplete");
  check("source_sha256",sha256(s)==="ca774b4efaf35d65617aef2cce19c06781a53fb5ef6775f6962454138549039f"&&sha256(s)===module.source_sha256);
  check("source_utf8_size",utf8(s).length===10035&&module.source_utf8_bytes===10035);
  check("source_file_identity",file(module.source_path).text===s);
  check("exact_imports",JSON.stringify(imports(s))===JSON.stringify(module.imports)&&JSON.stringify(module.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSixComplete","P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic","Lean.PrivateName"]));
  check("endpoint_count",endpoints.length===3&&module.endpoints.length===3);
  for(const e of endpoints){
    const leaf=e.endpoint.split(".").pop();
    check("endpoint_header:"+leaf,header(s,leaf)===e.statement);
    check("endpoint_module:"+leaf,e.module===module.module&&module.endpoints.includes(e.endpoint));
  }
  const clean=withoutComments(s);
  check("three_public_theorems",Array.from(clean.matchAll(/^theorem \w+/gm)).length===3);
  check("two_word_definitions",Array.from(clean.matchAll(/^def \w+/gm)).length===2);
  check("one_private_alias",Array.from(clean.matchAll(/^macro /gm)).length===1);
  check("no_bypass_tokens",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra|run_tac)\b/.test(clean)&&!/^#eval\b/m.test(clean));
  const prints=Array.from(clean.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
  check("three_exact_print_commands",JSON.stringify(prints)===JSON.stringify(["PhaseFourFiveComplete.phase4_ten_complete_prefix","PhaseFourFiveComplete.phase4_three_seven_complete_predecessor","returning_phase4_five_six_seven_complete_cut"]));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("source_option:"+option,s.includes(option));
  check("accounting_namespace_open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("exact_private_name",s.includes("`P196.UniformCapLeftTailDynamics.RootEightBackwardArithmetic\n    `UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"));
  check("accepted_context",input.accepted_core_count===461&&input.accepted_core_sha256==="b9b6f42f571d3e979fa1b1615b8c49ffaf5502055b5ae1cda837623e68ad6ab5");
  check("five_accepted_api_sources",input.accepted.length===5);
  for(const a of input.accepted){
    check("accepted_source_hash:"+a.module,sha256(a.text)===a.source_sha256);
    check("accepted_source_size:"+a.module,utf8(a.text).length===a.utf8_bytes);
    check("accepted_source_imports:"+a.module,JSON.stringify(imports(a.text))===JSON.stringify(a.imports));
    check("accepted_object_pin_present:"+a.module,/^[0-9a-f]{64}$/.test(a.object_sha256));
  }
  check("two_pending_dependency_sources",input.pending.length===2);
  for(const p of input.pending){
    const review=JSON.parse(p.review_text);
    check("pending_source_hash:"+p.module,sha256(p.source_text)===p.source_sha256);
    check("adopted_review_hash:"+p.module,sha256(p.review_text)===p.review_sha256);
    check("adopted_review_subject:"+p.module,review.candidate.source_sha256===p.source_sha256&&review.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
    check("pending_gate_retained:"+p.module,p.status==="PENDING_OWN_NATIVE_GATE");
  }
  check("direct_pending_binding",dep.pending_direct.length===1&&dep.pending_direct[0].source_sha256===input.pending[0].source_sha256&&dep.pending_direct[0].independent_review_sha256===input.pending[0].review_sha256);
  const backward=input.accepted.find(x=>x.module.endsWith(".RootEightBackwardArithmetic")).text;
  check("accepted_inverse_signature",backward.includes("private theorem digit_preimage_pair (x k d : Nat)\n    (hx : x≤18) (hk : k≤1) (hd : d≤8)\n    (h : (x+k)/10+x%10=d ∨ (x+k)/10+(x+1)%10=d+1) :\n    x=d ∨ x=d+9"));
  check("accepted_inverse_call_two",s.includes("ffba_phase4_digit_preimage v c 2 hv hc (by decide)\n            (Or.inl (by omega))"));
  check("accepted_inverse_call_six",s.includes("ffba_phase4_digit_preimage v c 6 hv hc (by decide)\n            (Or.inl (by omega))"));
  const template=input.accepted.find(x=>x.module.endsWith(".PhaseFourNinePrefix")).text;
  const fields=[
    "(tableFrame 4).lowIn=0",
    "(tableFrame 4).highLeft0=[1]",
    "(tableFrame 4).highLeft1=[2]",
    "(tableFrame 4).highRight0=[]",
    "(tableFrame 4).targetLeft=[]",
    "(tableFrame 4).targetRight.length=1"
  ];
  for(const field of fields)check("accepted_frame_field:"+field,s.includes(field)&&template.includes(field));
  check("physical_frame_arguments",s.includes("Accept (leftFrame (tableFrame 4) 1 5 10)")&&template.includes("Accept (leftFrame (tableFrame 4) 1 5 10)"));
  check("source_and_target_collars",s.includes("(L++[14,14]) (Z++[10,10])"));
  check("true_reverse_one_inlet",s.includes("let c := exitCarry C.reverse 1")&&s.includes("(digits L.reverse 1).reverse")&&s.includes("exitCarry (v::C).reverse 1=(v+c)/10"));
  check("carry_selected_left_pad",s.includes("[1+exitCarry L.reverse 1]")&&s.includes("have he : exitCarry L.reverse 1=1 := by omega"));
  check("full_terminal_equation",s.includes("phase4Prefix L++[10,10]=(Z++[10])++[10,10]"));
  check("cancel_identical_two_cells",s.includes("exact List.append_cancel_right he"));
  check("equal_length_zip_split",s.includes("(l₁' := [5,5]) (l₂' := [5,5]) hlen"));
  check("same_tail_residual",s.includes("phase4Residual C v=B++[10]")&&s.includes("exitCarry L 0=exitCarry C (v/10)"));
  check("empty_L_explicit",s.includes("| nil =>")&&s.includes("rcases hb with rfl|rfl <;> omega"));
  check("empty_C_full_length",s.includes("have he := congrArg List.length hfull")&&s.includes("exact hBne (List.length_eq_zero_iff.mp (by omega))"));
  const oldHeader=header(input.pending[0].source_text,"returning_phase5_six_seven_complete_cut");
  const newHeader=header(s,"returning_phase4_five_six_seven_complete_cut");
  const oldBody=norm(oldHeader.slice(oldHeader.indexOf("bounded U")));
  const newPrior=norm(newHeader.slice(newHeader.indexOf("bounded U"),newHeader.indexOf("      bounded C")));
  check("all_prior_physical_conjuncts_preserved",newPrior===oldBody+" ∧");
  check("single_original_Q_producer",(s.match(/returning_phase5_six_seven_complete_cut Q h/g)||[]).length===1);
  check("actual_phase4_edge",s.includes("have h4 := h 4 (by decide)")&&s.includes("(Q 4++[14,14]) (Q 5++[10,10]) at h4"));
  check("same_B_producer_arguments",s.includes("(Q 4) B b hQ4 hBne hb hmap4'"));
  check("actual_branch_projection",s.includes("exact Or.inl he.2.1")&&s.includes("exact Or.inr he.2.1"));
  const priorNames="hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest";
  const compact=s.replace(/\s/g,"");
  check("prior_tuple_obtained_once",compact.includes("obtain⟨U,a,A,b,B,"+priorNames+"⟩:=returning_phase5_six_seven_complete_cutQh"));
  check("full_original_tuple_returned",compact.includes("exact⟨U,a,A,b,B,v,C,"+priorNames+",hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r⟩"));
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196-phase4-five-independent-text-validation/v1",status:failed.length?"FAIL_CLOUD_TEXT_DATA_ONLY":"PASS_CLOUD_TEXT_DATA_ONLY",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,results:checks,execution:{runtime:"CLOUD_V8_TEXT_AND_JSON_ONLY",native_invocations:0,lean_compiler_calls:0,checker_calls:0,proof_calls:0,numeric_queries:0,scalar_enumerations:0,intake_calls:0,accepted_object_reads:0,artifact_downloads:0,source_edits:0,ref_updates:0},limitations:["Text/hash checks do not execute Lean or establish native proof acceptance.","Mathematical and API findings are documented separately in review.json."]};
}
