function verifyNineFourteenProfile(I,H){
 const checks=[];const ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,detail});
 const S=I.source.content,A=I.audit.content,P=I.provenance;
 const declarations=text=>{
   const ms=[...text.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)\b/gm)];
   const out={};
   for(let i=0;i<ms.length;i++){
     const start=ms[i].index,end=i+1<ms.length?ms[i+1].index:text.indexOf("\n#print axioms",start);
     let block=text.slice(start,end<0?text.length:end).replace(/\n\/--[\s\S]*?-\//g,"").trimEnd();
     const sigStart=ms[i][0].length,assign=block.indexOf(":=");
     out[ms[i][3]]={private:!!ms[i][1],kind:ms[i][2],block,type:block.slice(sigStart,assign).trim()};
   } return out;
 };
 const d=declarations(S),donor=declarations(I.donor.content);
 for(const [label,r] of Object.entries(I.records)){
   const got=H(r.content);
   ck(label+"_byte_pin",got.bytes===r.pin.bytes);
   ck(label+"_sha256_pin",got.sha256===r.pin.sha256);
   ck(label+"_git_blob_pin",got.git_blob===r.pin.git_blob&&got.git_blob===r.api_git_blob);
 }
 ck("expected_source_pin",H(S).sha256===I.expected_source_sha256);
 ck("expected_audit_pin",H(A).sha256===I.expected_audit_sha256);
 const imports=t=>[...t.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 ck("foundation_only_source_import",JSON.stringify(imports(S))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 ck("audit_import_current_module",JSON.stringify(imports(A))===JSON.stringify([I.module]));
 ck("namespace_exact",S.includes("namespace "+I.module+"\n")&&S.trimEnd().endsWith("end "+I.module));
 ck("public_inventory",JSON.stringify(Object.entries(d).filter(([n,v])=>!v.private).map(([n])=>n))===JSON.stringify([I.short_endpoint]));
 ck("private_inventory",Object.values(d).filter(x=>x.private).length===20&&Object.keys(d).length===21);
 const pub=d[I.short_endpoint],typ=pub.type;
 const examples=[...A.matchAll(/^example\b/gm)];
 ck("one_complete_audit_example",examples.length===1);
 const auditType=A.slice(examples[0].index+"example".length,A.indexOf(":=",examples[0].index)).trim();
 ck("full_raw_trimmed_type_equality",typ===auditType);
 ck("type_expected_1585_utf8_bytes",H(typ).bytes===1585);
 ck("type_expected_digest",H(typ).sha256==="fb3a41816f00dfc574444cbbded5b8fe8628d81e7b978d197293fc7e8f71fd06");
 const inputs=["k","W","d","hk","hc","hW","h0","h1","h2","h3"];
 const argGroups=[...typ.slice(0,typ.indexOf(":\n    ∃")).matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
 ck("ten_original_arguments",JSON.stringify(argGroups)===JSON.stringify(inputs));
 ck("direct_audit_application",A.includes(I.endpoint+" "+inputs.join(" ")+"\n"));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
   ck("source_option_"+option,S.includes("set_option "+option+"\n"));
   ck("audit_option_"+option,A.includes("set_option "+option+"\n"));
 }
 const prints=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
 ck("source_axiom_command_exact",JSON.stringify(prints(S))===JSON.stringify([I.endpoint]));
 ck("audit_axiom_command_exact",JSON.stringify(prints(A))===JSON.stringify([I.endpoint]));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_custom_axioms_or_native_tactics",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
 ck("no_opaque_external_or_code_generation",!/\b(opaque|extern|run_tac|run_cmd|implemented_by)\b/.test(code));

 for(const [id,snippet] of Object.entries({
 positive_clock:"(hk : 0 < k)",same_current:"(hc : Canonical (orbit 196 k) d W)",
 current_width:"(hW : 5 ≤ W)",same_predecessor:"Canonical (orbit 196 (k-1)) a L",
 predecessor_admissibility:"Admissible L (columnSum a L) ∧ 4 ≤ L",
 next_width:"nextWidth (columnSum a L) L = W",
 all_columns:"(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)",
 ng_clock_and_width:"carry (columnSum a L) L = 0 ∧ L = W",
 g_clock_and_width:"carry (columnSum a L) L = 1 ∧ L+1 = W",
 ng_row:"[4, 17, 4, 9+5*b]",ng_low:"[0, 0, 1, 0, b]",ng_high:"[0, 1, 0, 1, 1]",
 g_row:"[18, 5+9*b, 5+9*c, 4+9*e]",g_low:"[0, 1, b, c, e]",g_high:"[1, b, c, e, f]",
 g_four_bits:"b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1"
 }))ck("public_"+id,typ.includes(snippet));
 const reuse=[];
 for(const r of P.reused_helpers){
   ck("reuse_"+r.name,d[r.name].block===donor[r.name].block);
   const pin=H(d[r.name].block+"\n\n");
   ck("provenance_helper_hash_"+r.name,pin.sha256===r.body_sha256);
   ck("no_new_helper_credit_"+r.name,r.new_mathematical_credit===false);
   reuse.push({name:r.name,...pin,source_commit:r.source_commit,source_path:r.source_path,
     hash_convention:"Complete declaration including two trailing newlines; following declaration doc comment excluded.",complete_byte_equality:true,new_independent_proof_credit:false});
 }
 for(const n of ["growing_fourteen_second","growing_ten_third","growing_nine_fourth"]){
   ck(n+"_actual_backward_cut",d[n].block.includes("_hback :"));
   ck(n+"_binary_cases",d[n].block.includes("rcases "));
   ck(n+"_ordinary_omega",d[n].block.includes("omega")&&!d[n].block.includes("native_decide"));
 }
 ck("ng_same_four_cells",["ng_0_0_9","ng_0_1_14","ng_1_0_10","ng_0_1_9"].every(n=>d.nongrowing_profile.block.includes(n)));
 ck("growth_same_three_emissions",[1,2,3].every(i=>d.growing_profile.block.includes("growing_emission p L "+i)));
 ck("growth_same_high_transitions",[1,2,3].every(i=>d.growing_profile.block.includes("high_transition p L "+i)));
 ck("growth_low_carry_transport",d.growing_profile.block.includes("ht.trans (five_nine_low_carry")&&d.growing_profile.block.includes("ht.trans (four_nine_low_carry"));
 ck("actual_positive_orbit",d.actual_predecessor.block.includes("DecimalDigits.orbit_positive 196"));
 ck("actual_accepted_representation_next",d.actual_predecessor.block.includes("representation_next (orbit 196 k)"));
 ck("actual_width_canonical_uniqueness",d.actual_predecessor.block.split("decimalLength_of_canonical").length===3);
 ck("actual_same_column_uniqueness",d.same_canonical_columns.block.includes("value_injective")&&d.actual_predecessor.block.includes("same_canonical_columns"));
 ck("actual_predecessor_width_from_maximum",d.actual_predecessor.block.includes("nextWidth (columnSum a L) L ≤ L+1")&&d.actual_predecessor.block.includes("have hL : 4 ≤ L"));
 ck("public_witness_retained",pub.block.includes("refine ⟨a, L, hprev, ha, hL, hstep, he, ?_⟩"));
 ck("public_exhaustive_clock_split",pub.block.includes("by_cases hng : carry (columnSum a L) L = 0")&&pub.block.includes("carry_bounded"));
 ck("ng_width_literal",pub.block.includes("[nextWidth, if_pos hng]"));
 ck("g_width_literal",pub.block.includes("[nextWidth, if_neg hng]"));
 ck("author_status_truthful",I.author.status==="SOURCE_TEXT_AND_DISPLAYED_IDENTITIES_ONLY"&&I.author.native_acceptance===false&&I.author.necessity_proof_verified===false);
 ck("source_only_provenance",P.status==="SOURCE_ONLY_NATIVE_PENDING"&&P.native_invocations===0);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
  module:I.module,endpoints:[I.endpoint],full_public_types:{[I.endpoint]:typ},full_expanded_types:{[I.endpoint]:auditType},
  type_pins:{[I.endpoint]:H(typ)},reused_helpers:reuse,declarations:Object.fromEntries(Object.entries(d).map(([n,v])=>[n,{private:v.private,kind:v.kind,type:v.type,pin:H(v.block)}]))};
}
