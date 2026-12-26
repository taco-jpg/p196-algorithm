
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifyCycleDecidableRepair(input) {
 const checks=[], records=[];
 const check=(name,condition,evidence={})=>{checks.push({name,pass:!!condition,evidence});if(!condition)throw new Error("FAIL "+name)};
 const count=(s,t)=>s.split(t).length-1;
 const identity=s=>({git_blob:gitBlob(s),utf8_bytes:utf8(s).length});
 const before=input.before,after=input.after,inv=JSON.parse(input.inverse),apiDelta=JSON.parse(input.api_delta);
 const oldApi=JSON.parse(input.old_api),api=JSON.parse(input.api),idx=JSON.parse(input.index);
 check("all_selected_input_git_identities",Object.entries(input.pins).every(([k,v])=>gitBlob(input[k])===v),Object.fromEntries(Object.entries(input.pins).map(([k,v])=>[k,identity(input[k])])));
 check("complete_source_inverse_contains_actual_bodies",inv.before===before&&inv.after===after&&inv.before_sha===gitBlob(before)&&inv.after_sha===gitBlob(after));
 check("three_source_stages",inv.stages.length===3);
 const insertions=[
 "instance (c : Cell) : Decidable (ValidCell c) := by\n  unfold ValidCell\n  infer_instance\n\n",
 "instance (start finish : Nat) (cells : List Cell) :\n    Decidable (ValidPath start finish cells) := by\n  induction cells generalizing start with\n  | nil =>\n      unfold ValidPath\n      infer_instance\n  | cons c cs ih =>\n      unfold ValidPath\n      haveI : Decidable (ValidPath c.target finish cs) := ih c.target\n      infer_instance\n\n",
 "instance (previous current : Cell) : Decidable (ProperCentre previous current) := by\n  unfold ProperCentre\n  infer_instance\n\n"
 ];
 let forward=before;
 inv.stages.forEach((s,i)=>{
  if(count(forward,s.from)!==1||s.occurrences!==1||forward.indexOf(s.from)!==s.position||s.to!==insertions[i]+s.from)throw new Error("Stage not exact pure insertion "+i);
  const old=identity(forward);
  forward=forward.slice(0,s.position)+s.to+forward.slice(s.position+s.from.length);
  records.push({stage:i+1,position:s.position,before:old,after:identity(forward),inserted:identity(insertions[i]),pure_insertion:true,forward_exact:true});
 });
 check("three_pure_insertions_and_intermediate_identities",forward===after,{stages:records});
 let inverse=after;
 for(let i=inv.stages.length-1;i>=0;i--){const s=inv.stages[i];if(inverse.slice(s.position,s.position+s.to.length)!==s.to||count(inverse,s.to)!==1)throw new Error("Inverse stage "+i);inverse=inverse.slice(0,s.position)+s.from+inverse.slice(s.position+s.to.length);}
 check("complete_source_inverse_recovers_original",inverse===before,{original:identity(inverse)});
 check("only_549_added_utf8_bytes",utf8(after).length-utf8(before).length===549&&insertions.reduce((n,s)=>n+utf8(s).length,0)===549);
 const without=insertions.reduce((s,x)=>{if(count(s,x)!==1)throw new Error("Instance not unique");return s.replace(x,"")},after);
 check("every_existing_source_byte_preserved",without===before);
 check("existing_two_instances_preserved_new_count_five",(before.match(/^instance /gm)||[]).length===2&&(after.match(/^instance /gm)||[]).length===5);
 const imp=s=>(s.match(/^import .+$/gm)||[]);
 check("only_std_import_unchanged",JSON.stringify(imp(before))===JSON.stringify(imp(after))&&JSON.stringify(imp(after))===JSON.stringify(["import Std"]));
 const opts=s=>(s.match(/^set_option .+$/gm)||[]);
 check("all_four_resource_and_elaboration_options_unchanged",JSON.stringify(opts(before))===JSON.stringify(opts(after))&&opts(after).length===4,{options:opts(after)});
 check("validcell_instance_exact_constructive_body",count(after,insertions[0])===1);
 check("validcell_preserves_finite_predicate",after.includes("def ValidCell (c : Cell) : Prop :=\n  c.source < 361*65536 ∧ c.target < 361*65536 ∧\n  c.coefficients.length = 8 ∧\n  previousU c.target = coefficient c 0 ∧\n  previousQ c.target = coefficient c 4 ∧\n  (List.range 8).all (fun r => decide (RowLaw c r)) = true"));
 check("rowlaw_decidability_available_before_validcell",after.indexOf("instance (c : Cell) (r : Nat) : Decidable (RowLaw c r)")<after.indexOf(insertions[0]));
 check("validpath_original_recursive_equations_exact",after.includes("def ValidPath (start finish : Nat) : List Cell → Prop\n  | [] => start = finish\n  | c :: cs =>\n      c.source = start ∧ ValidCell c ∧ ValidPath c.target finish cs"));
 check("validpath_instance_exact_structural_induction",count(after,insertions[1])===1);
 check("validpath_generalizes_start_and_preserves_finish",insertions[1].includes("induction cells generalizing start with")&&insertions[1].includes("Decidable (ValidPath start finish cells)"));
 check("validpath_base_is_original_nat_equality",insertions[1].includes("| nil =>\n      unfold ValidPath\n      infer_instance")&&before.includes("| [] => start = finish"));
 check("validpath_cons_uses_exact_tail_and_source_target",insertions[1].includes("haveI : Decidable (ValidPath c.target finish cs) := ih c.target")&&before.includes("c.source = start ∧ ValidCell c ∧ ValidPath c.target finish cs"));
 check("validpath_cell_instance_precedes_recursive_instance",after.indexOf(insertions[0])<after.indexOf(insertions[1]));
 check("propercentre_instance_exact_constructive_body",count(after,insertions[2])===1);
 check("propercentre_delayed_u_condition_preserved",after.includes("coefficient current 0 = previousU current.source ∧\n  highCut current.target 0 = lowCut previous.source 0 ∧"));
 check("propercentre_all_other_port_conditions_preserved",after.includes("previous.target = current.source ∧\n  lowCut current.source 0 = highCut current.source 0 ∧")&&after.includes("[1, 2, 3, 4].all (fun r => decide (OddCentreLaw current r)) = true ∧\n  [5, 6, 7].all\n    (fun r => decide (lowCut current.target r = highCut current.target r)) = true"));
 check("oddcentre_decidability_available_before_propercentre",after.indexOf("instance (c : Cell) (r : Nat) : Decidable (OddCentreLaw c r)")<after.indexOf(insertions[2]));
 const decideProofs=[
 "private theorem fixed_prefix_valid : ValidPath boundary inlet fixedPrefix := by\n  decide",
 "private theorem first_cycle_valid : ValidCell firstCycleCell := by\n  decide",
 "private theorem second_cycle_valid : ValidCell secondCycleCell := by\n  decide",
 "private theorem base_path_valid : ValidPath inlet terminal basePath := by\n  decide",
 "private theorem proper_centre : ProperCentre beforeCentre centre := by\n  decide"
 ];
 check("all_five_original_decide_proof_sites_exact",decideProofs.every(x=>count(before,x)===1&&count(after,x)===1));
 check("no_new_finite_decide_call",(before.match(/\bdecide\b/g)||[]).length===(after.match(/\bdecide\b/g)||[]).length);
 const forbidden=/\b(?:sorry|admit|axiom|unsafe|noncomputable|Classical|native_decide|run_tac|elab)\b/;
 check("new_instances_have_no_unsafe_or_classical_escape",insertions.every(x=>!forbidden.test(x)));
 const publicName="third_growth_local_nine_strip_unbounded",fullHeader="theorem "+publicName+" :\n    LocalCollarWitness 19 ∧\n    (∀ n : Nat, LocalCollarWitness (17+2*n)) ∧\n    (∀ bound : Nat, ∃ j : Nat,\n      bound ≤ j ∧ 18 ≤ j ∧ LocalCollarWitness j)";
 check("exact_unspecialized_closed_public_type",count(before,fullHeader+" := by")===1&&count(after,fullHeader+" := by")===1);
 check("entire_public_proof_and_print_tail_exact",before.slice(before.indexOf(fullHeader))===after.slice(after.indexOf(fullHeader)));
 const ep=api.public_endpoints[0];
 check("api_one_endpoint_zero_arguments_three_conjuncts",api.public_endpoints.length===1&&ep.explicit_arguments===0&&ep.top_level_conjuncts===3&&ep.source_header===fullHeader&&ep.source_boundary===fullHeader+" := by");
 check("full_imported_audit_unspecialized",input.audit.includes("example :\n    "+ep.full_result_type+" := by\n  exact "+ep.fully_qualified)&&count(input.audit,"#print axioms "+ep.fully_qualified)===1);
 check("api_binding_corrected_to_selected_source",api.source_git_blob===gitBlob(after)&&oldApi.source_git_blob===gitBlob(before));
 check("api_delta_contains_actual_whole_files",apiDelta.before===input.old_api&&apiDelta.after===input.api&&apiDelta.before_blob===gitBlob(input.old_api)&&apiDelta.after_blob===gitBlob(input.api));
 const replacementFrom='"source_git_blob": "'+gitBlob(before)+'"',replacementTo='"source_git_blob": "'+gitBlob(after)+'"';
 check("api_single_literal_forward_inverse_exact",count(input.old_api,replacementFrom)===1&&count(input.api,replacementTo)===1&&input.old_api.replace(replacementFrom,replacementTo)===input.api&&input.api.replace(replacementTo,replacementFrom)===input.old_api);
 const oldNormalized={...oldApi,source_git_blob:api.source_git_blob};
 check("every_other_api_field_unchanged",JSON.stringify(oldNormalized)===JSON.stringify(api));
 check("selected_index_binds_final_source_api_and_original_history",idx.source===gitBlob(after)&&idx.original_source===gitBlob(before)&&idx.api===gitBlob(input.api)&&idx.inherited_original_api===gitBlob(input.old_api)&&idx.full_inverse===gitBlob(input.inverse)&&idx.api_pin_inverse===gitBlob(input.api_delta)&&idx.full_audit===gitBlob(input.audit));
 check("eight_rows_seven_joins_and_model_clocks_unchanged",JSON.stringify(api.state_schema)===JSON.stringify(oldApi.state_schema)&&api.state_schema.row_count===8&&api.state_schema.joins===7&&JSON.stringify(api.state_schema.clocks)==="[1,0,0,0,1,0,0,0]");
 check("local_model_scope_preserved",api.claimed_scope.canonical_numeral_history_at_pumped_widths===false&&api.claimed_scope.original196_membership===false&&api.claimed_scope.mod11_or_mod3_preservation_for_pumping===false&&api.claimed_scope.finite_maximum_j_at_17===false);
 check("source_native_pending_and_successful_controls_reuse_explicit",api.status==="SOURCE_ONLY_NATIVE_PENDING"&&after.includes("SOURCE_ONLY_NATIVE_PENDING")&&idx.original198_two_successful_controls_must_be_reused===true);
 return {schema:"p196-cycle-decidability-independent-mechanical-v1",reviewer:"/root/current_gaps",status:"PASS_SOURCE_API_NATIVE_PENDING",check_count:checks.length,passed:checks.length,failed:0,checks,source_stage_records:records,source_bytes:{original:identity(before),repaired:identity(after)},api_binding:{original_api:gitBlob(input.old_api),corrected_api:gitBlob(input.api),selected_source:gitBlob(after),stale_binding:false,exact_single_literal_correction:true},scope:{lean_execution:0,python_execution:0,controller_execution:0,finite_census_execution:0,original_log_acquisition:0,artifact_payload_acquisition:0,accepted_control_replay:0,ref_actions:0},method:"Independent exact-source transformation, complete forward/inverse reconstruction, source-level constructive instance and full-public-API review; no native elaboration or runtime-fit assertion."};
}
