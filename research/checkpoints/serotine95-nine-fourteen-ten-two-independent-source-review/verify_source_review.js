function reviewNineFourteenTenTwo(I,pin) {
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const okpin=(s,p)=>{const h=pin(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1)};
 const count=(s,p)=>s.split(p).length-1;
 const pub="actual196_nine_fourteen_ten_two_three_predecessor_profile";
 const module="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile",fqn=module+"."+pub;
 const S=I.source.content,A=I.audit.content,asm=I.assembly;
 ck("paired_source_pin",okpin(S,I.source));
 ck("paired_audit_pin",okpin(A,I.audit));
 ck("same_source_audit_origin",I.source.commit==="da2328abba2bae013f86400a8970a9afc3193b86"&&I.audit.commit===I.source.commit);
 ck("source_imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile"]));
 ck("audit_import",eq([...A.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
 ck("public_inventory",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[pub]));
 const names=[...S.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(m=>m[1]);
 ck("private_inventory_26",names.length===26&&new Set(names).size===26);
 const newNames=["ng_1_0_11","ng_0_0_12","growing_twelve_after_six","growing_five_after_affine_six","nongrowing_four_seventeen_four_eleven","nongrowing_two_eight_twelve_five","growing_two_eight_twelve_five"];
 ck("private_partition",asm.reused_declarations.length===19&&eq(names.filter(n=>!asm.reused_declarations.some(r=>r.name===n)),newNames));
 const ty=(text,marker)=>{const i=text.indexOf(marker);if(i<0)throw Error("missing type marker");const st=i+marker.length,en=text.indexOf(":=",st);if(en<0)throw Error("missing proof delimiter");return text.slice(st,en)};
 const raw=ty(S,"theorem "+pub),rawAudit=ty(A,"example"),full=raw.trim();
 ck("raw_type_identity",raw===rawAudit);
 ck("source_type_author_raw_map",raw===I.api.raw_public_types[fqn]);
 ck("audit_type_author_raw_map",rawAudit===I.api.raw_expanded_types[fqn]);
 ck("trimmed_type_maps",full===I.api.full_public_types[fqn]&&full===I.api.full_expanded_types[fqn]);
 ck("type_2897_bytes_and_hash",pin(full).bytes===2897&&okpin(full,I.api.type_pin));
 ck("three_same_orbit_witnesses",["Canonical (orbit 196 (k-1)) a W","Canonical (orbit 196 (k-2)) b W","Canonical (orbit 196 (k-3)) c L"].every(x=>full.includes(x)));
 ck("three_whole_column_joins",(full.match(/∀ i : Nat, i < W →/g)||[]).length===3);
 ck("growth_bit_is_actual_carry",full.includes("z = carry (columnSum c L) (L-1)"));
 const binders=raw.slice(0,raw.indexOf(" :\n    ∃"));
 const args=[...binders.matchAll(/\(([\w ]+) : /g)].flatMap(m=>m[1].split(" "));
 ck("ten_argument_order",eq(args,["k","W","d","hk","hc","hW","h0","h1","h2","h3"]));
 ck("audit_applies_all_arguments",new RegExp("exact "+fqn.replaceAll(".","\\.")+"\\s+k W d hk hc hW h0 h1 h2 h3\\s").test(A));
 for(const[name,text]of [["source",S],["audit",A]]){
  ck(name+"_options",eq([...text.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
  ck(name+"_axiom_print",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fqn]));
  const code=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck(name+"_no_holes_unsafe_axioms_evaluation",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|#(?:eval|reduce)|run_tac/.test(code));
 }
 ck("source_print_inside_namespace",S.indexOf("#print axioms "+fqn)<S.lastIndexOf("\nend "+module)&&count(S,"\nnamespace "+module+"\n")===1&&count(S,"\nend "+module)===1);
 ck("audit_has_no_condensed_alias",!/\babbrev\b|\bdef\b|\btheorem\b/.test(A));
 ck("assembly_header",S.startsWith(asm.header));
 ck("assembly_public_type",raw.trimEnd()===asm.public_type);
 ck("assembly_public_proof",count(S,asm.public_proof)===1);
 ck("assembly_scalar_region",count(S,asm.scalar_region)===1);
 for(let j=0;j<asm.new_profiles.length;j++)ck("assembly_new_profile_"+j,count(S,asm.new_profiles[j])===1);
 for(const[k,d]of Object.entries(I.donors))ck("donor_"+k+"_pin",okpin(d.content,d));
 for(const[k,text]of Object.entries(I.donor_peer_reports)){
  const r=JSON.parse(text),d=I.donors[k];
  ck("genuine_peer_"+k+"_pin",okpin(text,I.peer_bindings[k]));
  ck("genuine_peer_"+k+"_origin",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===d.commit&&r.source.commit===d.commit&&r.source.path===d.path&&okpin(d.content,r.source));
 }
 const reuse=[];
 for(const r of asm.reused_declarations){
  const d=I.donors[r.origin_key];
  ck("reuse_"+r.name+"_source",count(S,r.body)===1);
  ck("reuse_"+r.name+"_donor",!!d&&count(d.content,r.body)===1);
  ck("reuse_"+r.name+"_body_pin",okpin(r.body,r.body_pin));
  ck("reuse_"+r.name+"_origin",!!d&&r.origin_commit===d.commit&&r.origin_path===d.path);
  reuse.push({name:r.name,origin_commit:r.origin_commit,origin_path:r.origin_path,...pin(r.body)});
 }

 const depName="actual196_returned_nine_fourteen_incoming_profile",depFqn="P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile."+depName;
 const depType=ty(I.donors.returnedNine.content,"theorem "+depName).trim(),depPeer=JSON.parse(I.donor_peer_reports.returnedNine);
 ck("imported_supplier_full_type",depType===depPeer.full_public_types[depFqn]&&depType===depPeer.full_expanded_types[depFqn]);
 ck("first_edge_public_call",count(S,"ReturnedNineFourteenIncomingProfile."+depName)===1&&S.includes("k W 1 0 d (by omega) hc hW (by decide) (by decide) h0 h1"));
 ck("first_growth_rejected_by_actual_w_zero",S.includes("rcases hAgrow with ⟨_hgA, _hwidthA, _hv, hfalse, _hprofile⟩\n    omega")&&depType.includes("v = 1 ∧ w = 1"));
 ck("second_actual_predecessor_same_a",S.includes("actual_predecessor (k-1) W a (by omega) hprevA hW"));
 ck("third_actual_predecessor_same_b",S.includes("actual_predecessor (k-2) W b (by omega) hprevB hW"));
 ck("subtracted_times",S.includes("have htime2 : k-1-1 = k-2 := by omega")&&S.includes("have htime3 : k-2-1 = k-3 := by omega"));
 ck("second_clock_actual_carry_bound",S.includes("have hbound := carry_bounded (columnSum b LB) LB haB.2.2.1 LB (Nat.le_refl LB)")&&S.includes("growing_four_seventeen_impossible (columnSum b LB) LB haB hLB hg hbOut0 hbOut1"));
 ck("third_clock_complete_actual_split",S.includes("by_cases hngC : carry (columnSum c L) L = 0")&&S.includes("have hgC : carry (columnSum c L) L = 1 := by omega"));
 ck("no_imported_private_reference",!/_private\.|ReturnedNineFourteenIncomingProfile\.(?:actual_predecessor|ng_cell|growing_emission)/.test(S));
 for(const[name,arr]of Object.entries(I.foundation_api_signatures))ck("foundation_signature_"+name,arr.length===1&&I.donors.foundation.content.includes(arr[0].signature));
 const saved=JSON.parse(I.saved_acceptance.content);
 ck("saved_acceptance_pin",okpin(I.saved_acceptance.content,I.saved_acceptance_pin));
 ck("saved_acceptance_identity",saved.identity.run_id===51924611049&&saved.identity.job_id===160539612750&&saved.native_conclusion==="success"&&saved.root_original_transcript_review.full_cohort_native_acceptance===true);
 const accepted=saved.root_original_transcript_review.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile");
 ck("accepted_import_source_receipts",accepted?.source_sha256===I.donors.returnedNine.sha256&&accepted?.source_bytes===17437&&accepted?.explicit_imported_types===1&&accepted?.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 ck("accepted_import_object_pin",accepted?.object.bytes===1487472&&accepted?.object.sha256==="655d9c4f5c4d5dfd6edd13c7cd5e2e5363be98295dfd1f6afcb6c364d8fa225a");
 ck("custody_and_new_native_not_inferred",I.provenance.first_edge_supplier.original_object_custody===null&&I.api.native_acceptance===false&&I.api.source_peer===null);
 const cases=[
 {name:"ng_1_0_11",variables:["x","a","b"],bounds:[19,2,2],premise:([x,a,b])=>a===Math.floor((x+1)/10)&&0===Math.floor((x+b)/10)&&11+10*a===2*x+1+b,conclusion:([x,a,b])=>x===5&&a===0&&b===0},
 {name:"ng_0_0_12",variables:["x","a","b"],bounds:[19,2,2],premise:([x,a,b])=>a===Math.floor(x/10)&&0===Math.floor((x+b)/10)&&12+10*a===2*x+b,conclusion:([x,a,b])=>x===6&&a===0&&b===0},
 {name:"growing_twelve_after_six",variables:["x","b","c","d"],bounds:[19,2,2,2],premise:([x,b,c,d])=>c===Math.floor((x+d)/10)&&(x+b)%10+(6+9*b+c)%10===12,conclusion:([x,b,c,d])=>x===6+9*c},
 {name:"growing_five_after_affine_six",variables:["x","c","e","f"],bounds:[19,2,2,2],premise:([x,c,e,f])=>e===Math.floor((x+f)/10)&&(x+c)%10+(6+9*c+e)%10===5,conclusion:([x,c,e,f])=>c===1&&x===9&&e===0&&f===0}
 ];
 const scalar=[];
 for(const c of cases){
  let examined=0;const satisfying=[],counterexamples=[];
  const walk=a=>{if(a.length===c.bounds.length){examined++;if(c.premise(a)){satisfying.push(a);if(!c.conclusion(a))counterexamples.push(a)}return;}for(let v=0;v<c.bounds[a.length];v++)walk([...a,v]);};walk([]);
  scalar.push({name:c.name,variables:c.variables,bounds_exclusive:c.bounds,examined,satisfying,counterexamples});
  ck("new_scalar_"+c.name+"_bounded_check",counterexamples.length===0,{examined,satisfying:satisfying.length});
 }
 ck("bounded_scope_four_new_scalars",scalar.reduce((n,c)=>n+c.examined,0)===456&&scalar.reduce((n,c)=>n+c.satisfying.length,0)===11);
 ck("no_occurrence_exclusion_claim",I.api.occurrence_claim===false&&I.api.exclusion_claim===false&&S.includes("No occurrence, realizability, terminal, selector or exclusion is asserted."));
 return {schema:"p196-r95-nine-fourteen-ten-two-independent-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,raw_public_type:raw,raw_audit_type:rawAudit,full_public_type:full,explicit_argument_order:args,full_type_pin:pin(full),raw_type_pin:pin(raw),new_scalar_crosschecks:scalar,reused_declarations:reuse,imported_supplier_full_type:depType,accepted_import_record:accepted};
}

