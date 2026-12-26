function review(I,H) {
 const checks=[];
 function ck(id,pass,evidence){checks.push({id,status:pass?"PASS":"FAIL",evidence});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function pinEq(p,q){return p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===(q.git_blob_sha1||q.git_blob);}
 function declarations(s){
  const ms=Array.from(s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)\b/gm));
  return ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:s.indexOf("#print axioms",m.index);if(end<0)end=s.length;
   const raw=s.slice(m.index,end),j=raw.indexOf(":=");
   return {name:m[3],private:!!m[1],kind:m[2],raw,header:raw.slice(0,j),body:raw.slice(j+2),start:m.index};});
 }
 function argumentsOf(raw){let i=0;const names=[];while(i<raw.length){while(/\s/.test(raw[i]||"")&&i<raw.length)i++;if(raw[i]!=="(")break;
   let j=i+1,depth=1,colon=-1;for(;j<raw.length&&depth;j++){if(raw[j]==="(")depth++;if(raw[j]===")")depth--;if(raw[j]===":"&&depth===1&&colon<0)colon=j;}
   if(colon<0||depth!==0)throw new Error("Malformed binder");
   names.push(...raw.slice(i+1,colon).trim().split(/\s+/));i=j;}return names;}
 const R=I.records,S=R.source.content,A=R.audit.content,api=JSON.parse(R["API_BINDINGS.json"].content),reuse=JSON.parse(R["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),assembly=JSON.parse(R["SOURCE_ASSEMBLY.json"].content);
 const module="P196.Actual196NongrowthAdjacency.TwoNineAffineUpperIncomingProfile";
 const endpointNames=["actual196_two_nine_affine_thirteen_incoming_profile","actual196_two_nine_affine_fourteen_sub_incoming_profile"];
 const endpoints=endpointNames.map(n=>module+"."+n);
 const expectedArgs=["k","W","a","d","hk","hcanon","hW","ha","h0","h1","h2"];
 const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"];
 for(const [key,r] of Object.entries(R)){
  const p=H.pin(r.content);ck("text_pin:"+key,pinEq(p,r.pin),p);
  ck("git_api_identity:"+key,p.git_blob_sha1===r.api_git_blob,{commit:r.commit,path:r.path,api:r.api_git_blob});
 }
 ck("paired_current_origins",R.source.commit===I.candidate.pair&&R.audit.commit===I.candidate.pair,{source:R.source.commit,audit:R.audit.commit});
 ck("source_fixed_pin",pinEq(H.pin(S),{bytes:22320,git_blob:"e988bbd89fc1ee9a0acaed2dbb8ee4a0f45db0f8",sha256:"3de855e63861a5356332c2cb7534a4cab477da7ed030229b90109711ce25210f"}));
 ck("audit_fixed_pin",pinEq(H.pin(A),{bytes:3849,git_blob:"2e022279ee0de3e6923007ea0111bbd8dc76dc85",sha256:"4c20ffa08f20c3f171aa5a959f19cf3d221f500815a663d84c0199a7e582f9bd"}));
 for(const role of ["source","audit"]){
  ck("api_origin:"+role,api[role].commit===I.candidate.pair&&api[role].path===R[role].path&&pinEq(H.pin(R[role].content),api[role]),api[role]);
  ck("api_origin_alias:"+role,same(api[role],api[role+"_origin"]));
  ck("reuse_origin:"+role,reuse[role+"_origin"].commit===I.candidate.pair&&pinEq(H.pin(R[role].content),reuse[role+"_origin"]));
  ck("assembly_origin:"+role,assembly[role].commit===I.candidate.pair&&pinEq(H.pin(R[role].content),assembly[role]));
 }
 const ds=declarations(S),dm=Object.fromEntries(ds.map(d=>[d.name,d]));
 const pubs=ds.filter(d=>!d.private),examples=Array.from(A.matchAll(/^example\b/gm));
 ck("declaration_inventory",ds.length===21&&ds.filter(d=>d.private).length===19,{total:ds.length,private:ds.filter(d=>d.private).length});
 ck("ordered_public_endpoints",same(pubs.map(d=>d.name),endpointNames)&&same(api.ordered_public_endpoints,endpoints));
 ck("full2_count",api.public_endpoint_count===2&&examples.length===2);
 ck("source_imports",same(Array.from(S.matchAll(/^import (\S+)$/gm),m=>m[1]),expectedImports));
 ck("audit_import",same(Array.from(A.matchAll(/^import (\S+)$/gm),m=>m[1]),[module]));
 ck("api_imports",same(api.direct_imports,expectedImports));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
  ck("source_option:"+option,S.includes("set_option "+option+"\n"));ck("audit_option:"+option,A.includes("set_option "+option+"\n"));
 }
 ck("single_source_namespace",same(Array.from(S.matchAll(/^namespace (.+)$/gm),m=>m[1]),[module])&&same(Array.from(S.matchAll(/^end (.+)$/gm),m=>m[1]),[module]));
 ck("no_proof_escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(S+"\n"+A));
 const sourcePrints=Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),auditPrints=Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
 ck("ordered_source_axiom_commands",same(sourcePrints,endpoints));ck("ordered_audit_axiom_commands",same(auditPrints,endpoints));
 ck("axiom_commands_inside_namespace",endpoints.every(f=>S.indexOf("#print axioms "+f)>S.indexOf("namespace "+module)&&S.indexOf("#print axioms "+f)<S.indexOf("\nend "+module)));
 const maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{},explicit_argument_counts:{},argument_order:{}};
 for(let i=0;i<2;i++){
  const name=endpointNames[i],fqn=endpoints[i],d=dm[name],raw=d.header.slice(("theorem "+name).length),aStart=examples[i].index+7,aEnd=A.indexOf(":=",aStart),auditRaw=A.slice(aStart,aEnd);
  const bodyEnd=i+1<2?examples[i+1].index:A.indexOf("#print axioms",aEnd),auditBody=A.slice(aEnd+2,bodyEnd).trim(),args=argumentsOf(raw);
  const b=api.bindings[i];maps.raw_public_types[fqn]=raw;maps.raw_expanded_types[fqn]=auditRaw;maps.full_public_types[fqn]=raw.trim();maps.full_expanded_types[fqn]=auditRaw.trim();maps.explicit_argument_counts[fqn]=args.length;maps.argument_order[fqn]=args;
  ck("raw_public_audit_equality:"+name,raw===auditRaw,{raw_bytes:H.pin(raw).bytes,trim_bytes:H.pin(raw.trim()).bytes});
  ck("full_api_maps:"+name,api.raw_public_types[fqn]===raw&&api.raw_expanded_types[fqn]===auditRaw&&api.full_public_types[fqn]===raw.trim()&&api.full_expanded_types[fqn]===auditRaw.trim());
  ck("api_binding_raw_and_trim:"+name,b.fqn===fqn&&b.source_type_raw===raw&&b.audit_type_raw===auditRaw&&b.source_type_trimmed===raw.trim()&&b.audit_type_trimmed===auditRaw.trim());
  ck("exact_type_byte_lengths:"+name,H.pin(raw).bytes===[1492,1512][i]&&H.pin(raw.trim()).bytes===[1486,1506][i]);
  ck("explicit_eleven_arguments:"+name,same(args,expectedArgs)&&b.argument_count===11&&same(b.arguments,expectedArgs));
  ck("literal_full_audit_application:"+name,auditBody===fqn+" "+expectedArgs.join(" ")&&b.application===auditBody);
  ck("same_canonical_clock:"+name,raw.includes("Canonical (orbit 196 (k-1)) r L")&&raw.includes("Canonical (orbit 196 k) d W"));
  ck("all_columns_and_width_join:"+name,raw.includes("nextWidth (columnSum r L) L = W")&&raw.includes("(∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i)"));
  ck("both_correlated_alternatives:"+name,raw.includes("a = 1 ∧ carry (columnSum r L) L = 0 ∧ L = W ∧ 7 ≤ L")&&raw.includes("a = 0 ∧ carry (columnSum r L) L = 1 ∧ L+1 = W"));
  ck("all_four_actual_cut_arrays:"+name,["= [0,0,0,0]","= [0,0,0,1]","= [0,1,b,c]","= [1,b,c,h]"].every(t=>raw.includes(t)));
 }
 ck("literal_api_equality_flags",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true);
 ck("candidate_still_native_pending",api.native_acceptance===false&&reuse.native_acceptance===false);
 const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","same_canonical_columns","actual_predecessor","ng_0_0_2","growing_head_small","affine_low_carry"];
 const donorDs=Object.fromEntries(declarations(R.donor.content).map(d=>[d.name,d])),drec=reuse.private_literal_reuse;
 ck("literal_donor_inventory",drec.count===11&&same(drec.donors.map(d=>d.name),donorNames)&&same(assembly.ordered_donors.map(d=>d.name),donorNames));
 ck("actual_donor_source_origin",R.donor.commit===drec.origin.commit&&R.donor.path===drec.origin.path&&pinEq(H.pin(R.donor.content),drec.origin));
 for(const d of drec.donors){
  const actual=dm[d.name].raw.trimEnd(),original=donorDs[d.name].raw.trimEnd();
  ck("accepted_whole_donor_identity:"+d.name,actual===original&&actual===d.text,{pin:H.pin(actual),origin:R.donor.commit});
  ck("documented_donor_pin:"+d.name,pinEq(H.pin(actual),d));
  ck("assembly_donor_identity:"+d.name,assembly.ordered_donors.find(x=>x.name===d.name).text===actual);
 }
 const reconstructed=assembly.header+assembly.ordered_donors.map(d=>d.text).join(assembly.donor_separator)+assembly.after_donors+assembly.new_scalar_profiles+assembly.actual_helper+assembly.public_declarations.join("")+assembly.footer;
 ck("whole_source_assembly",reconstructed===S,H.pin(reconstructed));
 ck("new_declaration_count",assembly.new_declarations.length===10);
 for(const d of assembly.new_declarations){
  ck("new_complete_declaration:"+d.name,dm[d.name].raw.trimEnd()===d.full_declaration&&pinEq(H.pin(d.full_declaration),d));
 }
 ck("no_new_ambiguous_subst",assembly.new_declarations.every(d=>!/\bsubst\b/.test(d.full_declaration)));
 ck("ng_width_named_not_substituted",dm.actual_two_nine_affine_upper_profile.body.includes("have hLW : L = W")&&!dm.actual_two_nine_affine_upper_profile.body.includes("subst"));
 const di=JSON.parse(R.donor_intake.content),gi=JSON.parse(R.global_intake.content),gmodule="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",gm=gi.modules.find(m=>m.module===gmodule);
 ck("saved_donor_intake_identity",R.donor_intake.commit===drec.accepted_original_intake.commit&&pinEq(H.pin(R.donor_intake.content),drec.accepted_original_intake));
 ck("saved_donor_acceptance_partition",di.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"&&di.checks_failed===0&&di.modules.length===1&&di.modules[0].accepted_endpoint_count===1&&di.modules[0].stage_receipts.length===3&&di.original_cohort_status==="FAILED_FIRST_MODULE_ACCEPTED");
 ck("accepted_donor_source_bytes",pinEq(H.pin(R.donor.content),di.modules[0].source));
 ck("copied_donor_not_imported",drec.imported===false&&!expectedImports.includes(di.modules[0].module));
 ck("saved_global_intake_identity",R.global_intake.commit===reuse.public_supplier.intake_review.commit&&pinEq(H.pin(R.global_intake.content),reuse.public_supplier.intake_review));
 ck("saved_global_acceptance",gi.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gi.checks_failed===0&&!!gm&&gm.stage_receipts.length===3&&gm.accepted_endpoint_count===2);
 ck("actual_global_source_identity",R.global_source.commit===reuse.public_supplier.source.commit&&R.global_source.path===reuse.public_supplier.source.path&&pinEq(H.pin(R.global_source.content),reuse.public_supplier.source)&&pinEq(H.pin(R.global_source.content),gm.source));
 const gd=declarations(R.global_source.content).find(d=>d.name==="actual196_outer_one_tail"),graw=gd.header.slice("theorem actual196_outer_one_tail".length),gfqn=gmodule+".actual196_outer_one_tail";
 ck("actual_global_complete_public_type",graw===reuse.public_supplier.actual_full_public_type&&graw.trim()===gm.full_public_types[gfqn]);
 ck("correct_global_same_row_call",dm.nongrowing_two_nine_affine_upper_profile.body.includes(gfqn+"\n          t r L hr hp0"));
 ck("correct_global_selected_projection",dm.nongrowing_two_nine_affine_upper_profile.body.includes("(hglobal.2.2.2 hpositive).2")&&reuse.public_supplier.selected_projection==="(hglobal.2.2.2 hpositive).2");
 ck("global_no_positive_time_premise",!graw.includes("0 < t"));
 const ng=dm.nongrowing_two_nine_affine_upper_profile.body,gr=dm.growing_two_nine_affine_upper_profile.body,ac=dm.actual_two_nine_affine_upper_profile.body;
 ck("ng_zero_arm_exact_third",ng.includes("ng_zero_one_thirteen_plus_bit _ z _ _ hz")&&ng.includes("have hp1zero : columnSum r L 1 = 4"));
 ck("ng_five_six_collisions",ng.includes("L = 5 ∨ L = 6")&&ng.includes("L-3 = 2")&&ng.includes("L-3 = 3"));
 ck("growing_cuts_bound_to_real_carries",gr.includes("carry p 2 = carry p (L-1)")&&gr.includes("carry p 3 = carry p (L-2)")&&gr.includes("carry p (L-1),carry p (L-2),carry p (L-3)"));
 ck("growing_second_bit_cases",dm.growing_second_nine_affine.body.includes("rcases hbCases with rfl | rfl")&&dm.growing_second_nine_affine.body.includes("rcases hcCases with rfl | rfl"));
 ck("growing_third_three_cut_cases",["hbCases","hcCases","hhCases"].every(x=>dm.growing_third_thirteen_plus_bit.body.includes("rcases "+x+" with rfl | rfl")));
 ck("small_width_four_reflection",ac.includes("r 1 + r 2 = 7+9*b")&&ac.includes("r 2 + r 1 = 6+z+9*c")&&ac.includes("carry (columnSum r 4) 1 = h"));
 ck("small_width_five_center",ac.includes("r 2 + r 2 = 6+z+9*c")&&ac.includes("carry (columnSum r 5) 2 = b")&&ac.includes("carry (columnSum r 5) 2 = h"));
 ck("small_width_six_coincident_cut",ac.includes("carry (columnSum r 6) 3 = c")&&ac.includes("carry (columnSum r 6) 3 = h")&&ac.includes("exact hh3.symm.trans hl3"));
 ck("public_z_zero_specialization",dm[endpointNames[0]].body.includes("actual_two_nine_affine_upper_profile k W a 0 d")&&dm[endpointNames[0]].body.includes("have hbad : 0 = 1 := (hfour hL4).1"));
 ck("public_z_one_specialization",dm[endpointNames[1]].body.includes("have hthird : columnSum d W 2 = 13+1*(1-a) := by omega")&&dm[endpointNames[1]].body.includes("actual_two_nine_affine_upper_profile k W a 1 d"));
 ck("public_fourteen_retains_width_four",maps.full_public_types[endpoints[1]].includes("(L = 4 → b = c ∧ h = 1)")&&!maps.full_public_types[endpoints[1]].includes("6 ≤ W"));
 ck("upstream_occurrence_not_assumed",reuse.upstream_context.imported===false&&reuse.upstream_context.assumed_occurrence===false);
 ck("operation_boundaries",Object.values(I.operations).every(x=>x===0),I.operations);
 return {schema:"p196-r126-two-nine-affine-upper-executed-static-review-v1",checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,checks,maps,endpoint_order:endpoints,imports:expectedImports,recovery:I.recovery};
}
