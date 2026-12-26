function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifyElevenNineSource(I,U,G){
 const checks=[],need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const F=I.files,pins={};for(const [n,f]of Object.entries(F)){need(n+"_complete_text",typeof f.content==="string");pins[n]=pin(f.content);need(n+"_actual_git_identity",pins[n].git_blob===f.sha);}
 const role=(f,p)=>({commit:f.commit,path:f.path,...p,git_blob_sha1:p.git_blob});
 const source=F.source.content,audit=F.audit.content,api=JSON.parse(F.api.content),reuse=JSON.parse(F.reuse.content),fork=JSON.parse(F.fork.content),history=JSON.parse(F.history.content),diagnostic=JSON.parse(F.scalar_checks.content);
 const module="P196.Actual196NongrowthAdjacency.ElevenFourteenNineIncomingProfile",endpoint=module+".actual196_eleven_fourteen_nine_three_predecessor_profile";
 need("exact_current_pair",F.source.commit===I.config.pair&&F.audit.commit===I.config.pair);
 need("exact_source_bytes_and_sha",pins.source.bytes===16856&&pins.source.sha256==="299700dc66c7b8784205979035c5d999f47fa44693aa3a1258bd3e6709b108c8");
 need("exact_audit_bytes_and_sha",pins.audit.bytes===2542&&pins.audit.sha256==="06180c77f24bb207f3e0d854d33cf0d85a319760d030b121f3b6bf4389520db5");
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),auditImports=[...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
 need("exact_two_accepted_imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 need("audit_imports_current_module",eq(auditImports,[module]));
 const ds=declarations(source),pub=ds.filter(d=>!d.private),dm=new Map(ds.map(d=>[d.name,d]));
 need("25_total_declarations",ds.length===25);need("24_private_declarations",ds.filter(d=>d.private).length===24);
 need("one_public_endpoint",pub.length===1&&module+"."+pub[0].name===endpoint);
 const ex=[...audit.matchAll(/^example([\s\S]*?):=/gm)];need("one_full_imported_example",ex.length===1);
 const raw=pub[0].raw_type,araw=ex[0][1],trim=raw.trim(),atrim=araw.trim(),args=binderNames(raw);
 need("complete_raw_type_equality",raw===araw);need("complete_trim_type_equality",trim===atrim);
 need("raw1993_trim1987",pin(raw).bytes===1993&&pin(trim).bytes===1987);
 need("exact_nine_argument_order",eq(args,["k","W","d","hk","hc","hW","h0","h1","h2"]));
 need("audit_calls_public_with_all_arguments",audit.includes("exact "+endpoint+" "+args.join(" ")));
 need("api_pair_and_endpoint",api.paired_source_commit===I.config.pair&&api.module===module&&eq(api.endpoints,[endpoint]));
 for(const [n,f]of[["source",F.source],["audit",F.audit]]){const p=api[n];need("api_"+n+"_current_origin",p.commit===f.commit&&p.path===f.path);need("api_"+n+"_pins",p.bytes===pins[n].bytes&&p.sha256===pins[n].sha256&&(p.git_blob||p.git_blob_sha1)===pins[n].git_blob);}
 need("api_full_public_map",eq(api.full_public_types,{[endpoint]:trim}));need("api_full_expanded_map",eq(api.full_expanded_types,{[endpoint]:atrim}));
 need("api_raw_public_map",eq(api.raw_public_types,{[endpoint]:raw}));need("api_raw_expanded_map",eq(api.raw_expanded_types,{[endpoint]:araw}));
 need("api_full_type_flag",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.native_acceptance===false);
 const prints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aprints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 need("exact_source_axiom_inventory",eq(prints,[endpoint]));need("exact_audit_axiom_inventory",eq(aprints,[endpoint]));
 need("source_print_inside_namespace",source.indexOf("namespace "+module)<source.indexOf("#print axioms")&&source.indexOf("#print axioms")<source.lastIndexOf("end "+module));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 for(const x of options){need("source_option_"+x,source.includes(x));need("audit_option_"+x,audit.includes(x));}
 need("no_proof_escape",!/\b(sorry|admit|native_decide|run_tac|unsafe|set_option\s+warningAsError\s+false)\b/.test(source));
 need("no_new_axiom_declaration",!/^axiom\s/m.test(source));
 const donor=declarations(F.donor_source.content),donorMap=new Map(donor.map(d=>[d.name,d])),acceptedMap=new Map(declarations(F.accepted_donor_source.content).map(d=>[d.name,d]));
 const dr=JSON.parse(F.donor_review.content),saved=JSON.parse(F.donor_acceptance.content),intake=JSON.parse(F.global_intake.content);
 need("genuine_donor_schema_status",dr.schema==="p196-independent-source-api-review-v1"&&dr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dr.checks_failed===0&&eq(dr.blockers,[]));
 need("donor_pair_binding",dr.reviewed_commit===F.donor_source.commit&&dr.source.commit===F.donor_source.commit&&dr.source.path===F.donor_source.path&&dr.source.sha256===pins.donor_source.sha256&&dr.source.bytes===pins.donor_source.bytes);
 need("donor_review_pin",reuse.skeleton_donor.review.commit===F.donor_review.commit&&reuse.skeleton_donor.review.path===F.donor_review.path&&reuse.skeleton_donor.review.bytes===pins.donor_review.bytes&&reuse.skeleton_donor.review.sha256===pins.donor_review.sha256);
 need("sixteen_literal_donors",reuse.literal_helpers.length===16);
 const reuseBindings=[];
 for(const h of reuse.literal_helpers){
  const now=dm.get(h.name),old=donorMap.get(h.name);
  need("exact_donor_body_"+h.name,!!now&&!!old&&now.text===old.text&&h.full_declaration.trimEnd()===now.text);
  const hp=pin(h.full_declaration);need("complete_author_body_pin_"+h.name,h.bytes===hp.bytes&&h.sha256===hp.sha256&&h.git_blob_sha1===hp.git_blob);
  need("actual_donor_locator_"+h.name,h.donor_commit===F.donor_source.commit&&h.donor_path===F.donor_source.path);
  if(h.name!=="ng_four_after_ones")need("accepted_abc384_literal_"+h.name,acceptedMap.get(h.name)?.text===now.text);
  reuseBindings.push({name:h.name,pin:pin(now.text),complete_author_layout:hp,actual_source_donor:role(F.donor_source,pins.donor_source),accepted_abc384_body:h.name!=="ng_four_after_ones"});
 }
 need("one_source_pending_helper_retained",!acceptedMap.has("ng_four_after_ones")&&dr.native_acceptance===false);
 const accepted=saved.accepted.find(a=>a.module==="P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction");
 need("saved_original_partial_receipt_valid",saved.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&saved.checks_failed===0&&saved.accepted_module_count===2&&saved.accepted_endpoint_count===4);
 need("abc384_current_source_matches_original",accepted?.source_sha256===pins.accepted_donor_source.sha256&&accepted.source_bytes===pins.accepted_donor_source.bytes);
 need("abc384_three_pass_receipts",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(r=>r.status==="PASS")&&eq(accepted.stage_receipts.map(r=>r.name),["02-compile","02-replay","02-audit"]));
 need("abc384_object_metadata_matches_author",eq(accepted.object,reuse.donor_native_status_update.object));
 need("source_pending_module_not_original_accepted",!saved.verified_accepted_modules.includes(module)&&!saved.verified_accepted_modules.includes(dr.module));
 need("fork_exact_pair_pins",fork.before.sha256===pins.donor_source.sha256&&fork.after.sha256===pins.source.sha256&&fork.before.commit===F.donor_source.commit&&fork.after.commit===I.config.pair);
 need("six_complete_fork_patches",fork.patches.length===6);
 let forward=F.donor_source.content;for(const p of fork.patches){need("fork_before_at_"+p.label,forward.slice(p.at,p.at+p.before.length)===p.before);forward=forward.slice(0,p.at)+p.after+forward.slice(p.at+p.before.length);}
 need("whole_fork_forward",forward===source);
 let inverse=source;for(const p of [...fork.patches].reverse()){need("fork_after_at_"+p.label,inverse.slice(p.at,p.at+p.after.length)===p.after);inverse=inverse.slice(0,p.at)+p.before+inverse.slice(p.at+p.after.length);}
 need("whole_fork_inverse",inverse===F.donor_source.content);
 const gs=declarations(F.global_source.content).find(d=>d.name==="actual196_outer_one_tail");
 need("accepted_global_full_public_type",gs.raw_type===dr.global_public_interface.type);
 need("global_source_matches_documented_pin",pins.global_source.sha256===reuse.accepted_api_sources.Actual196OuterOneGlobal.sha256&&pins.global_source.bytes===3700);
 need("saved_global_intake_genuine_status",intake.schema==="p196-outer-one-original-byte-intake-review-v1"&&intake.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&intake.checks_failed===0&&intake.checks_passed===518);
 const gm=intake.modules.find(m=>m.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
 need("global_source_matches_intake",gm.source.sha256===pins.global_source.sha256&&gm.source.bytes===pins.global_source.bytes&&gm.source.git_blob===pins.global_source.git_blob);
 need("global_object_metadata_matches_author",eq(gm.object,reuse.global_original_object));
 need("global_exact_same_row_application",pub[0].text.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n    (k-3) c W hcc' hc0"));
 need("global_positive_second_conjunct",pub[0].text.includes("have hbound := (htail.2.2.2 (by omega)).1"));
 need("new_scalar_inventory",eq(reuse.new_scalar_proofs,["ng_nine_after_one_zero","ng_nine_after_ones","ng_fourteen_after_zeroes"]));
 need("two_affine_wrapper_inventory",eq(reuse.new_affine_wrappers,["ng_affine_four_after_ones","ng_affine_eleven_after_zeroes"]));
 for(const n of reuse.new_scalar_proofs)need("explicit_scalar_conjunction_"+n,dm.get(n).text.includes("exact ⟨by omega,by omega"));
 for(const n of reuse.new_affine_wrappers){const t=dm.get(n).text;need("exhaustive_actual_bit_split_"+n,t.includes("e = 0 ∨ e = 1")&&t.includes("rcases hecases with hezero | heone")&&t.includes("subst e"));}
 need("first_wrap_arm_kept",dm.get("ng_nine_after_one_zero").raw_type.includes("x = 4+5*a ∧ b = 0"));
 need("first_actual_carry_parameter",pub[0].text.includes("let e := carry (columnSum a W) 3")&&pub[0].text.includes("have he : e ≤ 1 := hae"));
 need("explicit_k3_and_W4_guards",raw.includes("(hk : 3 ≤ k)")&&raw.includes("(hW : 4 ≤ W)"));
 need("explicit_W5_conclusion",raw.includes("5 ≤ W ∧ ∃ a b c : Nat → Nat"));
 for(const [row,t,prev]of[["a","k-1","d"],["b","k-2","a"],["c","k-3","b"]]){
  need("same_actual_time_"+row,raw.includes("Canonical (orbit 196 ("+t+")) "+row+" W"));
  need("admissible_same_row_"+row,raw.includes("Admissible W (columnSum "+row+" W)"));
  need("exact_width_"+row,raw.includes("nextWidth (columnSum "+row+" W) W = W"));
  need("full_column_join_"+row,raw.includes("nextColumns (columnSum "+row+" W) W i = columnSum "+prev+" W i"));
  need("nongrowing_clock_"+row,raw.includes("carry (columnSum "+row+" W) W = 0"));
 }
 const selected=[
 {row:"a",prefix:[5,17,9],low:[0,0,1,1],high:[0,1,0,0]},
 {row:"b",prefix:[2,18,14],low:[0,0,1,1],high:[0,1,1,0]},
 {row:"c",prefix:[1,9,7],low:[0,0,0,0],high:[0,0,0,0]}];
 for(const r of selected){
  const p="[columnSum "+r.row+" W 0, columnSum "+r.row+" W 1, columnSum "+r.row+" W 2] = ["+r.prefix.join(",")+"]";
  const lo="[carry (columnSum "+r.row+" W) 0, carry (columnSum "+r.row+" W) 1, carry (columnSum "+r.row+" W) 2, carry (columnSum "+r.row+" W) 3] = ["+r.low.join(",")+"]";
  const hi="[carry (columnSum "+r.row+" W) W, carry (columnSum "+r.row+" W) (W-1), carry (columnSum "+r.row+" W) (W-2), carry (columnSum "+r.row+" W) (W-3)] = ["+r.high.join(",")+"]";
  need("selected_prefix_"+r.row,raw.includes(p));need("actual_low_cuts_"+r.row,raw.includes(lo));need("actual_reflected_cuts_"+r.row,raw.includes(hi));
 }
 need("width_four_reflection_code",pub[0].text.includes("columnSum_symmetric d W 1")&&pub[0].text.includes("rw [hi,h1,h2] at hs"));
 need("actual_predecessor_called_three_times",(pub[0].text.match(/actual_predecessor /g)||[]).length===3);
 need("exact_subtraction_time_two",pub[0].text.includes("(k-1)-1 = k-2")&&pub[0].text.includes("simpa only [hk2] using hbc"));
 need("exact_subtraction_time_three",pub[0].text.includes("(k-2)-1 = k-3")&&pub[0].text.includes("simpa only [hk3] using hcc"));
 need("width_transport_all_three",["hang","hbng","hcng"].every(n=>pub[0].text.includes("[nextWidth,if_pos "+n+"]")));
 need("explicit_selected_actual_low_bit",pub[0].text.includes("have heone : e = 1 := by omega")&&pub[0].text.includes("have hal3 : carry (columnSum a W) 3 = 1 := heone"));
 need("no_public_exclusion_claim",!raw.includes("False"));
 need("author_diagnostic_current_scope_only",diagnostic.assignments===228&&diagnostic.antecedents===4&&diagnostic.failures===0&&diagnostic.records.length===3);
 need("recorded_first_scalar_both_solutions",eq(diagnostic.records[0].solutions,[[4,0,0],[9,1,0]]));
 need("recorded_second_scalar_solution",eq(diagnostic.records[1].solutions,[[14,1,0]]));
 need("recorded_third_scalar_solution",eq(diagnostic.records[2].solutions,[[7,0,0]]));
 need("author_history_selected_rows_match",eq(history.selected_rows.map(r=>({prefix:r.prefix,low:r.low,high:r.high})),selected.map(r=>({prefix:r.prefix,low:r.low,high:r.high}))));
 return {checks,pins,module,endpoint,source:role(F.source,pins.source),audit:role(F.audit,pins.audit),imports,options,publicTypes:{[endpoint]:trim},expandedTypes:{[endpoint]:atrim},rawPublic:{[endpoint]:raw},rawExpanded:{[endpoint]:araw},args,prints,aprints,declarations:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,type:pin(d.raw_type),complete_declaration:pin(d.text)})),reuseBindings,globalType:gs.raw_type,globalIntakeModule:gm,acceptedDonor:accepted,donorReview:role(F.donor_review,pins.donor_review),selected,history,diagnostic};
}
