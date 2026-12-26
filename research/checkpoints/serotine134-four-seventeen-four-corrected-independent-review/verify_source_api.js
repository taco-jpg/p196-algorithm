function verifyCorrectedFour174(I,H){
 const checks=[];const ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,detail});
 const S=I.source.content,A=I.audit.content,B=I.baseline_source.content,BA=I.baseline_audit.content;
 const decls=t=>{const ms=[...t.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)\b/gm)],out={};for(let i=0;i<ms.length;i++){const end=i+1<ms.length?ms[i+1].index:t.indexOf("\n#print axioms",ms[i].index);const block=t.slice(ms[i].index,end<0?t.length:end).replace(/\n\/--[\s\S]*?-\//g,"").trimEnd();out[ms[i][3]]={private:!!ms[i][1],kind:ms[i][2],block,raw_type:block.slice(ms[i][0].length,block.indexOf(":=")).trimEnd(),type:block.slice(ms[i][0].length,block.indexOf(":=")).trim()};}return out;};
 const d=decls(S),old=decls(B),D=I.delta,API=I.api;
 for(const [name,r] of Object.entries(I.current_records)){const h=H(r.content);ck(name+"_bytes",h.bytes===r.pin.bytes);ck(name+"_sha256",h.sha256===r.pin.sha256);ck(name+"_git",h.git_blob===r.pin.git_blob);}
 ck("actual_pair_roles",I.source.commit===I.pair&&I.audit.commit===I.pair);
 ck("author_pair_roles",API.paired_commit===I.pair&&API.source.commit===I.pair&&API.audit.commit===I.pair);
 ck("author_source_role",API.source.path===I.source.path&&API.source.git_blob_sha1===I.source.pin.git_blob&&API.source.sha256===I.source.pin.sha256);
 ck("author_audit_role",API.audit.path===I.audit.path&&API.audit.git_blob_sha1===I.audit.pin.git_blob&&API.audit.sha256===I.audit.pin.sha256);
 const patches=(label,baseline,current,ps,n)=>{
  ck(label+"_patch_count",ps.length===n);
  let f=baseline;for(let i=0;i<ps.length;i++){const p=ps[i],before=H(p.before),after=H(p.after);
   ck(label+"_before_pin_"+i,before.bytes===p.before_pin.bytes&&before.sha256===p.before_pin.sha256&&before.git_blob===p.before_pin.git_blob_sha1);
   ck(label+"_after_pin_"+i,after.bytes===p.after_pin.bytes&&after.sha256===p.after_pin.sha256&&after.git_blob===p.after_pin.git_blob_sha1);
   const unique=f.split(p.before).length===2;ck(label+"_forward_unique_"+i,unique);if(!unique)throw new Error(label+" ambiguous");f=f.replace(p.before,p.after);
  }ck(label+"_whole_forward",f===current);
  let r=current;for(let i=ps.length-1;i>=0;i--){const p=ps[i],unique=r.split(p.after).length===2;ck(label+"_inverse_unique_"+i,unique);if(!unique)throw new Error(label+" inverse ambiguous");r=r.replace(p.after,p.before);}ck(label+"_whole_inverse",r===baseline);
 };
 patches("source",B,S,D.source_patches,4);patches("audit",BA,A,D.audit_patches,2);
 ck("baseline_rejection_preserved",D.baseline_pair===I.baseline_source.commit&&D.baseline_status==="REJECTED_MATHEMATICAL_COUNTEREXAMPLE"&&I.rejection.rejected_review.commit===I.blocked_review.commit);
 ck("public_conclusions_disclosed_changed",D.public_types_preserved===false&&D.public_conclusions_deliberately_changed===true&&API.public_conclusions_changed===true);
 const unchanged=[];
 ck("thirteen_unchanged_private_declarations",D.unchanged_private_declarations.length===13);
 for(const r of D.unchanged_private_declarations){const same=d[r.name].block===old[r.name].block,pin=H(d[r.name].block);ck("unchanged_"+r.name,same);ck("documented_unchanged_pin_"+r.name,pin.bytes===r.pin.bytes&&pin.sha256===r.pin.sha256&&pin.git_blob===r.pin.git_blob_sha1);unchanged.push({name:r.name,...pin,exact:same});}
 ck("only_new_private_certificate",JSON.stringify(Object.keys(d).filter(n=>!old[n]))===JSON.stringify(["discarded_ng_1_0_9_counterexample"]));
 ck("public_names_same",JSON.stringify(Object.keys(d).filter(n=>!d[n].private).map(n=>I.module+"."+n))===JSON.stringify(I.endpoints));
 const examples=[...A.matchAll(/^example\b/gm)],full_public_types={},full_expanded_types={},raw_public_types={},raw_expanded_types={},argument_counts=[],audit_applications={};
 ck("two_full_audit_examples",examples.length===2);
 const frame=t=>{let i=0;const names=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]!=="(")break;let start=i++,depth=1;while(depth&&i<t.length){if(t[i]==="(")depth++;if(t[i]===")")depth--;i++;}const group=t.slice(start+1,i-1);names.push(...group.slice(0,group.indexOf(":")).trim().split(/\s+/));}return{names,raw:t.slice(0,i).trimEnd()};};
 for(let i=0;i<I.endpoints.length;i++){const ep=I.endpoints[i],name=ep.split(".").pop(),r=d[name],ex=examples[i],assign=A.indexOf(":=",ex.index),rawAudit=A.slice(ex.index+"example".length,assign).trimEnd(),auditType=rawAudit.trim(),args=frame(r.raw_type),oldArgs=frame(old[name].raw_type),app=A.slice(assign+2,A.indexOf("\n#print axioms",assign)).trim();
  full_public_types[ep]=r.type;full_expanded_types[ep]=auditType;raw_public_types[ep]=r.raw_type;raw_expanded_types[ep]=rawAudit;argument_counts.push(args.names.length);audit_applications[ep]=app;
  ck("full_type_audit_"+i,r.type===auditType);ck("full_type_author_maps_"+i,r.type===API.full_public_types[ep]&&auditType===API.full_expanded_types[ep]);
  ck("actual_type_size_"+i,H(r.type).bytes===I.expected_type_bytes[i]);
  ck("raw_type_maps_"+i,r.raw_type===API.raw_public_types[ep]&&rawAudit===API.raw_expanded_types[ep]);
  ck("caller_frame_exact_"+i,args.raw===oldArgs.raw&&args.raw===API.public_argument_frames[i].raw);
  ck("actual_arguments_exact_"+i,JSON.stringify(args.names)===JSON.stringify(I.expected_args[i]));
  ck("full_audit_application_"+i,app===ep+" "+args.names.join(" "));
  ck("source_type_substantively_changed_"+i,r.type!==old[name].type);
 }
 const prints=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),rawPrints=t=>[...t.matchAll(/^#print axioms [^\n]+$/gm)].map(m=>m[0]);
 ck("source_axiom_order",JSON.stringify(prints(S))===JSON.stringify(I.endpoints));
 ck("audit_axiom_order",JSON.stringify(prints(A))===JSON.stringify(I.endpoints));
 ck("author_raw_axiom_commands",JSON.stringify(rawPrints(S))===JSON.stringify(API.source_axiom_commands));
 ck("commands_inside_namespace",S.lastIndexOf("#print axioms")<S.lastIndexOf("end "+I.module)&&S.trimEnd().endsWith("end "+I.module));
 ck("imports_unchanged_foundation_only",S.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums"&&A.match(/^import .+$/gm).join("\n")==="import "+I.module);
 ck("options_unchanged",JSON.stringify(S.match(/^set_option .+$/gm))===JSON.stringify(B.match(/^set_option .+$/gm))&&JSON.stringify(A.match(/^set_option .+$/gm))===JSON.stringify(BA.match(/^set_option .+$/gm)));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_or_trust_extensions",!/\b(sorry|admit|axiom|unsafe|native_decide|opaque|extern|run_tac|run_cmd|implemented_by)\b/.test(code));
 ck("no_linter_disabling",!S.includes("linter."));
 ck("exact_actual_low_carry_witness",d.nongrowing_four_seventeen_four_profile.block.includes("exact ⟨hng, carry q 4, hc4, hbc4"));
 ck("correlated_actual_bounds_and_coefficient",full_public_types[I.endpoints[1]].includes("c ≤ 1 ∧ b+c ≤ 1")&&full_public_types[I.endpoints[1]].includes("columnSum a W 3 = 4+2*b+5*c"));
 ck("correlated_actual_cut_equalities",full_public_types[I.endpoints[1]].includes("carry (columnSum a W) 4 = c")&&full_public_types[I.endpoints[1]].includes("carry (columnSum a W) (W-4) = b"));
 ck("same_actual_canonical_row_and_width",full_public_types[I.endpoints[1]].includes("Canonical (orbit 196 (k-1)) a W")&&full_public_types[I.endpoints[1]].includes("nextWidth (columnSum a W) W = W"));
 ck("full_emitted_digit_and_column_equalities",full_public_types[I.endpoints[1]].includes("∀ i : Nat, i < W → output (columnSum a W) i = d i")&&full_public_types[I.endpoints[1]].includes("nextColumns (columnSum a W) W i = columnSum d W i"));
 ck("ordinary_closed_counterexample",d.discarded_ng_1_0_9_counterexample.block.includes("NgCell 9 1 0 9 1 0 ∧ ¬ (9 = 4 ∧ 1 = 0 ∧ 0 = 0)")&&d.discarded_ng_1_0_9_counterexample.block.endsWith("  unfold NgCell\n  decide"));
 ck("repaired_cell_formula",d.ng_1_0_9.type.includes("x = 4+5*a ∧ b = 0 ∧ a ≤ 1"));
 ck("repaired_cell_explicit_bit_splits",d.ng_1_0_9.block.includes("a = 0 ∨ a = 1")&&d.ng_1_0_9.block.includes("b = 0 ∨ b = 1"));
 const intended=[[0,0,4],[0,1,9],[1,0,6]];
 ck("documented_three_correlated_arms",JSON.stringify(I.rejection.corrected_arms.map(r=>[r.b,r.c,r.x]))===JSON.stringify(intended));
 for(const [b,c,x] of intended)ck("explicit_arm_"+b+"_"+c,x===4+2*b+5*c&&b+c<=1&&c===Math.floor((x+1)/10)&&Math.floor((x+b)/10)===0&&9+5*b+10*c===2*x+1+b);
 const prior=I.prior_counterexample;
 ck("old_counterexample_now_retained",prior.x===4+5*prior.a&&prior.b===0&&prior.a<=1);
 ck("rejected_old_claim_still_false",prior.claimed_conclusion===false);
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types,full_expanded_types,raw_public_types,raw_expanded_types,argument_counts,audit_applications,unchanged,source_axiom_commands:prints(S),audit_axiom_commands:prints(A),raw_source_axiom_commands:rawPrints(S),raw_audit_axiom_commands:rawPrints(A),explicit_three_arms:intended,scalar_census_invocations:0};
}
