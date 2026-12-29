function inspectSpatialBMeasuredRepair(I,H){
 const checks=[],add=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const fields=[["original_source",I.original_pin],["selected_source",I.selected_pin],["full_audit",I.audit_pin],["actual_original_log",I.log_pin]];
 add("four_exact_body_identities",fields.every(([k,p])=>{const h=H.identity(I[k]);return h.computed_git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256;}));
 const receipt=JSON.parse(I.actual_original_receipt),rh=H.identity(I.actual_original_receipt);
 add("original_receipt_identity",rh.computed_git_blob==="03f7d0e8c93a15cfd1e97dfd602431f788f426e5");
 add("original_first_compile_failed_no_later_gate",receipt.status==="FAILED_OR_INTERRUPTED"&&receipt.stages.length===1&&receipt.stages[0].stage==="compile"&&receipt.stages[0].returncode===1&&receipt.source.identity.git_blob===I.original_pin.git_blob&&receipt.audit.identity.git_blob===I.audit_pin.git_blob&&receipt.stages[0].log.identity.git_blob===I.log_pin.git_blob);
 let rebuilt=I.original_source,forward=true;for(const e of I.edits){if(rebuilt.split(e.before).length!==2||!e.after.includes(e.before.split("\n")[0]))forward=false;rebuilt=rebuilt.replace(e.before,e.after);}add("two_patch_forward_exact",I.edits.length===2&&forward&&rebuilt===I.selected_source);
 let inverse=I.selected_source,reverse=true;for(const e of [...I.edits].reverse()){if(inverse.split(e.after).length!==2)reverse=false;inverse=inverse.replace(e.after,e.before);}add("two_patch_inverse_exact",reverse&&inverse===I.original_source);
 add("insertions_only",I.edits.every(e=>{let j=0;for(const c of e.after)if(c===e.before[j])j++;return j===e.before.length;}));
 function decl(s,name){const st=s.indexOf("theorem "+name);if(st<0)throw Error("missing "+name);let d=0,c=-1;for(let i=st+("theorem "+name).length;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===":"&&!d){c=i;break;}}const end=s.indexOf(" := by",c);return {header:s.slice(st+("theorem "+name).length,c),result:s.slice(c+1,end)};}
 for(const n of ["neutral_flat_profile","neutral_flat_nine_step","neutral_flat_nine_run","neutral_flat_first_non_nine"]){const a=decl(I.original_source,n),b=decl(I.selected_source,n);add("complete_public_header_result_"+n,a.header===b.header&&a.result===b.result);}
 const defStart=I.original_source.indexOf("def NeutralFlatState"),defEnd=I.original_source.indexOf("\n/--",defStart);const def=I.original_source.slice(defStart,defEnd);const expectedState="carry u i = 0 ∧ carry v i = 1 ∧ carry r i = 0 ∧\n    carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 1";
 const compact=s=>s.replace(/\s+/g," ").trim();
 add("typed_change_is_exact_existing_six_carry_state",compact(def.slice(def.indexOf("  carry")) )===compact(expectedState)&&I.edits[0].after.includes("change "+expectedState+" at hState"));
 const run=decl(I.original_source,"neutral_flat_nine_run");const withoutLets=run.result.replace("(let v := nextColumns u L\n     let r := nextColumns v L\n     ","").replace(/\)\s*$/,"");
 const exposed=I.edits[1].after.slice(I.edits[1].after.indexOf("  change ")+9,I.edits[1].after.indexOf("\n  revert"));
 add("explicit_induction_target_is_same_original_let_body",compact(withoutLets)===compact(exposed));
 add("both_local_rows_are_the_original_definitions",I.edits[1].after.includes("  let v := nextColumns u L\n  let r := nextColumns v L\n"));
 add("measured_alias_failures_present",["52:4: error","55:4: error","77:4: error","81:4: error"].every(x=>I.actual_original_log.includes(x)));
 add("measured_let_intro_failures_present",["154:30: error","155:24: error","156:24: error","157:8: error","variable 'i' is a let-declaration"].every(x=>I.actual_original_log.includes(x)));
 add("imports_options_other_proof_bytes_unchanged",inverse===I.original_source);
 add("no_admissions_or_new_axioms_in_selected_source_or_audit",!/\b(sorry|admit|axiom|native_decide)\b/.test(I.selected_source+"\n"+I.full_audit));
 add("full_audit_four_endpoint_roster",Array.from(I.full_audit.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[1].split(".").at(-1)).join("|")==="neutral_flat_profile|neutral_flat_nine_step|neutral_flat_nine_run|neutral_flat_first_non_nine");
 return {schema:"p196.incoming-review.spatial-b-measured-repair-first.v1",status:checks.every(x=>x.pass)?"PASS_NARROW_SOURCE_DELTA":"DELTA_REQUIRES_REVIEW",inputs:"246a1f04be5a30410ed78f21327dc240bc2f28c8",passed:checks.filter(x=>x.pass).length,total:checks.length,checks,candidate_edits:0,native_calls:0,parser_calls:0,accepted_rebuilds:0,accepted_replays:0};
}
