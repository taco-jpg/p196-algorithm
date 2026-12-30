function checkA0NativeArrayMembershipSource(I,U){
 const checks=[], req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 function auth(w,label){const actual=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logicalBytes));U.assertIdentity(actual,norm(w.record),label);checks.push(label);return w.body;}
 const old=auth(I.before.reader,"Complete original native reader"),now=auth(I.after.reader,"Complete corrected native reader");
 const oldT=JSON.parse(auth(I.before.template,"Complete original NULL template")),newT=JSON.parse(auth(I.after.template,"Complete corrected NULL template"));
 const g=JSON.parse(auth(I.actual_adoption399,"Literal original399 admission"));
 const failed=JSON.parse(auth(I.failed_native_result,"Complete original rejected native result"));
 req(old.split(I.literal_change.before).length===2,"Exactly one prior predicate");
 req(now===old.replace(I.literal_change.before,I.literal_change.after),"Only the specified membership predicate changes");
 req(now.split(I.literal_change.after).length===2&&now.replace(I.literal_change.after,I.literal_change.before)===old,"Exact reverse source recovery");
 req(g.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28","Exact original scoped admission status");
 const gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay";
 req(Array.isArray(g.accepted_modules)&&g.accepted_modules.length===2&&new Set(g.accepted_modules).size===2,"Actual historical accepted_modules is exact two-element array");
 req(!Object.prototype.hasOwnProperty.call(g.accepted_modules,gm),"Original map-own predicate rejects genuine array");
 req(g.accepted_modules.includes(gm),"Corrected array membership accepts genuine admitted module");
 req(I.actual_adoption399.body===oldT.fixed_authorities.adoption399.body&&I.actual_adoption399.body===newT.fixed_authorities.adoption399.body,"Historical original399 body remains byte-identical");
 req(failed.status==="ERROR"&&failed.error==="Error: Exact generic399 scoped admission","Exact observed failed check");
 U.assertIdentity(norm(newT.source_verifier),norm(I.after.reader.record),"New template pins only corrected reader");checks.push("New template reader identity");
 for(const k of Object.keys(oldT)){if(k==="source_verifier"||k==="qualification")continue;req(JSON.stringify(oldT[k])===JSON.stringify(newT[k]),"Literal unchanged template field "+k);}
 req(Object.keys(oldT).join("|")===Object.keys(newT).join("|"),"No new template field");
 req(I.native_invocations_in_this_source_check===0&&I.original_retrievals_in_this_source_check===0,"Source-only operation counts");
 return{schema:"p196-root179-a0-native-array-membership-focused-result-v1",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,selected_reader:norm(I.after.reader.record),selected_template:norm(I.after.template.record),original_adoption399:norm(I.actual_adoption399.record),original_rejection:norm(I.failed_native_result.record),native_invocations:0,actual_reader_invocations:0,decoder_invocations:0,original_requests:0,qualification:"Narrow source predicate correction; no mathematical admission. Independent source review and one explicitly declared corrected-reader actual invocation remain required."};
}