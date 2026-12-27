function verifyQ17EightStrengthening(input,H){
  const {before,after}=input,checks=[];
  const add=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const record=JSON.parse(after["SEVEN_ZERO_STRENGTHENING.json"]);
  const contract=JSON.parse(after["EXACT_ENDPOINT_CONTRACT.json"]);
  const priorContract=JSON.parse(before["EXACT_ENDPOINT_CONTRACT.json"]);
  const sp=contract.source.file,ap=contract.audit.file;
  add("source_before_binding",eq(H.fingerprint(before[sp]),record.source_before));
  add("source_after_binding",eq(H.fingerprint(after[sp]),record.source_after));
  add("audit_before_binding",eq(H.fingerprint(before[ap]),record.audit_before));
  add("audit_after_binding",eq(H.fingerprint(after[ap]),record.audit_after));
  add("exact_seven_operations",record.operations.length===7);
  let s=before[sp],a=before[ap];
  for(let i=0;i<record.operations.length;i++){
    const o=record.operations[i],t=o.file==="source"?s:a;
    add("forward_unique_"+i,t.split(o.before).length-1===1);
    add("forward_utf8_offset_"+i,H.utf8(t.slice(0,t.indexOf(o.before))).length===o.before_utf8_offset);
    const n=t.replace(o.before,o.after);if(o.file==="source")s=n;else a=n;
  }
  add("whole_source_forward",s===after[sp]);add("whole_audit_forward",a===after[ap]);
  for(let i=record.operations.length-1;i>=0;i--){
    const o=record.operations[i];let t=o.file==="source"?s:a;
    const target=o.after||o.inverse_following_anchor;
    add("inverse_unique_"+i,t.split(target).length-1===1);
    t=o.after?t.replace(o.after,o.before):t.replace(target,o.before+target);
    if(o.file==="source")s=t;else a=t;
  }
  add("whole_source_inverse",s===before[sp]);add("whole_audit_inverse",a===before[ap]);
  for(const[p,t]of Object.entries(before))add("preserved_early_"+p,after["history/eleven_rows/"+p]===t);
  add("removed_tuple",eq(record.removed_tuple,[7,14,8,17,0,0,0]));
  add("retained_zero_tuple",eq(record.retained_all_zero_tuple,[6,12,4,9,0,0,0]));
  add("current_five_rows",contract.new_necessary_rows.two.length===5);
  add("current_ten_rows",contract.new_necessary_rows.three.length===10);
  add("removed_tuple_absent",!contract.new_necessary_rows.three.some(r=>eq(r,record.removed_tuple)));
  add("zero_six_tuple_preserved",contract.new_necessary_rows.three.some(r=>eq(r,record.retained_all_zero_tuple)));
  add("exact_old_telescope",contract.public_telescope===priorContract.public_telescope);
  add("exact_old_public_source_type",contract.complete_source_type===priorContract.complete_source_type);
  add("prior_source_conclusion",contract.retained_prior_source_type===priorContract.retained_prior_source_type);
  add("prior_literal_conclusion",contract.retained_prior_literal_audit_type===priorContract.retained_prior_literal_audit_type);
  add("source_full_type_present",after[sp].includes(contract.complete_source_type));
  add("audit_full_type_present",after[ap].includes(contract.complete_literal_audit_type));
  add("original_17_14_5",contract.original_binders===17&&contract.original_premises===14&&contract.original_conclusion_implications===5);
  add("no_added_public_premise",Array.isArray(contract.additional_public_premises)&&contract.additional_public_premises.length===0);
  add("same_predecessor_join",after[sp].includes("have hP19relation := (hJoinThree hU18three).2")&&after[sp].includes("have hp19 : columnSum p W 19 = 15 := by rw [hP19relation, hu19]"));
  add("new_growth_lower_bound",after[sp].includes("have hu20lo : 5 ≤ U 20 := by omega"));
  add("two_zero_high_quotients",after[sp].includes("have te20linear : T U L 20 = 2 * U 20 + carry U (L - 21) := by omega"));
  add("no_new_model_or_native",record.native_executed===false);
  add("new_helper_once",(after[sp].match(/^private theorem incoming_eight_three_seven_zero_impossible/gm)||[]).length===1);
  return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_STRUCTURAL_DATA":"FAIL",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks};
}