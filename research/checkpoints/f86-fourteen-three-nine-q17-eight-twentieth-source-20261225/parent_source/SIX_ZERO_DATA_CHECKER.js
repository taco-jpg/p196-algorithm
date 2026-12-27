function verifyQ17SixZero(input,H){
 const {before,after}=input,checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const d=JSON.parse(after["SIX_ZERO_STRENGTHENING.json"]),c=JSON.parse(after["EXACT_ENDPOINT_CONTRACT.json"]),b=JSON.parse(before["EXACT_ENDPOINT_CONTRACT.json"]),sp=c.source.file,ap=c.audit.file;
 add("source_before",eq(H.fingerprint(before[sp]),d.source_before));add("audit_before",eq(H.fingerprint(before[ap]),d.audit_before));
 add("source_after",eq(H.fingerprint(after[sp]),d.source_after));add("audit_after",eq(H.fingerprint(after[ap]),d.audit_after));
 let s=before[sp],a=before[ap];add("seven_operations",d.operations.length===7);
 for(let i=0;i<d.operations.length;i++){const o=d.operations[i],t=o.file==="source"?s:a;add("forward_unique_"+i,t.split(o.before).length===2);add("forward_offset_"+i,H.utf8(t.slice(0,t.indexOf(o.before))).length===o.before_utf8_offset);const n=t.replace(o.before,o.after);if(o.file==="source")s=n;else a=n;}
 add("whole_source_forward",s===after[sp]);add("whole_audit_forward",a===after[ap]);
 for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];let t=o.file==="source"?s:a;const target=o.after||o.inverse_following_anchor;add("inverse_unique_"+i,t.split(target).length===2);t=o.after?t.replace(o.after,o.before):t.replace(target,o.before+target);if(o.file==="source")s=t;else a=t;}
 add("whole_source_inverse",s===before[sp]);add("whole_audit_inverse",a===before[ap]);
 for(const[p,t]of Object.entries(before))add("history_exact_"+p,after["history/ten_rows/"+p]===t);
 add("five_plus_nine",c.new_necessary_rows.two.length===5&&c.new_necessary_rows.three.length===9);
 add("six_zero_removed",!c.new_necessary_rows.three.some(r=>eq(r,[6,12,4,9,0,0,0])));
 add("exact_original_telescope",c.public_telescope===b.public_telescope);
 add("exact_public_source_type",c.complete_source_type===b.complete_source_type);
 add("entire_Case_source_type",c.retained_prior_source_type===b.retained_prior_source_type);
 add("entire_Case_literal_type",c.retained_prior_literal_audit_type===b.retained_prior_literal_audit_type);
 add("current_full_literal_present",after[ap].includes(c.complete_literal_audit_type));
 add("original_17_14_5",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5&&eq(c.additional_public_premises,[]));
 const peer=after["peer_future_helper/HELPER.lean.txt"],p=JSON.parse(after["PEER_FUTURE_HELPER_BINDING.json"]);
 add("exact_peer_helper",after[sp].includes(peer)&&eq(H.fingerprint(peer),p.identity));
 add("peer_helper_offset",after[sp].slice(p.target_char_start,p.target_char_start+peer.length)===peer&&H.utf8(after[sp].slice(0,p.target_char_start)).length===p.target_byte_start);
 add("peer_helper_owner",p.author==="/root/audit_existing"&&p.compiled===false&&p.independent_source_approval===null);
 add("incoming_fragment_exact",after[sp].includes(after["preparation/SIX_ZERO_INCOMING.lean.txt"]));
 add("same_P19_join",after[sp].includes("have hp19 : columnSum p W 19 = 14 := by rw [hP19relation, hu19]"));
 add("same_future_join",after[sp].includes("hg h0 h1 hSmall hQ18ten hq19 hq20 hQl19one hBl19 hCl19"));
 add("no_source_execution",d.native_executed===false&&d.helper_compiled===false);
 return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_STRUCTURAL_DATA":"FAIL",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks};
}