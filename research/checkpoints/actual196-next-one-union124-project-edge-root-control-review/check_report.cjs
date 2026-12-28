function checkControlReport(R,C){
 const out=[],ck=(name,pass)=>out.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 ck("schema",R.schema===C.required_report_schema);ck("status",R.status===C.required_status);
 ck("current_executable",R.reviewed_commit===C.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck(k,eq(R[k],C[k]));
 for(const [k,v]of Object.entries(C.required_literals))ck("required_literal:"+k,eq(R[k],v));
 for(const [k,v]of Object.entries(C.roles))ck("complete_current_role:"+k,eq(R[k],v));
 ck("positive_checks",Number.isInteger(R.checks_passed)&&R.checks_passed>0&&R.checks_failed===0);
 ck("distinct_from_current_author",typeof R.reviewer==="string"&&R.reviewer.trim().length>0&&!R.reviewer.includes("v1_minimal_review"));
 return out;
}
module.exports={checkControlReport};
