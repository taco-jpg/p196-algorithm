function checkRepairMetadataInverse(row,Z,current,subject,sourceInverse,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
 if(!row.inverse){eq("unchanged_identity",row.before,row.after);eq("current_identity",current.pin,row.after);eq("current_hash",H.textPin(current.raw),row.after);}
 else{
  const V=JSON.parse(Z.raw),expected=row.inverse.whole_inverse||row.inverse.document;
  eq("whole_inverse",H.textPin(Z.raw),expected);eq("before_pin",V.before,row.before);eq("after_pin",V.after,row.after);
  eq("whole_before",H.textPin(V.full_before_utf8),row.before);eq("whole_after",H.textPin(V.full_after_utf8),row.after);
  eq("current_pin",current.pin,row.after);eq("current_utf8",V.full_after_utf8,current.raw);
  eq("subject",V.subject,subject);eq("role",V.role,row.role);eq("source_inverse",V.source_inverse,sourceInverse);
  eq("no_source_change",V.additional_source_changes,0);eq("no_driver_change",V.additional_driver_changes,0);eq("no_native",V.native_invocations,0);
 }
 return{role:row.role,comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),before:row.before,after:row.after,
 inverse:row.inverse||null,subject_invocations:0};
}
