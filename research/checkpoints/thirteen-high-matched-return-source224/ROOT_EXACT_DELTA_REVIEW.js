function review224Delta(f,U,H){
 const checks=[],same=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const current=U.decls(f["source/OneEightLow111ThirteenHighMatchedReturn.lean.txt"]),parent=U.decls(f["reference/OneEightLow111FifteenThirteenMatchedAdvance.lean.txt"]);
 for(const n of ["row_bit","row_high","row_low","row_ng","room_after_nonhead"]){ck("exact reused222 utility "+n,current.find(d=>d.name===n).block===parent.find(d=>d.name===n).block);}
 for(const [kind,oldPath,newPath,deltaPath] of [["source","history/BeforePhysicalRows.lean.txt","source/OneEightLow111ThirteenHighMatchedReturn.lean.txt","PHYSICAL_ROW_SOURCE_DELTA.json"],["audit","history/BeforePhysicalRowsAudit.lean.txt","source/OneEightLow111ThirteenHighMatchedReturnAudit.lean.txt","PHYSICAL_ROW_AUDIT_DELTA.json"]]){
  const delta=JSON.parse(f[deltaPath]);ck(kind+" before and after pins",same(H.fingerprint(f[oldPath]),delta.before)&&same(H.fingerprint(f[newPath]),delta.after));
  let restored=f[newPath];
  for(const op of delta.operations.slice().reverse()){ck(kind+" exact inverse "+op.label,restored.split(op.after).length-1===1);restored=restored.replace(op.after,op.before);}
  ck(kind+" full source inverse equals retained preimage",restored===f[oldPath]);
 }
 const before=U.decls(f["history/BeforePhysicalRows.lean.txt"]),beforeA=U.decls(f["history/BeforePhysicalRowsAudit.lean.txt"]),nowA=U.decls(f["source/OneEightLow111ThirteenHighMatchedReturnAudit.lean.txt"]);
 const n="same_high_matched_low_eleven_finite_return";
 ck("generic13 declaration unchanged by physical appendix",current.find(d=>d.name===n).block===before.find(d=>d.name===n).block);
 ck("generic13 full literal unchanged by physical appendix",nowA.find(d=>d.name==="literal_"+n).block===beforeA.find(d=>d.name==="literal_"+n).block);
 ck("same eighteen caller telescope before and after appendix",U.compact(U.telescope(current.find(d=>d.name==="same_fifteen_nine_next_thirteen_finite_positive_return").header).telescope)===U.compact(U.telescope(before.find(d=>d.name==="same_fifteen_nine_next_thirteen_finite_positive_return").header).telescope));
 return checks;
}
