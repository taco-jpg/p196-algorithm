function reproduceCurrentSource248(files) {
 const H=new Function(files["candidate/tools/FINGERPRINT.js"]+";return {fingerprint,canon};")();
 const bindings=JSON.parse(files["COMPLETE_INPUT_BINDINGS.json"]);
 for(const r of bindings.members){
  const t=files[r.path];if(typeof t!=="string")throw Error("Missing input "+r.path);
  const p=H.fingerprint(t);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(p[k]!==r.binding[k])throw Error("Input identity "+r.path+" "+k);
 }
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+";return {decls,telescope,compact,leanTypeAST,eraseScopedLiteralLets};")();
 const S=new Function(files["tools/STRICT_TYPE_UTILITIES.js"]+";return makeStrictReview;")();
 const C=new Function(files["tools/CHECK_CURRENT_TYPES.js"]+";return review248Contracts;")();
 const K=new Function(files["tools/CHECK_CURRENT_STRUCTURE_AND_CUSTODY.js"]+";return review248StructureAndCustody;")();
 const bodies=Object.fromEntries(Object.entries(files).filter(([p])=>p.startsWith("candidate/")).map(([p,t])=>[p.slice(10),t]));
 const source=bodies["source/OneEightLow111FourBaseTwoExhaustiveReturn.lean"],audit=bodies["source/OneEightLow111FourBaseTwoExhaustiveReturnLiteralAudit.lean"];
 const definitions=[];
 for(const path of ["source/OneEightLow111FourBaseTwoExhaustiveReturn.lean","dependencies/SmallSurvivorSuccessor.lean.txt","dependencies/FourLowerFiniteExit.lean.txt","dependencies/FourBaseTwoLowerOne.lean.txt","dependencies/FourBaseTwoEighteenReturn.lean.txt","dependencies/FourBaseTwoMiddleReturn.lean.txt"])
  for(const d of U.decls(bodies[path]).filter(d=>d.kind==="def"))definitions.push({...d,source_path:path,whole_source:H.fingerprint(bodies[path])});
 for(const [path,key,names] of [["reference/NineMatchedAncestorPorts.lean.txt","r248:ancestorPorts:text",["Matched"]],["reference/ActualAncestorPhaseClosure.lean.txt","r248:phase:text",["LowerMismatch","UpperMismatch"]]])
  for(const d of U.decls(files[path]).filter(d=>names.includes(d.name)))definitions.push({...d,source_path:key,whole_source:H.fingerprint(files[path])});
 const parent246=bodies["dependencies/FourBaseTwoEighteenReturn.lean.txt"],parent247=bodies["dependencies/FourBaseTwoMiddleReturn.lean.txt"],parent244=bodies["dependencies/FourBaseTwoLowerOne.lean.txt"];
 const contracts=C(U,S,{source,audit,definitions,parent247,parent244},H);
 const structure=K(U,S,{source,audit,definitions,reflected:bodies["dependencies/HeadTenTransientReflectedCarries.lean.txt"],bodies,index:JSON.parse(files["reference/AUTHOR_ORIGIN_INDEX.json"]),carrier:JSON.parse(files["reference/AUTHOR_CURRENT_CARRIER.json"]),readback:JSON.parse(files["reference/AUTHOR_WHOLE_READBACK.json"]),descriptor:JSON.parse(files["reference/AUTHOR_DESCRIPTOR.json"]),carrierText:files["reference/AUTHOR_CURRENT_CARRIER.json"],indexText:files["reference/AUTHOR_ORIGIN_INDEX.json"],readbackText:files["reference/AUTHOR_WHOLE_READBACK.json"],peer246:JSON.parse(bodies["dependencies/FourBaseTwoEighteenReturn_GENUINE_REVIEW.json"]),peer247:JSON.parse(bodies["dependencies/FourBaseTwoMiddleReturn_GENUINE_REVIEW.json"]),parent246,parent247,audit246:bodies["dependencies/FourBaseTwoEighteenReturnLiteralAudit.lean.txt"],audit247:bodies["dependencies/FourBaseTwoMiddleReturnLiteralAudit.lean.txt"],admission:JSON.parse(bodies["dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json"])},H);
 return {contracts,structure,total:contracts.total+structure.total,passed:contracts.passed+structure.passed,failed:[...contracts.failed,...structure.failed],native:false,old_suites:false};
}
