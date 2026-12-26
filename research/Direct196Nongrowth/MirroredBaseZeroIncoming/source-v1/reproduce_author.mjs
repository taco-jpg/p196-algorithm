function reproduceBaseZero(files){
 const H=eval(files["hash_bytes.mjs"]+";({pin})");
 const baseTwoBuilt=JSON.parse(files["context/BASE_TWO_BUILT.json"]);
 const pointExpansion=files["context/POINT_EXPANSION.txt"];
 const boundary=files["copied/base_three_thirteen_boundary.lean.txt"];
 const rebuilt=eval(files["build_source.mjs"]+";buildBaseZeroIncoming")(baseTwoBuilt,boundary,pointExpansion);
 const input={built:JSON.parse(files["CONSTRUCTION.json"]),baseTwoBuilt,
   baseThreeSource:files["context/BASE_THREE_SOURCE.lean.txt"],
   pointSource:files["context/EIGHT_ONE_SOURCE.lean.txt"],
   pointDefinitionSource:files["context/MIRRORED_NEXT_SOURCE.lean.txt"],
   pointExpansion,metadata:JSON.parse(files["ENDPOINTS.json"]),
   origin:JSON.parse(files["PROVENANCE.json"]),
   copyManifest:JSON.parse(files["COPIED_HELPERS.json"]),
   rows:JSON.parse(files["INCOMING_FAMILIES.json"]),
   mathematicalFindings:JSON.parse(files["AUTHOR_FINDINGS.json"]),rebuilt};
 const report=eval(files["verify_source.mjs"]+";verifyBaseZero")(input,H.pin);
 if(rebuilt.source!==files["ElevenFiveFourMirroredBaseZeroIncoming.lean.txt"]||
    rebuilt.audit!==files["ImportedAudit.lean.txt"])throw new Error("Source/audit reconstruction mismatch");
 if(JSON.stringify(report,null,2)+"\n"!==files["AUTHOR_CHECKS.json"])throw new Error("Author report reconstruction mismatch");
 return {status:"EXACT_SOURCE_AUDIT_AND_AUTHOR_REPORT_REPRODUCED",checks:report.checks,findings:report.findings,
 source:H.pin(rebuilt.source),audit:H.pin(rebuilt.audit),native:0,scalar_assignment_searches:0};
}
