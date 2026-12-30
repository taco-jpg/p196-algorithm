function reproduceCurrentSource251(files) {
  const get=p=>{if(typeof files[p]!=="string")throw Error("missing exact body "+p);return files[p];};
  const manifest=JSON.parse(get("TYPE_EXPANSION_INPUTS.json"));
  const ctx={
    source:get("source/OneEightLow111FourBaseSixResidualNextSupport.lean"),audit:get("source/OneEightLow111FourBaseSixResidualNextSupportLiteralAudit.lean"),
    parent_source:get("dependencies/Source250.lean.txt"),
    parent_audit:get("dependencies/Source250LiteralAudit.lean.txt"),
    definition_sources:manifest.definition_sources.map(row=>get(row.path)),
    copied_private_helpers:JSON.parse(get("SCOPE_AND_DEDUP.json")).private_copies,
    reflected_source:get("dependencies/HeadTenTransientReflectedCarries.lean.txt"),
    phase_source:get("dependencies/ActualAncestorPhaseClosure.lean.txt"),
    scalar_data:JSON.parse(get("NEW_SCALAR_DATA.json")),
    necessary_rows:JSON.parse(get("LOCAL_NECESSARY_ROWS.json"))
  };
  const program=get("tools/TYPE_PARSER.js")+"\n"+get("tools/DECLARATION_EXTRACTOR.js")+"\n"+get("AUTHOR_DATA_CHECK.js")+"\nreturn verifySource251;";
  return new Function(program)()(ctx);
}
// Current source251 DATA verifier only. Do not execute any historical source/native/provider suite.
