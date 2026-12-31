return function prepareVerifierInputs(packet, sourceBySha) {
  const records = new Map(packet.records.map(r => [r.path, r]));
  const get = path => { const r=records.get(path); if(!r || typeof r.body!=="string") throw new Error("missing record "+path); return r.body; };
  const api=JSON.parse(get("evidence/FullAPI.json"));
  const owners=JSON.parse(get("evidence/OwnerSpans.json"));
  const byPin={...sourceBySha};
  for(const r of packet.records) byPin[r.identity.git_blob]=r.body;
  const sources={
    raw:get("sources/P196/Direct196Nongrowth/TwoEntryFlatIncomingMaskCore.lean"),
    family:get("sources/P196/Direct196Nongrowth/TwoEntryTiledAllIncomingMasks.lean"),
    compat:get("sources/P196/Direct196Nongrowth/TwoEntryTiledIncomingCompatibility.lean")
  };
  const ex=Function(get("verification/DeclarationExtractor.js")+";return declaration;")();
  const ps=Function(get("verification/SignatureParser.js")+";return splitSignature;")();
  const fullRows=rows=>rows.map(r=>{
    const s=byPin[r.source]; if(typeof s!=="string")throw new Error("missing exact owner "+r.source);
    return {...ps(ex(s,r.kind,r.short)),name:r.name,source:r.source};
  });
  return {
    sources,identities:{raw:api.selected.raw,family:api.selected.family,compat:api.selected.compatibility},
    byPin,publicRows:fullRows(api.public),additionalRows:fullRows(api.additional_imported),
    publicAudit:get("audits/NEW_PUBLIC_24_91.lean"),
    additionalAudit:get("audits/ADDITIONAL_IMPORTED.lean"),
    combinedAudit:get("audits/FULL_169_552.lean"),
    parentAudit:get("retained/FULL_PARENT_138_447.lean"),
    owners,lookup:JSON.parse(get("data/OriginalLookupResults.json")),
    inverse:JSON.parse(get("evidence/ExactInverse.json")),
    partial:get("history/NecessityOnly.lean")
  };
};