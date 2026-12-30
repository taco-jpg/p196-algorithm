return function reproduce(H,SOURCEraw,externalRawByExactRole,mode="check") {
  const source=JSON.parse(SOURCEraw),files={};
  for(const r of source.records)if(r.delivery==="inline"){
    if(typeof r.complete_utf8!=="string")throw Error("INCOMPLETE_INLINE:"+r.role);
    const p=H.pin(r.complete_utf8);
    if(p.bytes!==r.identity.bytes||p.sha256!==r.identity.sha256||p.git_blob!==r.identity.git_blob)throw Error("INLINE_IDENTITY:"+r.role);
    files[r.role]=r.complete_utf8;
  }
  const role="history/accepted-runtime-SOURCE.json",record=source.records.find(r=>r.role===role);
  const baseline=externalRawByExactRole[role];
  if(typeof baseline!=="string"||!record)throw Error("COMPLETE_PREDECESSOR_REQUIRED");
  const pin=H.pin(baseline);
  if(pin.bytes!==record.identity.bytes||pin.sha256!==record.identity.sha256||pin.git_blob!==record.identity.git_blob)throw Error("EXACT_PREDECESSOR");
  if(mode==="generate")return new Function(files["author/build.js"])()(H,baseline,files["context/post14d-SOURCE.json"],files["context/post14d-source-adoption.json"]);
  if(mode!=="check")throw Error("MODE");
  return new Function(files["author/check.js"])()(H,SOURCEraw,baseline);
};