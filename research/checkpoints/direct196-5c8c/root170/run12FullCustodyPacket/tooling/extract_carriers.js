/* Read-only extraction of exact carrier shard bytes after completed full39 decode.
 * Original decoder b59f57a53660faf2adb304df9f7e78255a8a6c39 is retained literally.
 * No gzip decompression or original-member regeneration is performed here.
 */
const carrierAddition = `
  function extractCarrierShards(logs,E,policyText) {
    const C=policyAndExpectation(policyText,E,false);
    need(Array.isArray(logs)&&logs.length===E.jobs.length,"complete retained logs");
    const rows=logs.map(log=>parseJob(log,E,C)).sort((a,b)=>a.index-b.index);
    need(rows.every((p,i)=>p.index===i&&!p.incomplete),"complete unique shard indices");
    const manifests=rows.filter(p=>p.manifest_text!==null);
    need(manifests.length===1,"one exact original manifest");
    const M=manifestCheck(manifests[0].manifest_text,E,C);
    need(rows.length===M.shards.length,"complete shard coverage");
    return rows.map(p=>{
      const sr=M.shards[p.index];
      need(same(p.header.shard,sr),"exact manifest shard");
      const raw=fromBase64(p.wire,sr.bytes);
      equalPin(identity(raw),pickPin(sr),"exact original shard "+p.index);
      return {index:p.index,path:sr.path,pin:pickPin(sr),body:asciiText(raw)};
    });
  }
`;
function deriveCarrierExtractor(originalDecoderSource) {
  const anchor="  return Object.freeze({\n    decode:(logs,expected,policyText)=>decodeBound(logs,expected,policyText,false),";
  if(originalDecoderSource.split(anchor).length!==2)throw new Error("one literal decoder export anchor required");
  return originalDecoderSource.replace(anchor,carrierAddition+"  return Object.freeze({\n    extractCarrierShards,\n    decode:(logs,expected,policyText)=>decodeBound(logs,expected,policyText,false),");
}
return deriveCarrierExtractor;
