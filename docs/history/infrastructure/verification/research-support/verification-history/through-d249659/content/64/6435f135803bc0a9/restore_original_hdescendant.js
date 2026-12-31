function decodeBase64Strict(s){const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";if(s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;const out=new Uint8Array(s.length/4*3-pad);let k=0;for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);const v=(a<<18)|(b<<12)|(c<<6)|d;if(k<out.length)out[k++]=(v>>>16)&255;if(k<out.length)out[k++]=(v>>>8)&255;if(k<out.length)out[k++]=v&255;}return out;}
function restoreOriginalHDescendantObject(log, H) {
  const marker = "P196_RAW_EVIDENCE_V1 ";
  const records = log.split("\n").flatMap(line => {
    const at = line.indexOf(marker);
    if (at < 0) return [];
    const r = JSON.parse(line.slice(at + marker.length));
    return r.ordinal === 32 ? [r] : [];
  });
  if (records.length !== 209 || records[0].kind !== "file" ||
      records[0].path !== "targets/HDescendantForwardInvariantExclusions/objects/P196/Actual196NongrowthAdjacency/HDescendantForwardInvariantExclusions.olean" ||
      records.at(-1).kind !== "file_end" || records.at(-1).chunks !== 207) throw Error("original framing mismatch");
  const chunks = records.slice(1,-1);
  if (!chunks.every((c,i) => c.kind === "chunk" && c.index === i && c.ordinal === 32)) throw Error("original chunk order mismatch");
  const bytes = decodeBase64Strict(chunks.map(c => c.data).join(""));
  if (chunks.reduce((n,c) => n+c.raw_bytes,0) !== bytes.length) throw Error("original raw length mismatch");
  const header = H.utf8("blob "+bytes.length+"\0"), whole = new Uint8Array(header.length+bytes.length);
  whole.set(header,0); whole.set(bytes,header.length);
  const pin = {bytes:bytes.length,sha256:H.sha256(bytes),git_blob:H.sha1(whole)};
  const expected = {bytes:1898600,sha256:"46702e3c0def47c47d397f48c6e8fc429f019921b4c5172b1f7f227613a99be8",git_blob:"1cd1c3558b0e1948d71cbff9edd50244d8706015"};
  if (JSON.stringify(pin)!==JSON.stringify(expected) || records[0].pin.bytes!==pin.bytes ||
      records[0].pin.sha256!==pin.sha256 || records[0].pin.git_blob!==pin.git_blob) throw Error("original identity mismatch");
  return {pin,bytes};
}
