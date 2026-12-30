/* New inactive35 packaging reproduction only; no author/proof/native execution. */
function reproduceNative35Packaging(checkerRaw, inputManifestRaw, partsByBlob) {
  const C={"bytes":29145,"sha256":"0337aad6000d6aacfa0b3ca374262e8aa9b035e7b7fbc710dcc433e5a60e7259","git_blob":"c67f26402f653481241856c86ce1e143a62e0483"},I={"bytes":1031635,"sha256":"877865a9c869751b7b7b47c9ca2db138fd4a51cc97d86226febf2d57086fb148","git_blob":"04610d017b2d754b32b4ea4b64ec83be852fe919"},M={"bytes":1714,"sha256":"111680446c76673ce8c217e7b4bcf14e0c8fcafcaf181885623359c1f6d8d308","git_blob":"160874882c8944e9d1974546b83fbfd0b96b785a"},R={"bytes":206652,"sha256":"b178e21f0e7d32e480f9737dd6dc3c884b1bf4ad9e3629babbe8791d1c059e73","git_blob":"16d6d47ac8bf845a547ee0bbeb3af1bf7cc9f12c"};
  const engine=new Function(checkerRaw+"\nreturn {review:checkNative35,pin:U.pin};")();
  const verify=(raw,p,label)=>{const q=engine.pin(raw);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error("Pin mismatch "+label+" "+k);};
  verify(checkerRaw,C,"checker");verify(inputManifestRaw,M,"manifest");
  const parts=JSON.parse(inputManifestRaw).parts.map((p,i)=>{if(p.index!==i)throw Error("Part order");const raw=partsByBlob[p.git_blob];if(typeof raw!=="string")throw Error("Missing part "+i);verify(raw,p,"part "+i);return raw;});
  const raw=parts.join("");verify(raw,I,"whole input");
  const output=JSON.stringify(engine.review(JSON.parse(raw)),null,2)+"\n";verify(output,R,"whole report");return output;
}
