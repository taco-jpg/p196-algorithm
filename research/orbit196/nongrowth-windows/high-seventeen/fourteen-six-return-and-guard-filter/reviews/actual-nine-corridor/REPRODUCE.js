async function reproduceActualNineCorridor(fetchRaw) {
  const contract={"checker":{"bytes":47724,"sha256":"ed15668ceb6289571621568b39f86caceb6cb6151efbb21f8375f762f2e04fc6","git_blob":"ddf8d5dded3904da9e2bbfdcce0599ce9af794b8","created":true,"whole_readback":true},"inputManifest":{"bytes":8087,"sha256":"b1af6f8334414cc3cca16fa3b9c2b37c07d0260a3ac25cc7aa6d1e2ade899159","git_blob":"aabb7b6e9dabea8993f22fb08807b797ad8df1c9","created":true,"whole_readback":true},"expectedReport":{"bytes":200741,"sha256":"7954989f62d50467662f509fc40fc3363882d00d53aa1f2196b88a89e7aef4b3","git_blob":"522d89f1c82045d1726be1b11835cf3911b2b480","created":true,"whole_readback":true}};
  const checkerRaw=await fetchRaw(contract.checker.git_blob);
  const {U,reviewActualNineCorridor}=new Function(checkerRaw+"\nreturn {U,reviewActualNineCorridor};")();
  function verify(raw,p){const got=U.pin(raw);for(const k of["bytes","sha256","git_blob"])if(got[k]!==p[k])throw Error("Exact identity mismatch: "+p.git_blob+" "+k);return raw;}
  verify(checkerRaw,contract.checker);
  const manifest=JSON.parse(verify(await fetchRaw(contract.inputManifest.git_blob),contract.inputManifest));
  const chunks=[];
  for(let i=0;i<manifest.parts.length;i++){
    const part=manifest.parts[i];if(part.index!==i)throw Error("Part order");
    chunks.push(verify(await fetchRaw(part.pin.git_blob),part.pin));
  }
  const inputRaw=verify(chunks.join(""),manifest.whole);
  const report=reviewActualNineCorridor(JSON.parse(inputRaw));
  const reportRaw=JSON.stringify(report,null,2)+"\n";
  verify(reportRaw,contract.expectedReport);
  const held=verify(await fetchRaw(contract.expectedReport.git_blob),contract.expectedReport);
  if(reportRaw!==held)throw Error("Whole report mismatch");
  return {report,reportRaw,whole_identical:true,native:0,host:0,old_suite_replay:0};
}
