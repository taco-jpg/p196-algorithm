(function verifyActual20SourceRepair(files, referenceFiles, H) {
  const pin = raw => { const b = H.utf8(raw); return {bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}; };
  const checks=[];
  function check(name,value){if(!value)throw Error(name);checks.push({name,pass:true});}
  function publicHeaders(s){const lines=s.split("\n"),r=[];for(let i=0;i<lines.length;i++){if(/^theorem\s+/.test(lines[i])){let h=lines[i];while(!h.includes(":= by")&&i+1<lines.length)h+="\n"+lines[++i];r.push(h.slice(0,h.indexOf(":= by")));}}return r;}
  const R=JSON.parse(files["REPAIR.json"]);let carryCount=0,introCount=0;
  for(const m of R.modules){
    const short=m.module.split(".").pop(), original=files["original/"+short+".lean.txt"];
    const repaired=m.source_changed?files["repaired/"+short+".lean.txt"]:original;
    check(m.module+": original pinned",JSON.stringify(pin(original))===JSON.stringify({bytes:m.original_source.bytes,sha256:m.original_source.sha256,git_blob:m.original_source.git_blob}));
    const carryOld="  have hel13 : carry e 13 = 0 := by omega";
    const introOld="  refine ⟨hparent,?_⟩\n  intro h16";
    const cn=original.split(carryOld).length-1,kn=original.split(introOld).length-1;
    check(m.module+": bounded patterns",cn<=1&&kn<=1);carryCount+=cn;introCount+=kn;
    let inverse=repaired;for(const x of [...m.changes].reverse())inverse=inverse.replace(x.new,x.old);
    check(m.module+": exact whole source inverse",inverse===original);
    check(m.module+": all public theorem headers identical",JSON.stringify(publicHeaders(original))===JSON.stringify(publicHeaders(repaired)));
    check(m.module+": full original audit bound",pin(referenceFiles[m.audit.path]).git_blob===m.audit.git_blob);
    check(m.module+": original endpoint metadata bound",pin(referenceFiles[m.endpoints_file.path]).git_blob===m.endpoints_file.git_blob);
    check(m.module+": no proof escape tokens introduced",!/\b(sorry|admit|axiom|native_decide)\b/.test(m.changes.map(x=>x.new).join("\n")));
    if(JSON.stringify(pin(repaired))!==JSON.stringify(m.repaired_source))throw Error("repaired pin mismatch");
  }
  check("exact carry recurrence replacement count",carryCount===1);
  check("exact fifteen wrapper introductions",introCount===15);
  check("exact twenty source inventory",R.modules.length===20);
  check("full22 unchanged",R.modules.reduce((a,m)=>a+m.full_endpoint_count,0)===22);
  return {schema:"p196-actual20-repair-source-checks-v1",status:"PASS_DATA_ONLY",checks,check_count:checks.length,actual_cloud_javascript_executed:true,host_execution:0,native_execution:0,proof_credit:0};
})
