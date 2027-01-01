function checkActualApproachDelivery(input,readText,identity){
  const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass});
  const same=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const raw=p=>readText(p.git_blob),doc=p=>JSON.parse(raw(p));
  for(const[k,p]of Object.entries(input.references))ok("Complete text identity "+k,same(identity(raw(p)),p));
  const R=input.references,A=doc(R.API),I=doc(R.INDEX),M=doc(R.MAP),P=doc(R.APPEND),H=doc(R.HANDOFF),RB=doc(R.READBACK),D=doc(I.whole_addition_inverse),K=doc(I.private_adapter_credit),AC=doc(I.checks);
  for(const [key,expected]of Object.entries({source:R.source,driver:R.driver,API:R.API,declarations:R.declarations,full_types:R.types,contracts:R.contracts,closure:R.closure,Root_donor_inverse:R.inverse})){
    ok("Final index exact "+key,same(I[key],expected));
  }
  for(const [key,expected]of Object.entries({source:R.source,driver:R.driver,API:R.API,INDEX:R.INDEX,MAP:R.MAP,readback:R.READBACK})){
    ok("Final handoff exact "+key,same(H[key],expected));
  }
  const files=M.files.concat(P.files);
  ok("Seventeen current publication paths",files.length===17&&new Set(files.map(x=>x.path)).size===17);
  for(const row of files){
    const pin=row.pin||row;
    ok("Whole author placement "+row.path,same(identity(raw(pin)),pin)&&row.path.startsWith(M.root+"/"));
  }
  ok("Map stores exact source and driver text once",files.filter(r=>r.git_blob===R.source.git_blob).length===1&&files.filter(r=>r.git_blob===R.driver.git_blob).length===1);
  ok("Source and driver only research text paths",files.filter(r=>r.git_blob===R.source.git_blob||r.git_blob===R.driver.git_blob).every(r=>r.path.startsWith("research/checkpoints/")&&r.path.endsWith(".lean.txt")));
  ok("Complete source addition has empty before",D.source.before_utf8===""&&same(D.source.before,identity("")));
  ok("Complete source addition preserves exact authored bytes",D.source.after_utf8===raw(R.source)&&same(D.source.after,R.source));
  ok("Complete driver addition has empty before",D.driver.before_utf8===""&&same(D.driver.before,identity("")));
  ok("Complete driver addition preserves exact authored bytes",D.driver.after_utf8===raw(R.driver)&&same(D.driver.after,R.driver));
  ok("Addition inverse keeps exact donor transport",same(D.Root_donor_transport,R.inverse));
  ok("Private adapter credit retains two copies",K.count===2&&K.copies.length===2&&K.new_generic_theorem_credit===0);
  ok("Author static result is historical source-only 377 comparisons",AC.comparisons===377&&(Array.isArray(AC.findings)?AC.findings.length===0:AC.findings===0));
  ok("Index retains pending native status",I.native_claim===false&&I.counts.own_uncompiled===1&&I.status.includes("NATIVE_PENDING"));
  ok("No metadata author source/driver mutation or native entry",H.source_driver_edits_by_Runtime===0&&H.native_source_type_provider_execution===0&&H.original_endpoints===0&&D.native_execution===0);
  ok("Full author readback binds map",same(RB.map,R.MAP)&&Array.isArray(RB.findings)&&RB.findings.length===0);
  const Z=doc(R.original35_zero_entry);
  ok("Subsequent original35 zero-entry closure preserves actual58 authority",same(Z.unchanged_qualified_pool,A.current_authority.actual58)&&same(Z.unchanged_consumption_context,A.current_authority.current960)&&Z.execution_facts.source_processes===0&&Z.execution_facts.new_object_admissions===0);
  return{schema:"P196_ACTUAL_APPROACH_FINAL_DELIVERY_DISTINCT_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,scope:"Final source/API/closure delivery only; original35 zero-entry history adds no native source or type credit."};
}
