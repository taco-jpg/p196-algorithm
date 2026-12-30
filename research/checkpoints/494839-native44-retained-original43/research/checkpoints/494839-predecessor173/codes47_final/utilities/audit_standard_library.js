function auditQ24StandardLibrary(input,H) {
  const checks=[],records=[];
  const byPath=new Map(input.sources.map(x=>[x.path,x]));
  for(const r of input.records){
    const f=byPath.get(r.source_path);
    const ok1=!!f&&JSON.stringify(H.pin(f.text))===JSON.stringify(r.source_pin);
    checks.push({id:"stdlib."+r.name+".source_pin",pass:ok1});
    if(!ok1)throw Error("stdlib source pin "+r.name);
    const plain=r.name.startsWith("List.")||r.name.startsWith("Nat.")?r.name.slice(r.name.indexOf(".")+1):r.name;
    const occurrences=f.text.split(r.full).length-1;
    checks.push({id:"stdlib."+r.name+".unique_declaration",pass:occurrences===1&&r.full.includes("theorem "+plain)});
    if(occurrences!==1||!r.full.includes("theorem "+plain))throw Error("stdlib exact declaration "+r.name);
    const at=f.text.indexOf(r.full);
    const good=H.utf8(f.text.slice(0,at)).length===r.start_utf8_byte&&
      H.utf8(f.text.slice(0,at+r.full.length)).length===r.end_utf8_byte&&
      JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin);
    checks.push({id:"stdlib."+r.name+".complete_exact_interval",pass:good});
    if(!good)throw Error("stdlib interval "+r.name);
    records.push(r);
  }
  return {schema:"p196-selected220-carry-code-peer-stdlib-api-v1",reference_version:"v4.19.0",
    source_native_status:"READ_ONLY_REFERENCE_NO_COMPILATION",checks,records};
}
