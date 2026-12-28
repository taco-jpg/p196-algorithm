function reconstructBuilderReceipt(node, standaloneAxioms) {
 const field=(n,k)=>n.entries.find(e=>e.key.value===k);
 const order=(n,keys)=>{ const known=new Set(keys); if(n.entries.some(e=>!known.has(e.key.value)))throw Error("unknown builder key"); return {kind:"object",entries:keys.map(k=>field(n,k)).filter(Boolean)}; };
 const top=order(node,["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256","steps","passed","source_unchanged","olean_sha256","axioms","axiom_audit_passed"]);
 const steps=field(top,"steps").node;
 steps.items=steps.items.map(s=>order(s,["name","command","exit_code","seconds","maxrss_kib","log","log_sha256"]));
 if(field(top,"axioms")){if(!standaloneAxioms)throw Error("missing original axiom insertion order");field(top,"axioms").node=standaloneAxioms;}
 function format(n,level){
  if(n.kind==="string"||n.kind==="scalar")return n.raw;
  if(n.kind==="array")return n.items.length?"[\n"+n.items.map(v=>" ".repeat((level+1)*2)+format(v,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"]":"[]";
  if(n.kind!=="object")throw Error("token type");
  return n.entries.length?"{\n"+n.entries.map(e=>" ".repeat((level+1)*2)+e.key.raw+": "+format(e.node,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"}":"{}";
 }
 return format(top,0)+"\n";
}
