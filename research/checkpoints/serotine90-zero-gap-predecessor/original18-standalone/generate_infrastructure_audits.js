function generateInfrastructureAudits(sources, parserSource, modules) {
 const L=new Function(parserSource+";return {maskComments,binders};")();
 return modules.map(module=>{
  const s=sources[module],masked=L.maskComments(s);
  const spaces=[...s.matchAll(/^namespace ([^\n]+)$/gm)].map(m=>m[1]);
  if(spaces.length!==1)throw Error("Expected one declared namespace");
  const ns=spaces[0],opens=s.split("\n").filter(x=>x.startsWith("open ")).join("\n"),declarations=[];
  for(const m of masked.matchAll(/^theorem\s+([A-Za-z0-9_'.]+)/gm)){
   const eq=masked.indexOf(" :=",m.index);if(eq<0)throw Error("Missing declaration assignment");
   const header=s.slice(m.index,eq),arguments_=L.binders(header);
   declarations.push({name:m[1],endpoint:ns+"."+m[1],full_header:header,arguments:arguments_,source_offset_utf16:m.index,source_delimiter:s.slice(eq,eq+7)});
  }
  const audit="import "+module+"\n\nnamespace "+ns+"\n"+(opens?opens+"\n":"")+
   "\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
   "/-! Exact imported statements for established dependency artifact interoperability only. Zero new mathematical endpoint credit. -/\n\n"+
   declarations.map(d=>d.full_header.replace(/^theorem\s+[A-Za-z0-9_'.]+/,"example")+" := by\n  exact @"+d.endpoint+
    (d.arguments.length?" "+d.arguments.map(a=>a.name).join(" "):"")+"\n\n#print axioms "+d.endpoint+"\n").join("\n")+"\nend "+ns+"\n";
  return {module,namespace:ns,declarations,audit};
 });
}
