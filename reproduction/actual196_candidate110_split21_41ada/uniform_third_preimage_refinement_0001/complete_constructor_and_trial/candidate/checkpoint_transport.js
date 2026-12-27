function packThirdProfileCheckpoint(raw){
  const body=JSON.parse(raw),fields=body.append||body;
  const ints=a=>({encoding:"base36",length:a.length,text:a.map(x=>x.toString(36)).join(",")});
  const out={...fields};
  for(const k of ["parent","parentEdge","forced","forceParent","forceEdge"])if(Array.isArray(fields[k]))out[k]=ints(fields[k]);
  if(Array.isArray(fields.queue))out.queue={encoding:"base36-triples",length:fields.queue.length,text:fields.queue.map(s=>s.split(",").map(x=>Number(x).toString(36)).join(",")).join(";")};
  if(Array.isArray(fields.implications))out.implications={encoding:"base36-implications",length:fields.implications.length,text:fields.implications.map(e=>[e.from,e.to,e.productIndex,e.terminalIndex].map(x=>x.toString(36)).join(",")).join(";")};
  const packed=body.append?{...body,append:out}:out;
  return JSON.stringify({schema:"third-profile-checkpoint-exact-text-transport-v1",kind:body.append?"delta":"state",body:packed,finalLF:raw.endsWith("\n")})+"\n";
}
function unpackThirdProfileCheckpoint(raw){
  const t=JSON.parse(raw);if(t.schema!=="third-profile-checkpoint-exact-text-transport-v1")throw Error("Wrong transport");
  const body=t.body,fields=t.kind==="delta"?body.append:body,out={...fields};
  const parse=(v,sep)=>v.text===""?[]:v.text.split(sep);
  for(const k of ["parent","parentEdge","forced","forceParent","forceEdge"]){
    const v=fields[k];if(v?.encoding==="base36"){out[k]=parse(v,",").map(x=>parseInt(x,36));if(out[k].length!==v.length)throw Error("Length mismatch "+k);}
  }
  if(fields.queue?.encoding==="base36-triples"){const v=fields.queue;out.queue=parse(v,";").map(x=>x.split(",").map(y=>String(parseInt(y,36))).join(","));if(out.queue.length!==v.length)throw Error("Queue length mismatch");}
  if(fields.implications?.encoding==="base36-implications"){const v=fields.implications;out.implications=parse(v,";").map(x=>{const [from,to,productIndex,terminalIndex]=x.split(",").map(y=>parseInt(y,36));return{from,to,productIndex,terminalIndex};});if(out.implications.length!==v.length)throw Error("Implication length mismatch");}
  return JSON.stringify(t.kind==="delta"?{...body,append:out}:out)+(t.finalLF?"\n":"");
}
return {packThirdProfileCheckpoint,unpackThirdProfileCheckpoint};