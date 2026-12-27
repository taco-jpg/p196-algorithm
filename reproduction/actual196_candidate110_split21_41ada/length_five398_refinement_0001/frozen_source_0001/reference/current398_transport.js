function makeNineAlias398CheckpointTransport(tupleSlots) {
  if (tupleSlots.schema!=="p196.state_center_tuple_codec.v1" ||
      tupleSlots.states!==1198062178275840 || tupleSlots.centers!==11)
    throw Error("Exact current tuple codec required");
  const stateSchema="sparse-nine-alias398-tuple-length-three-Horn-frontier-v1";
  const deltaSchema="sparse-nine-alias398-tuple-length-three-Horn-append-checkpoint-v1";
  const transportSchema="nine-alias398-tuple-checkpoint-exact-text-transport-v1";
  const integerKeys=["parent","parentEdge","forceParent","forceEdge"];
  const b36=n=>{
    if(!Number.isSafeInteger(n)||n< -1)throw Error("Unsafe integer transport component");
    return n.toString(36);
  };
  const integer=s=>{
    if(typeof s!=="string")throw Error("Integer text required");
    const n=parseInt(s,36);
    if(!Number.isSafeInteger(n)||n< -1||n.toString(36)!==s)
      throw Error("Noncanonical integer transport component");
    return n;
  };
  const slotParts=k=>{
    const s=tupleSlots.read(k);
    return [s.state,s.centerSlot];
  };
  const tuple36=k=>slotParts(k).map(b36).join(",");
  const unTuple36=s=>{
    const a=s.split(",");
    if(a.length!==2)throw Error("Slot transport arity");
    return tupleSlots.make(integer(a[0]),integer(a[1]));
  };
  function validate(body) {
    const delta=body.schema===deltaSchema;
    if(!delta&&body.schema!==stateSchema)throw Error("Wrong current checkpoint schema");
    const header=delta?body.header:body;
    if(header.schema!==stateSchema||header.states!==tupleSlots.states||
        header.slotEncoding!=="state,centerSlot"||header.slotCountDecimal!=="13178683961034240")
      throw Error("Wrong exact tuple checkpoint header");
    tupleSlots.read(header.seedSlot);
    return delta;
  }
  function packNineAlias398Checkpoint(raw) {
    const body=JSON.parse(raw),delta=validate(body),finalLF=raw.endsWith("\n");
    if(raw!==JSON.stringify(body)+(finalLF?"\n":""))throw Error("Canonical exact JSON text required");
    const fields=delta?body.append:body,out={...fields};
    for(const k of integerKeys) {
      if(!Array.isArray(fields[k]))throw Error("Missing integer array "+k);
      out[k]={encoding:"base36",length:fields[k].length,text:fields[k].map(b36).join(",")};
    }
    if(!Array.isArray(fields.forced)||!Array.isArray(fields.queue)||!Array.isArray(fields.implications))
      throw Error("Missing tuple checkpoint arrays");
    out.forced={encoding:"base36-slot-tuples",length:fields.forced.length,
      text:fields.forced.map(tuple36).join(";")};
    out.queue={encoding:"base36-triples",length:fields.queue.length,text:fields.queue.map(key=>{
      const parts=key.split(",");
      if(parts.length!==3)throw Error("Product tuple arity");
      const values=parts.map(Number);
      if(values.map(String).join(",")!==key||values[0]<0||values[0]>=46)
        throw Error("Noncanonical physical product tuple");
      tupleSlots.make(values[1],0);tupleSlots.make(values[2],0);
      return values.map(b36).join(",");
    }).join(";")};
    out.implications={encoding:"base36-tuple-implications",length:fields.implications.length,
      text:fields.implications.map(e=>{
        if(Object.keys(e).join(",")!=="from,to,productIndex,terminalIndex")
          throw Error("Unexpected implication properties");
        return [...slotParts(e.from),...slotParts(e.to),e.productIndex,e.terminalIndex].map(b36).join(",");
      }).join(";")};
    return JSON.stringify({schema:transportSchema,kind:delta?"delta":"state",
      body:delta?{...body,append:out}:out,finalLF})+"\n";
  }
  function unpackNineAlias398Checkpoint(raw) {
    const t=JSON.parse(raw);
    if(t.schema!==transportSchema||(t.kind!=="state"&&t.kind!=="delta")||typeof t.finalLF!=="boolean")
      throw Error("Wrong tuple checkpoint transport");
    const body=t.body,fields=t.kind==="delta"?body.append:body,out={...fields};
    const entries=(v,encoding,separator)=>{
      if(v?.encoding!==encoding||!Number.isSafeInteger(v.length)||v.length<0||typeof v.text!=="string")
        throw Error("Malformed transport array");
      const a=v.text===""?[]:v.text.split(separator);
      if(a.length!==v.length)throw Error("Transport array length mismatch");
      return a;
    };
    for(const k of integerKeys)out[k]=entries(fields[k],"base36",",").map(integer);
    out.forced=entries(fields.forced,"base36-slot-tuples",";").map(unTuple36);
    out.queue=entries(fields.queue,"base36-triples",";").map(s=>{
      const a=s.split(",").map(integer);
      if(a.length!==3||a[0]<0||a[0]>=46)throw Error("Product transport arity or physical component");
      tupleSlots.make(a[1],0);tupleSlots.make(a[2],0);
      return a.map(String).join(",");
    });
    out.implications=entries(fields.implications,"base36-tuple-implications",";").map(s=>{
      const a=s.split(",").map(integer);
      if(a.length!==6)throw Error("Implication transport arity");
      return {from:tupleSlots.make(a[0],a[1]),to:tupleSlots.make(a[2],a[3]),
        productIndex:a[4],terminalIndex:a[5]};
    });
    const restored=t.kind==="delta"?{...body,append:out}:out;
    if(validate(restored)!==(t.kind==="delta"))throw Error("Transport kind mismatch");
    return JSON.stringify(restored)+(t.finalLF?"\n":"");
  }
  return {packNineAlias398Checkpoint,unpackNineAlias398Checkpoint};
}