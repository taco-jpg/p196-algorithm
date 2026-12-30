function copyNew36ContinuationInputs(docs, pin) {
  "use strict";
  const need=(b,m)=>{if(!b)throw Error(m);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fixed={
    data:"448649e7bbb15ceaa5ee8064d9476a0aedd0b2ab",
    actual:"77ae09a71afabfeb747e8cf8ccc71c1a84935588",
    head:"c6f7bb2bf999ac55e4f2a6289c47d9bf5f1b3831",
    api:"c6738a6fadb6d4879257c33e8d4b9d59eb4eb105",
    prior_input:"1e8f9d7431526852e06b1a45269c552c3b961a46"
  };
  for(const [key,git] of Object.entries(fixed)){
    const d=docs[key];need(d && d.pin.git_blob===git && same(pin(d.text),d.pin),"INPUT_PIN:"+key);
  }
  const data=JSON.parse(docs.data.text),api=JSON.parse(docs.api.text);
  const old=JSON.parse(docs.prior_input.text),actualAPI=JSON.parse(docs.actual_api.text);
  need(data.schema==="p196-code1-third-new-head27-result-v1" && data.status==="COMPLETE","SAVED_DATA_STATUS");
  need(data.scope.from===27 && data.scope.to===36 && data.scope.initial_depth===12 &&
    data.scope.final_depth===10 && data.pairs===126,"SAVED_DATA_SCOPE");
  const layer=data.layers[data.layers.length-1],rows=layer.rows;
  need(layer.phase===36 && layer.depth===10 && rows.length===36 &&
    new Set(rows.map(q=>q.join(","))).size===36 &&
    rows.every(q=>q.length===10 && q.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),"EXACT_ENDPOINT_LAYER");
  const pAt36=actualAPI.own.find(r=>r.name==="pAt36");
  need(pAt36 && pAt36.source.git_blob===docs.actual.pin.git_blob &&
    docs.actual.text.includes(pAt36.full),"ACTUAL_LITERAL_SOURCE");
  const literal=JSON.parse(pAt36.full.slice(pAt36.full.indexOf(":=")+2).trim());
  need(same(literal,rows),"ACTUAL_P_AT36_EXACT");
  const leftDecl=api.called.find(r=>r.name==="leftRows").full;
  const leftRows=JSON.parse(leftDecl.slice(leftDecl.indexOf(":=")+2).trim());
  const terminalDecl=api.called.find(r=>r.name==="terminalDomain").full;
  const line=terminalDecl.split("\n").find(x=>x.trimStart().startsWith("| 45 => "));
  need(typeof line==="string","DOMAIN45_DECLARATION");
  const terminal45=JSON.parse(line.slice(line.indexOf("=>")+2).trim());
  need(same(leftRows,data.input.left_rows) && same(leftRows,old.left_rows) &&
    same(terminal45,old.terminal45_domain) && terminal45.length===97,"UNCHANGED_PORT_AND_DOMAIN_LITERALS");
  const roots=rows.map((prefix,i)=>({id:i,endpoint_index:i,prefix:prefix.slice(),context_ids:[i]}));
  const context_table=rows.map((prefix,i)=>({id:i,root:i,endpoint_index:i,code:1,
    phase:36,prefix:prefix.slice(),source_data:docs.data.pin.git_blob}));
  const input={
    schema:"p196-code1-new36-phase36-through45-input-v1",
    source_phase:36,terminal_phase:45,roots,context_table,
    provenance:{source_data:docs.data.pin,actual_source:docs.actual.pin,
      head27_source:docs.head.pin,actual_source_peer:docs.actual_peer.pin,
      actual_complete_API:docs.actual_api.pin,
      prior_new36_lookup:docs.lookup.pin,prior_lookup_receipt:docs.lookup_receipt.pin},
    left_rows:leftRows,terminal45_domain:terminal45,
    source_pins:api.source_map,
    limits:{wall_ms:15000,max_nodes:36828,max_bit_obligations:36792,
      max_context_witnesses:18432,max_output_bytes:134217728},
    qualification:{
      copying:"Exact ordered saved phase36 literals; no earlier transitions are evaluated or reconstructed.",
      actual_entry:"The source supplier retains SAME caps/rows/base and derives phase36 membership from the exact actual head27; code1 labels are provenance only.",
      actual_guards:"Existing caps_shorter_guards requires width15, the actual phase27 take7, and actual phase36 fifth13. Those facts remain explicit in any later actual consumer.",
      inlets:"Both bits at every reachable new source; no inlet is chosen from an old witness.",
      old_scope:"The old22 and old42 computations are neither inputs to this frontier nor reexecuted.",
      status:"PREPARED_NEW_QUERY_NOT_INVOKED"
    }
  };
  return {input,receipt:{schema:"p196-code1-new36-input-copy-receipt-v1",
    operation:"SAVED_LITERAL_COPY_AND_BINDING_ONLY",roots:36,contexts:36,source_phase:36,
    terminal_phase:45,order:"Original phase36 endpoint index0..35",
    input_pins:Object.fromEntries(Object.entries(docs).map(([k,v])=>[k,v.pin])),
    left_rows_equal:true,terminal45_domain_equal:true,actual_pAt36_equal:true,
    mathematical_transition_calls:0,evaluator_calls:0,native_calls:0}};
}
