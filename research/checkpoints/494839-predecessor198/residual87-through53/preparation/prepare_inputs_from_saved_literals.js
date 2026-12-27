function assembleResidual87Inputs(docs) {
  "use strict";
  const ck=(b,m)=>{if(!b)throw new Error(m);};
  const get=k=>{const d=docs[k];ck(d&&typeof d.text==="string"&&d.pin,"MISSING:"+k);return d;};
  const lookup=JSON.parse(get("lookup").text);
  ck(lookup.status==="COMPLETE"&&lookup.phase===45&&lookup.depth===7&&
    lookup.query_count===93&&lookup.covered===6&&lookup.missing===87,
    "SAVED_LOOKUP_SCOPE");
  const selected=lookup.records.filter(r=>r.covered===false);
  ck(selected.length===87&&selected.every((r,i)=>
    r.query_index>=0&&r.query_index<93&&r.provider_indices.length===0&&
    r.row.length===7&&(i===0||selected[i-1].query_index<r.query_index)),
    "SAVED_RECORD_SHAPE");
  ck(JSON.stringify(selected.map(r=>r.row))===JSON.stringify(lookup.missing_rows),
    "SAVED_MISSING_COPY");
  const residualMatch=get("actual").text.match(
    /def residualAt45 : List \(List Nat\) := (\[[^\n]*\])/);
  ck(residualMatch&&JSON.stringify(JSON.parse(residualMatch[1]))===
    JSON.stringify(lookup.missing_rows),"LEAN_LITERAL_COPY");
  const leftMatch=get("spec").text.match(
    /def leftRows : List \(List Nat\) := ([\s\S]*?)\n\ndef leftRow /);
  ck(leftMatch,"LEFT_ROWS_DECLARATION");
  const left_rows=JSON.parse(leftMatch[1]);
  ck(left_rows.length===8&&left_rows.every(r=>r.length===20),"LEFT_ROWS_SHAPE");
  const terminal_domains={};
  for(let s=45;s<=53;s++){
    const re=new RegExp("^  \\| "+s+" => (\\[[^\\n]*\\])$","m");
    const m=get("terminal").text.match(re);ck(m,"TERMINAL_LITERAL:"+s);
    terminal_domains[s]=JSON.parse(m[1]);
  }
  ck(JSON.stringify(Object.values(terminal_domains).map(x=>x.length))===
    "[97,58,22,31,8,8,7,7,2]","TERMINAL_LITERAL_COUNTS");
  const pairMatch=get("pairs").text.match(
    /def pairDomain : List \(Nat × Nat\) :=\s*(\[[\s\S]*?\])/);
  ck(pairMatch&&/^[\[\]()0-9,\s]+$/.test(pairMatch[1]),"PAIR_LITERAL_GRAMMAR");
  const pair53_domain=JSON.parse(pairMatch[1].replace(
    /\(\s*([0-9]+)\s*,\s*([0-9]+)\s*\)/g,"[$1,$2]"));
  ck(pair53_domain.length===10,"PAIR_LITERAL_COUNT");
  const roots=selected.map((r,i)=>({id:i,query_index:r.query_index,
    prefix:r.row,context_ids:[i]}));
  const context_table=selected.map((r,i)=>({id:i,root:i,query_index:r.query_index,
    code:1,phase:45,prefix:r.row,source_data:get("lookup").pin.git_blob}));
  return {
    schema:"p196-code1-residual87-phase45-through53-input-v1",
    source_phase:45,terminal_phase:53,roots,context_table,
    provenance:{
      source_data:get("lookup").pin,lookup_execution:get("lookup_execution").pin,
      actual_source:get("actual").pin,actual_packet:get("actual_packet").pin,
      full_family_source:get("full_family").pin,
      terminal_domain_source:get("terminal").pin,pair53_source:get("pairs").pin,
      guard_source:get("guard").pin,guard_supplier:get("shorter_guard").pin,
      corrected_suffix:get("suffix").pin,corrected_prior_actual:get("through45").pin
    },
    left_rows,terminal_domains,pair53_domain,
    source_pins:Object.entries(docs).map(([role,d])=>({role,path:d.path,...d.pin})),
    limits:{wall_ms:15000,max_nodes:44457,max_bit_obligations:44370,
      max_context_witnesses:22272,max_output_bytes:134217728},
    qualification:{
      roots:"Exactly the87 saved missing phase45 take7 literals, ordered by their original93-row query index; source-family realization is not asserted.",
      copying:"Only existing saved rows and existing Lean literal tables are copied. No provider equality test, edge, guard, recurrence, search or classifier is evaluated.",
      actual_entry:"The source supplier preserves SAME caps/rows/base/width15 and the actual h27/h36 facts. Original Fresh remains a separate alternative.",
      guard:"The complete inherited oneGuard is required at46..53, including every terminalDomain and the exact pairDomain at53.",
      inlets:"Both Fin2 alternatives at every new reachable source45..52, independent of all earlier saved witnesses.",
      terminal:"A phase53 survivor is only a retained guarded partial-prefix path; no later extension or whole cap is claimed.",
      status:"PREPARED_NEW_QUERY_NOT_INVOKED"
    }
  };
}
