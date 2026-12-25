function formatSavedQuery16Literal(rawResult, rawBase159, rawQuery11, rawSavedFive, template, sha256) {
  "use strict";
  const need=(ok,message)=>{if(!ok)throw new Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const pins={
    result:{sha256:"430636be0facb5d3246256cf2ba6562a803a7af9c1aa7695add52ba766fa84f9",bytes:1269298},
    base159:{sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",bytes:9570},
    query11:{sha256:"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8",bytes:1356314},
    savedFive:{sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",bytes:1412837},
    template:{sha256:"b2f3da002d04bd52bc5f963f52a1248c8ae828027f97221033b6cb8ee97e7dee",bytes:30777}
  };
  function pinned(s,k){
    need(typeof s==="string"&&bytes(s)===pins[k].bytes&&sha256(s)===pins[k].sha256,"immutable input "+k);
    return s;
  }
  const result=JSON.parse(pinned(rawResult,"result"));
  const base=JSON.parse(pinned(rawBase159,"base159"));
  const cache=JSON.parse(pinned(rawQuery11,"query11"));
  const savedFive=JSON.parse(pinned(rawSavedFive,"savedFive"));
  pinned(template,"template");
  need(result.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","exact result status");
  need(result.schema==="p196-saved-fifteenth-seventeen-twelve-low-one-product-v1","exact result schema");
  need(result.parent_nodes===2969&&result.parent_arrows===4773&&result.product_nodes===2975&&result.remaining_product_transitions===4788,"exact saved graph dimensions");
  need(result.parent_input.sha256==="d7563e73c81d9f90ef19b89461023627690159992a85edbe04f4b41ae042b044"&&result.parent_input.bytes===1181451,"exact original query15 parent binding");
  need(result.accepted_prerequisites.program.sha256==="89a4c5cf12348163005925c5ce5178ce95b2b5077f23026341c7b7ebd69098aa","actual executed query16 source");
  const cyc=result.analysis.cycle;
  need(cyc&&cyc.length===18&&cyc.rows.length===18,"exact original eighteen-row cycle");
  need(result.analysis.rank===null,"literal branch only");
  const expectedFields=["product_id","fifteenth_parent_id","fourteenth_parent_id","thirteenth_parent_id","twelfth_parent_id","eleventh_parent_id","tenth_parent_id","ninth_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","high_w","high_z","high_x","high_tail_prefix_code","eight_word_prefix_code","ten_row_gap_prefix_code","seventeen_ten_row_prefix_code","eight_eight_ten_row_prefix_code","seventeen_twelve_low_one_prefix_code"];
  need(JSON.stringify(cyc.row_fields)===JSON.stringify(expectedFields),"exact cycle field layout");
  need(base.original_ids.length===159&&base.rows.length===159,"saved159 dimensions");
  need(cache.linked_cases.length===1776,"original linked case count");
  need(savedFive.graph.five_row_nodes.length===2911,"original five-row label count");
  const n=cyc.length,rotation=cyc.rows.findIndex(r=>r[10]===0);
  need(n===18&&rotation===2,"exact original phase-zero rotation");
  const originalOffsets=Array.from({length:n},(_,i)=>(i+rotation)%n);
  const rows=originalOffsets.map(i=>cyc.rows[i].slice());
  rows.forEach((r,i)=>{
    need(r.length===expectedFields.length&&r.every(nat),"saved row domain");
    need(r[10]===i%6,"phase-zero rotation identity");
    need(r[8]<159&&base.original_ids[r[8]]===r[9],"original dense/base code identity");
    const b=base.rows[r[8]];
    need(b.p===r[10]&&b.w===r[11]&&b.z===r[12]&&b.x===r[13]&&b.b===r[14],"exact saved159 observed row");
  });
  const windowCases=new Map(cyc.linked_window_cases.map(r=>[r.start_offset,r.case_ids]));
  need(windowCases.size===9&&cyc.linked_window_cases.length===9,"nine recorded even windows");
  const linkedData=[],linkedRecords=[];
  for(let i=0;i<n;i+=2){
    const originalOffset=originalOffsets[i],ids=windowCases.get(originalOffset);
    need(Array.isArray(ids)&&ids.length===3,"recorded linked window "+originalOffset);
    for(let c=0;c<3;c++){
      const caseId=ids[c];need(nat(caseId)&&caseId<1776,"saved linked case ID");
      const old=cache.linked_cases[caseId];
      need(old&&old.id===caseId&&old.supported===true&&old.witness,"saved positive linked witness");
      const parameters=[
        ...Array.from({length:6},(_,j)=>rows[(i+j)%n][11+c]),
        ...Array.from({length:5},(_,j)=>rows[(i+j)%n][14+c]),
        ...Array.from({length:5},(_,j)=>rows[(i+j)%n][17+c])
      ];
      need(JSON.stringify(parameters)===JSON.stringify(old.parameters),"same sixteen-parameter linked lookup");
      const w=old.witness;
      need(Array.isArray(w.v)&&w.v.length===6&&Array.isArray(w.k)&&w.k.length===5&&
        Array.isArray(w.n)&&w.n.length===5&&Array.isArray(w.j)&&w.j.length===5,"exact21 witness layout");
      need([...w.v,...w.n].every(x=>nat(x)&&x<=18)&&[...w.k,...w.j].every(x=>x===0||x===1),"supplied witness numeric bounds");
      const tuple=[];
      for(let j=0;j<5;j++)tuple.push(w.v[j],w.k[j]);
      tuple.push(w.v[5]);
      for(let j=0;j<5;j++)tuple.push(w.n[j],w.j[j]);
      need(tuple.length===21,"twenty-one supplied values");
      linkedData.push(tuple);
      linkedRecords.push({new_start:i,original_start_offset:originalOffset,column:c,case_id:caseId,parameters,tuple,original_record:old});
    }
  }
  // Boundary digits come only from the ORIGINAL saved159 witness table.
  const cycleRows=[],boundaryRecords=[];
  for(let i=0;i<n;i++){
    const r=rows[i],next=rows[(i+1)%n];
    const digit=next[11]-((r[11]+r[14])%10);
    need(nat(digit)&&digit<10,"saved row boundary digit");
    const key=r[14]+","+r[17],table=base.boundary_digit_witnesses[key];
    need(Array.isArray(table)&&table.length===10,"original boundary table");
    const candidates=table.filter(x=>x.d===digit);
    need(candidates.length===1,"unique recorded boundary digit");
    const witness=candidates[0];
    need(nat(witness.v)&&witness.v<=18&&(witness.inlet===0||witness.inlet===1),"boundary witness domain");
    cycleRows.push([r[11],r[12],r[13],witness.v,witness.inlet]);
    boundaryRecords.push({new_offset:i,original_offset:originalOffsets[i],product_id:r[0],dense_base_id:r[8],original_base_id:r[9],table_key:key,digit,witness});
  }
  // Follow only the18 supplied IDs through exact saved parent pointers.
  // No graph construction, reachability, SCC, monitor transition or mask runs.
  function ancestorLookup(productId){
    let g=result.graph,id=productId;
    const chain=[],flat=[];
    for(let depth=0;depth<20;depth++){
      need(g&&Array.isArray(g.nodes)&&id<g.nodes.length,"saved parent node");
      const node=g.nodes[id];
      need(Array.isArray(node)&&node.length>0&&node.every(nat),"saved parent payload");
      chain.push({id,node:node.slice(),fields:g.node_fields.slice()});
      flat.push(id,...node);
      if(g.parent_graph){id=node[0];g=g.parent_graph;continue;}
      need(JSON.stringify(g.node_fields)===JSON.stringify(["fifth_parent_id","new_interval_prefix_code"]),"oldest embedded graph");
      const p=node[0],pn=g.parent_node_payloads[p];
      need(Array.isArray(pn)&&pn.length===2&&pn.every(nat),"fifth payload");
      const m=pn[0],mn=g.middle_node_payloads[m];
      need(Array.isArray(mn)&&mn.length===2&&mn.every(nat),"fourth payload");
      const a=mn[0],an=g.ancestor_node_payloads[a];
      need(Array.isArray(an)&&an.length===2&&an.every(nat),"third payload");
      const fiveId=an[0],five=savedFive.graph.five_row_nodes[fiveId];
      need(five&&Array.isArray(five.path)&&five.path.length===5&&five.path.every(x=>nat(x)&&x<159),"original saved five-row label");
      flat.push(p,...pn,m,...mn,a,...an,fiveId,...five.path);
      return {chain,flat,five_id:fiveId,five_record:five,embedded_parent_payloads:{fifth:{id:p,fields:g.parent_node_fields,node:pn},fourth:{id:m,fields:g.middle_node_fields,node:mn},third:{id:a,fields:g.ancestor_node_fields,node:an}}};
    }
    throw new Error("saved parent depth bound");
  }
  const ancestry=rows.map(r=>ancestorLookup(r[0]));
  let selectedSavedEdgeLookups=0;
  for(let i=0;i<n;i++){
    const current=ancestry[i],next=ancestry[(i+1)%n];
    need(current.chain.length===next.chain.length,"same ancestry depth");
    let graph=result.graph;
    for(let d=0;d<current.chain.length;d++){
      need(graph.adjacency[current.chain[d].id].includes(next.chain[d].id),"exact saved cycle edge");
      selectedSavedEdgeLookups++;
      if(graph.parent_graph)graph=graph.parent_graph;
    }
    need(savedFive.graph.adjacency[current.five_id].includes(next.five_id),"original saved five-row arrow");
    selectedSavedEdgeLookups++;
    const expected=Array.from({length:5},(_,j)=>rows[(i+n-4+j)%n][8]);
    need(JSON.stringify(current.five_record.path)===JSON.stringify(expected),"exact closing five-row label");
    for(let d=0;d<8;d++)need(current.chain[d].id===rows[i][d],"saved exact ancestor ID "+d);
    need(current.chain[0].node[0]===rows[i][1],"saved fifteenth parent identity");
    need(current.chain[0].node[1]===rows[i][25],"saved twelve-low-one after-state identity");
    need(current.chain[1].node[1]===rows[i][24],"saved eight-eight after-state identity");
    need(current.chain[2].node[1]===rows[i][23],"saved seventeen after-state identity");
    need(current.chain[3].node[1]===rows[i][22],"saved old ten after-state identity");
    need(current.chain[4].node[1]===rows[i][21],"saved eight after-state identity");
    need(current.chain[6].node[1]===rows[i][20],"saved high-tail after-state identity");
  }
  const eight=rows.map(r=>r[21]),ten=rows.map(r=>r[22]),seventeen=rows.map(r=>r[23]),eightEight=rows.map(r=>r[24]),twelve=rows.map(r=>r[25]);
  need([...eight,...ten,...seventeen,...eightEight,...twelve].every(x=>nat(x)&&x<2744),"five packed state ranges");
  const incoming=a=>a.map((_,i)=>a[(i+n-1)%n]);
  const originalNonref=new Set(cyc.nonreference_x_positions);
  const nonref=originalOffsets.findIndex(i=>originalNonref.has(i));
  need(nonref>=0&&nonref<n,"recorded nonreference offset");
  const nums=a=>"["+a.join(",")+"]";
  const nested=a=>"["+a.map(nums).join(",\n   ")+"]";
  const rowText="["+cycleRows.map(r=>"⟨"+r.join(",")+"⟩").join(",\n   ")+"]";
  const packed=a=>"["+a.map(x=>"⟨"+x+",by decide⟩").join(",")+"]";
  const replacements={
    "__RESULT_SHA256__":pins.result.sha256,
    "__PERIOD__":String(n),
    "__CYCLE_ROWS__":rowText,
    "__RECORDED_INLETS__":nums(rows.map(r=>r[14])),
    "__LINKED_WITNESSES__":nested(linkedData),
    "__ORIGINAL_OFFSETS__":nums(originalOffsets),
    "__ORIGINAL_IDS__":nums(rows.map(r=>r[9])),
    "__PRODUCT_IDS__":nums(rows.map(r=>r[0])),
    "__PARENT_IDS__":nums(rows.map(r=>r[1])),
    "__EIGHT_AFTER__":nums(eight),
    "__TEN_AFTER__":nums(ten),
    "__SEVENTEEN_AFTER__":nums(seventeen),
    "__EIGHT_EIGHT_AFTER__":nums(eightEight),
    "__TWELVE_AFTER__":nums(twelve),
    "__ANCESTOR_CONTEXTS__":nested(ancestry.map(r=>r.flat)),
    "__FIVE_ROW_HISTORIES__":nested(ancestry.map(r=>r.five_record.path)),
    "__EIGHT_INCOMING__":packed(incoming(eight)),
    "__TEN_INCOMING__":packed(incoming(ten)),
    "__SEVENTEEN_INCOMING__":packed(incoming(seventeen)),
    "__EIGHT_EIGHT_INCOMING__":packed(incoming(eightEight)),
    "__TWELVE_INCOMING__":packed(incoming(twelve)),
    "__NONREFERENCE_OFFSET__":String(nonref)
  };
  let source=template;
  for(const [key,value]of Object.entries(replacements)){
    need(source.split(key).length===2,"unique formatting slot "+key);
    source=source.replace(key,value);
  }
  need(!/__[_A-Z0-9]+__/.test(source),"no unfilled slot");
  const names=[...source.matchAll(/^#print axioms ([a-zA-Z0-9_]+)$/gm)].map(m=>m[1]);
  need(names.length===12,"exact twelve audit endpoints");
  need(bytes(source)<=100000,"bounded generated source");
  const audit="import P196.UniformSixRelaxationProbe.SeventeenTwelveLowOneProductCycle\n"+
    names.map(n=>"#print axioms UniformSixRelaxationProbe.SeventeenTwelveLowOneProductCycle."+n).join("\n")+"\n";
  return {
    schema:"p196-query16-literal18-formatting-result.v1",
    status:"FORMATTED_SAVED_LITERAL_ONLY_NOT_COMPILED",
    source,source_sha256:sha256(source),source_bytes:bytes(source),
    audit,audit_sha256:sha256(audit),audit_bytes:bytes(audit),
    period:n,original_start_phase:cyc.rows[0][10],phase_zero_rotation_offset:rotation,
    original_offset_mapping:originalOffsets,
    source_public_audits:names,
    lookup:{row_fields:expectedFields,original_cycle_rows:cyc.rows,rotated_cycle_rows:rows,
      boundary_records:boundaryRecords,linked_records:linkedRecords,
      ancestry_records:ancestry,eight_after:eight,ten_after:ten,seventeen_after:seventeen,eight_eight_after:eightEight,twelve_after:twelve,
      eight_incoming:incoming(eight),ten_incoming:incoming(ten),seventeen_incoming:incoming(seventeen),eight_eight_incoming:incoming(eightEight),twelve_incoming:incoming(twelve),
      nonreference_new_offset:nonref,nonreference_original_offset:originalOffsets[nonref]},
    original_input_pins:pins,
    operation_counts:{formatting_passes:1,supplied_rows:n,boundary_digit_lookups:n,
      cached_linked_witness_lookups:linkedRecords.length,selected_saved_edge_lookups:selectedSavedEdgeLookups,
      graph_queries:0,old_formatter_calls:0,old_mapper_calls:0,SCC_runs:0,support_searches:0,
      monitor_factory_calls:0,monitor_transition_calls:0,finite_mask_evaluations:0,Lean_calls:0},
    qualifications:{all_old_certificate_predicates_retained:true,
      five_saved_monitor_streams:true,closing_states_not_reset:true,inherited_overlap_state10_retained:true,
      new_singleton_prefix_states1_through11:true,
      same_linked21tuple_per_even_window:true,full_graph_coverage_claimed:false,
      physical_realization_claimed:false,hidden_period_assumed:false,minimal_period_claimed:false,
      native_acceptance:false}
  };
}
