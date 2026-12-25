function extractLinkedSixLiteral(raws, template, hashUtf8) {
  "use strict";
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const nat=n=>Number.isSafeInteger(n)&&n>=0;
  const PINS=[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699],["9aa2d749216a53908b3b2e452b7b8ebae33adde0","203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6",532624],["2f4cc704c7c9cc81e29abc9b5843a05d8aaf7c63","7c0cef96e4e99f37129e5cea39028bc174af3f96b2ba932a27a9ef511cb346aa",619729],["516770f523e3cbcaf18b43a600824b3c0092077f","74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8",1356314]];
  need(Array.isArray(raws)&&raws.length===PINS.length,"eight exact immutable inputs");
  raws.forEach((raw,i)=>{const h=hashUtf8(raw);need(h.sha256===PINS[i][1]&&h.bytes===PINS[i][2],"input identity "+i);});
  const th=hashUtf8(template);
  need(th.sha256==="8b5e8a103de832e17dc917f4713f3882ca12c7adba09d9d8b1e9a7abd4678fe8"&&th.bytes===10792,"exact frozen Linked template");
  const [base,old,sixth,seventh,eighth,ninth,tenth,r]=raws.map(JSON.parse);
  const U=[2,4,8,16,14,10],N=12;
  need(r.schema==="p196-saved-tenth-linked-six-filter-v1"&&r.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","complete actual eleventh result");
  need(eq(r.ancestor_inputs,PINS.slice(0,6)),"exact original six ancestor identities");
  need(r.parent_input.blob===PINS[6][0]&&r.parent_input.sha256===PINS[6][1]&&r.parent_input.bytes===PINS[6][2],"exact tenth parent identity");
  need(r.execution.invocations===1&&r.execution.new_products===0&&r.execution.new_edge_filters===1&&
    r.execution.new_scc_analyses===1&&r.execution.old_support_solver_calls===0&&
    r.execution.old_queries_repeated===0&&r.execution.compiler_or_checker_calls===0,"actual one-shot query status");
  need(eq(r.graph.node_fields,["tenth_parent_id"])&&r.graph.identity_parent_embedding===true&&
    r.graph.all_parent_ids_preserved===true&&eq(r.graph.parent_graph,tenth.graph),"exact identity-preserving tenth parent");
  need(eq(tenth.graph.node_fields,["ninth_parent_id","high_tail_prefix_code"])&&eq(tenth.graph.parent_graph,ninth.graph),"exact prior tenth graph");
  need(eq(ninth.graph.node_fields,["eighth_parent_id"])&&eq(ninth.graph.parent_graph,eighth.graph),"exact prior ninth graph");
  need(eq(eighth.graph.node_fields,["seventh_parent_id","ninth_prefix_code"])&&eq(eighth.graph.parent_graph,seventh.graph),"exact prior eighth graph");
  need(eq(seventh.graph.parent_graph,sixth.graph),"exact prior seventh graph");
  need(r.analysis.rank===null&&r.analysis.cycle!==null,"rank branch stops; no replacement cycle");
  const cy=r.analysis.cycle,fields=cy.row_fields,rawRows=cy.rows;
  need(cy.length===N&&Array.isArray(rawRows)&&rawRows.length===N,"returned period12 only");
  need(eq(fields,["product_id","tenth_parent_id","ninth_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","high_w","high_z","high_x","high_tail_prefix_code"]),"exact eleventh row schema");
  need(rawRows.every(row=>Array.isArray(row)&&row.length===fields.length&&row.every(nat)),"exact integer row data");
  const originalRows=rawRows.map(row=>Object.fromEntries(fields.map((k,j)=>[k,row[j]])));
  const rotation=originalRows.findIndex(row=>row.p===0);
  need(rotation>=0,"one recorded phase-zero rotation");
  const rows=originalRows.slice(rotation).concat(originalRows.slice(0,rotation)),dense=rows.map(x=>x.dense_base_id);
  const actual=dense.map(i=>{need(nat(i)&&i<base.rows.length,"base row ID");return base.rows[i];});
  function rowAt(table,index,label){
    need(Array.isArray(table)&&nat(index)&&index<table.length,label+" index");
    const value=table[index];need(Array.isArray(value),label+" row");return value;
  }
  function historyAt(id){
    const linked=rowAt(r.graph.nodes,id,"eleventh");
    need(linked.length===1&&linked[0]===id,"identity tenth projection");
    const ten=rowAt(tenth.graph.nodes,linked[0],"tenth");
    const nine=rowAt(ninth.graph.nodes,ten[0],"ninth");
    need(nine.length===1&&nine[0]===ten[0],"identity eighth projection");
    const eight=rowAt(eighth.graph.nodes,nine[0],"eighth");
    const seven=rowAt(seventh.graph.nodes,eight[0],"seventh");
    const six=rowAt(sixth.graph.nodes,seven[0],"sixth");
    const fifth=rowAt(sixth.graph.parent_node_payloads,six[0],"fifth");
    const middle=rowAt(sixth.graph.middle_node_payloads,fifth[0],"middle");
    const ancestor=rowAt(sixth.graph.ancestor_node_payloads,middle[0],"ancestor");
    need(nat(ancestor[0])&&ancestor[0]<old.graph.five_row_nodes.length,"saved five-row history ID");
    const h=old.graph.five_row_nodes[ancestor[0]];
    need(h&&Array.isArray(h.path)&&h.path.length===5,"saved five-row history");
    return {path:h.path,tenth_parent_id:linked[0],ninth_parent_id:ten[0],high_tail_prefix_code:ten[1]};
  }
  function ports(a){
    const lz=Math.floor((a.w+a.b)/10),lx=Math.floor((a.z+lz)/10);
    const hx=Math.floor((a.x+Math.floor(U[a.p]/10))/10),hz=Math.floor((a.z+hx)/10),hw=Math.floor((a.w+hz)/10);
    return {a:[a.w,a.z,a.x],l:[a.b,lz,lx],h:[hw,hz,hx]};
  }
  need(cy.all_parent_edges===true&&cy.all_five_row_wraps===true&&cy.all_linked_wraps===true&&
    cy.all_old_masks_retained_by_parent_edges===true,"recorded full wrap controls");
  for(let i=0;i<N;i++){
    const x=rows[i],a=actual[i],next=rows[(i+1)%N],h=historyAt(x.product_id),p=ports(a);
    need(x.p===i%6&&["p","w","z","x","b"].every(k=>x[k]===a[k]),"exact returned base labels");
    need(base.original_ids[dense[i]]===x.original_base_id,"original base ID");
    need(h.tenth_parent_id===x.tenth_parent_id&&h.ninth_parent_id===x.ninth_parent_id&&h.high_tail_prefix_code===x.high_tail_prefix_code,"exact inherited context");
    need(h.path.every((v,j)=>v===dense[(i+N-4+j)%N]),"five-row cyclic history");
    need(x.low_z===p.l[1]&&x.low_x===p.l[2]&&x.high_w===p.h[0]&&x.high_z===p.h[1]&&x.high_x===p.h[2],"actual derived low/high ports");
    need(base.adjacency[dense[i]].includes(dense[(i+1)%N]),"original closing edge");
    need(r.graph.adjacency[x.product_id].includes(next.product_id)&&tenth.graph.adjacency[x.tenth_parent_id].includes(next.tenth_parent_id),"eleventh/tenth closing edge");
  }
  for(let j=0;j<N;j+=2)for(let c=0;c<3;c++){
    const ps=Array.from({length:8},(_,i)=>ports(actual[(j+i)%N]));
    const v=[0,0,0,7,15,5,11,6],l={2:0,3:1,5:1,6:0};
    need(!(ps.every((p,i)=>p.a[c]===v[i])&&Object.entries(l).every(([i,b])=>ps[Number(i)].l[c]===b)),"actual eight-row zero-mask wrap");
  }
  for(let j=0;j<N;j+=2)for(let c=0;c<3;c++){
    const ps=Array.from({length:9},(_,i)=>ports(actual[(j+i)%N]));
    const sixValues=[11,8,17,12,5,9],sixLows=[0,1,0,0,1];
    const sixMatch=sixValues.every((v,i)=>ps[i].a[c]===v)&&
      sixLows.every((l,i)=>ps[i].l[c]===l);
    need(!sixMatch,"actual six-row ElevenPattern wrap; inlet5 free");
    const prefix=[8,16,14,9,0,0,0].every((v,i)=>ps[i].a[c]===v);
    if(prefix&&ps[7].a[c]===6&&ps[6].l[c]===0)
      need(ps[7].l[c]===1&&13<=ps[8].a[c]&&ps[8].a[c]<=14,"actual terminal6 ninth implication");
    if(prefix&&ps[7].a[c]===8&&ps[6].l[c]===1)
      need(ps[7].l[c]===1&&17<=ps[8].a[c]&&ps[8].a[c]<=18,"actual terminal8 ninth implication");
  }
  for(let j=0;j<N;j+=2)for(let c=0;c<3;c++){
    const ps=Array.from({length:6},(_,i)=>ports(actual[(j+i)%N]));
    const values=[11,8,17,16,14,9],lows=[0,1,0,1,0];
    need(!(values.every((v,i)=>ps[i].a[c]===v)&&
      lows.every((l,i)=>ps[i].l[c]===l)),"actual Sixteen six-row wrap; inlet5 free");
  }
  for(let j=0;j<N;j+=2)for(let c=0;c<3;c++){
    const ps=Array.from({length:8},(_,i)=>ports(actual[(j+i)%N]));
    const values=[11,8,17,16,14,9,0,0],lows=[0,1,0];
    need(!(values.every((v,i)=>ps[i].a[c]===v)&&
      lows.every((l,i)=>ps[i].l[c]===l)),"actual HighTail eight-row wrap; inlets3..7 free");
  }
  const boundaryLookups=[],leanRows=[];
  for(let j=0;j<N;j++){
    const a=actual[j],target=actual[(j+1)%N],p=ports(a);
    const digit=j%2===0?target.w-((a.w+a.b)%10):0;
    need(nat(digit)&&digit<=9,"boundary remainder table domain");
    const key=a.b+","+p.h[0],found=base.boundary_digit_witnesses[key].filter(x=>x.d===digit);
    need(found.length===1,"unique existing boundary table lookup");
    const pair=found[0];
    need(Math.floor((pair.v+pair.inlet)/10)===a.b&&(pair.v+p.h[0])%10===digit,"exact boundary ports");
    const update=(a.w+a.b)%10+(j%2===0?(pair.v+p.h[0])%10:(a.w+p.h[1])%10);
    need(update===target.w,"exact retained w update");
    boundaryLookups.push({offset:j,dense_source:dense[j],dense_target:dense[(j+1)%N],table_key:key,table_entry:{...pair}});
    leanRows.push([a.w,a.z,a.x,pair.v,pair.inlet]);
  }
  const linkedWitnesses=[],linkedProvenance=[];
  need(Array.isArray(cy.linked_window_cases)&&cy.linked_window_cases.length===6,"six recorded even-start case rows");
  for(let offset=0;offset<N;offset+=2){
    const originalOffset=(offset+rotation)%N;
    const windowRows=cy.linked_window_cases.filter(x=>x.start_offset===originalOffset);
    need(windowRows.length===1&&Array.isArray(windowRows[0].case_ids)&&windowRows[0].case_ids.length===3,"exact cached three-column case IDs");
    const ids=windowRows[0].case_ids;
    const sourceId=rows[(offset+4)%N].product_id,targetId=rows[(offset+5)%N].product_id;
    const decisions=r.graph.edge_decisions.filter(x=>x[0]===sourceId&&x[1]===targetId);
    need(decisions.length===1&&decisions[0].length===6&&decisions[0][2]===0&&eq(decisions[0].slice(3),ids),"exact retained six-window edge decision");
    for(let column=0;column<3;column++){
      const id=ids[column];need(nat(id)&&id<r.linked_cases.length,"cached Linked case ID");
      const c=r.linked_cases[id];
      need(c&&c.id===id&&c.supported===true&&c.witness!==null,"explicit positive cached Linked witness");
      const ps=Array.from({length:6},(_,i)=>ports(actual[(offset+i)%N]));
      const parameters=ps.map(p=>p.a[column]).concat(ps.slice(0,5).map(p=>p.l[column]),ps.slice(0,5).map(p=>p.h[column]));
      need(eq(c.parameters,parameters),"all sixteen exact observed ports");
      const w=c.witness;
      need(Array.isArray(w.v)&&w.v.length===6&&w.v.every(x=>nat(x)&&x<19)&&
        Array.isArray(w.k)&&w.k.length===5&&w.k.every(x=>nat(x)&&x<2)&&
        Array.isArray(w.n)&&w.n.length===5&&w.n.every(x=>nat(x)&&x<19)&&
        Array.isArray(w.j)&&w.j.length===5&&w.j.every(x=>nat(x)&&x<2),"all twenty-one cached bounds");
      need(Array.isArray(c.old_support_case_ids)&&c.old_support_case_ids.length>0,"recorded old parameter IDs");
      for(const savedId of c.old_support_case_ids){
        need(nat(savedId)&&savedId<old.support_checks.length,"old parameter ID domain");
        need(eq(old.support_checks[savedId].parameters,parameters),"old parameter provenance only");
      }
      const flat=[];
      for(let i=0;i<5;i++)flat.push(w.v[i],w.k[i]);
      flat.push(w.v[5]);
      for(let i=0;i<5;i++)flat.push(w.n[i],w.j[i]);
      need(flat.length===21,"exact Linked witness binder order");
      linkedWitnesses.push(flat);
      linkedProvenance.push({offset,column,original_cycle_offset:originalOffset,case_id:id,
        retained_edge:[sourceId,targetId],parameters:parameters.slice(),
        witness:{v:w.v.slice(),k:w.k.slice(),n:w.n.slice(),j:w.j.slice()},
        flattened_binder_order:flat.slice(),old_parameter_case_ids:c.old_support_case_ids.slice(),
        cached_positive_exhausted_all_branches:c.exhausted_all_branches,
        method:"EXACT_QUERY11_CACHED_WITNESS_LOOKUP_NO_CHECKER"});
    }
  }
  need(linkedWitnesses.length===18,"eighteen exact linked literal witnesses");
  need(actual[0].x!==U[0],"phase-zero recurrent nonreference offset");
  const replacements={
    "@@RESULT_SHA@@":PINS[7][1],
    "@@ROWS@@":leanRows.map(row=>"⟨"+row.join(",")+"⟩").join(",\n   "),
    "@@LOWS@@":actual.map(a=>a.b).join(","),
    "@@LINKED_WITNESSES@@":linkedWitnesses.map(w=>"["+w.join(",")+"]").join(",\n   ")
  };
  let source=template;
  for(const [key,value] of Object.entries(replacements)){
    need(source.includes(key),"template token "+key);
    source=source.split(key).join(value);
  }
  need(!source.includes("@@")&&!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source),"complete filled proof source");
  const endpointNames=["literal_certificate","infinite_certificate","infinite_recorded_inlets","cycle_periodic","recurrent_nonreference","recurrent_relaxation_witness"];
  const namespace="UniformSixRelaxationProbe.LinkedSixProductCycle";
  const audit="import P196."+namespace+"\n"+endpointNames.map(e=>"#print axioms "+namespace+"."+e+"\n").join("");
  return {source,audit,lookup:{
    schema:"p196-linked-six-literal-exact-lookup.v1",
    status:"EXACT_RETURNED_DATA_LOOKUPS_PENDING_LEAN",
    inputs:PINS,template:hashUtf8(template),source:hashUtf8(source),audit:hashUtf8(audit),
    period:N,rotation,nonreference_offset:0,
    original_returned_fields:fields.slice(),original_returned_rows:rawRows.map(x=>x.slice()),rotated_rows:rows,
    boundary_lookups:boundaryLookups,linked_witnesses:linkedProvenance,
    full_tenth_certificate_retained:true,full_linked_body_and_both_gaps:true,
    linked_inner_highs:"(v_i+h_i)/10",target_inlet_high_free:true,
    witnesses_shared_within_each_window_only:true,
    old_support_witness_values_read:false,old_parameter_records_read:true,
    new_query:false,SCC:false,complete_checker_called:false,verifyWitness_called:false,
    existential_search:false,compiler:false,old_proof_replay:false,
    hidden_period_assumed:false,physical_realization:false,P196_decided:false
  }};
}
