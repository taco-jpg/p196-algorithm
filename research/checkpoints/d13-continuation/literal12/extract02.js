function extractTwoEightWordsLiteral(raws, rawResult, resultPin, template, hashUtf8) {
  "use strict";
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const nat=n=>Number.isSafeInteger(n)&&n>=0;
  const PINS=[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699],["9aa2d749216a53908b3b2e452b7b8ebae33adde0","203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6",532624],["2f4cc704c7c9cc81e29abc9b5843a05d8aaf7c63","7c0cef96e4e99f37129e5cea39028bc174af3f96b2ba932a27a9ef511cb346aa",619729],["516770f523e3cbcaf18b43a600824b3c0092077f","74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8",1356314]];
  const PROGRAM={"blob":"463134456940993e94dfd262d4617411a573c357","sha256":"3efba5bfcb9f5fa2843a5640e7f1c14117f5a100fb987ec7c7bfd9e072ded4ae","bytes":47693};
  need(Array.isArray(raws)&&raws.length===PINS.length,"eight exact immutable ancestors");
  raws.forEach((raw,i)=>{const h=hashUtf8(raw);need(h.sha256===PINS[i][1]&&h.bytes===PINS[i][2],"ancestor identity "+i);});
  const th=hashUtf8(template);
  need(th.sha256==="5bb3dcbf84abb142010e20cfd8196ee7bafcbda2c1380b8e598c456eaa23ed7b"&&th.bytes===19573,"exact frozen TwoEightWords template");
  need(resultPin&&resultPin.schema==="p196-query12-actual-result-binding.v1"&&
    resultPin.status==="ACTUAL_SINGLE_QUERY_RETURNED"&&resultPin.query_invocations===1&&
    resultPin.query_guard_status==="RETURNED"&&eq(resultPin.program,PROGRAM),
    "root-bound actual single query result; no draft or surrogate");
  need(typeof resultPin.blob==="string"&&/^[0-9a-f]{40}$/.test(resultPin.blob)&&
    typeof resultPin.sha256==="string"&&/^[0-9a-f]{64}$/.test(resultPin.sha256)&&
    nat(resultPin.bytes)&&resultPin.bytes<=16777216&&
    typeof resultPin.returned_checkpoint==="string"&&/^[0-9a-f]{40}$/.test(resultPin.returned_checkpoint),
    "actual immutable result and returned checkpoint");
  const rh=hashUtf8(rawResult);
  need(rh.sha256===resultPin.sha256&&rh.bytes===resultPin.bytes,"exact future returned result bytes");
  const [base,old,sixth,seventh,eighth,ninth,tenth,prior]=raws.map(JSON.parse);
  const r=JSON.parse(rawResult),U=[2,4,8,16,14,10];
  need(r.schema==="p196-saved-eleventh-two-eight-words-product-v1"&&
    r.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","complete actual query12 result");
  need(eq(r.ancestor_inputs,PINS.slice(0,6)),"exact original six ancestor identities");
  for(const [key,i] of [["tenth_input",6],["parent_input",7]]){
    need(r[key].blob===PINS[i][0]&&r[key].sha256===PINS[i][1]&&r[key].bytes===PINS[i][2],
      "exact ancestor binding "+key);
  }
  need(r.execution.invocations===1&&r.execution.new_retained_prefix_products===1&&
    r.execution.new_SCC_analyses===1&&r.execution.new_support_searches===0&&
    r.execution.old_support_searches===0&&r.execution.old_queries_repeated===0&&
    r.execution.old_filters_repeated===0&&r.execution.compiler_or_checker_calls===0,
    "actual one-shot product status");
  need(r.parent_nodes===2946&&r.parent_arrows===4724&&
    nat(r.product_nodes)&&r.product_nodes>=2946&&r.product_nodes<=23568&&
    nat(r.remaining_product_transitions)&&r.remaining_product_transitions<=37792,
    "reviewed fixed parent and result bounds");
  need(eq(r.monitor_source,{blob:"3b5c3881e7c6ce32f1a833591965e7a45d51d8d1",
    sha256:"227cce7442a444e514877e027e4eaaefc776e6c8ee4ceecf3320a4588496b545",bytes:3629}),
    "exact fourteen-state component identity; component is never invoked here");
  need(eq(r.graph.node_fields,["eleventh_parent_id","eight_word_prefix_code"])&&
    r.graph.all_parent_ids_preserved===true&&eq(r.graph.parent_graph,prior.graph)&&
    r.graph.nodes.length===r.product_nodes&&r.graph.adjacency.length===r.product_nodes,
    "exact preserved eleventh graph");
  need(eq(prior.graph.node_fields,["tenth_parent_id"])&&
    prior.graph.identity_parent_embedding===true&&eq(prior.graph.parent_graph,tenth.graph),
    "exact identity-preserving eleventh ancestor");
  need(eq(tenth.graph.node_fields,["ninth_parent_id","high_tail_prefix_code"])&&
    eq(tenth.graph.parent_graph,ninth.graph),"exact tenth ancestor");
  need(eq(ninth.graph.node_fields,["eighth_parent_id"])&&eq(ninth.graph.parent_graph,eighth.graph),"exact ninth ancestor");
  need(eq(eighth.graph.node_fields,["seventh_parent_id","ninth_prefix_code"])&&
    eq(eighth.graph.parent_graph,seventh.graph),"exact eighth ancestor");
  need(eq(seventh.graph.parent_graph,sixth.graph),"exact seventh ancestor");
  need(r.analysis.rank===null&&r.analysis.cycle!==null,
    "NO_CYCLE_RANK_BRANCH_REQUIRES_SEPARATE_CERTIFICATE; no fallback");
  const cy=r.analysis.cycle,fields=cy.row_fields,rawRows=cy.rows,N=cy.length;
  need(nat(N)&&N>0&&N%6===0&&N<=r.product_nodes&&Array.isArray(rawRows)&&rawRows.length===N,
    "returned cycle has positive period divisible by six");
  need(eq(fields,["product_id","eleventh_parent_id","tenth_parent_id","ninth_parent_id",
    "dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x",
    "high_w","high_z","high_x","high_tail_prefix_code","eight_word_prefix_code"]),
    "exact query12 row schema");
  need(rawRows.every(row=>Array.isArray(row)&&row.length===fields.length&&row.every(nat)),"integer literal rows");
  const originalRows=rawRows.map(row=>Object.fromEntries(fields.map((k,j)=>[k,row[j]])));
  const rotation=originalRows.findIndex(row=>row.p===0);
  need(rotation>=0,"one recorded phase-zero rotation");
  const rows=originalRows.slice(rotation).concat(originalRows.slice(0,rotation));
  const dense=rows.map(x=>x.dense_base_id);
  const actual=dense.map(i=>{need(nat(i)&&i<base.rows.length,"base row ID");return base.rows[i];});
  function rowAt(table,index,label){
    need(Array.isArray(table)&&nat(index)&&index<table.length,label+" index");
    const value=table[index];need(Array.isArray(value),label+" row");return value;
  }
  function historyAt(id){
    const product=rowAt(r.graph.nodes,id,"query12");
    need(product.length===2&&nat(product[0])&&product[0]<2946&&
      nat(product[1])&&product[1]<2744,"exact bounded product payload");
    const linked=rowAt(prior.graph.nodes,product[0],"eleventh");
    need(linked.length===1&&linked[0]===product[0],"identity tenth projection");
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
    return {path:h.path,eleventh_parent_id:product[0],tenth_parent_id:linked[0],
      ninth_parent_id:ten[0],high_tail_prefix_code:ten[1],eight_word_prefix_code:product[1]};
  }
  function ports(a){
    const lz=Math.floor((a.w+a.b)/10),lx=Math.floor((a.z+lz)/10);
    const hx=Math.floor((a.x+Math.floor(U[a.p]/10))/10),hz=Math.floor((a.z+hx)/10),hw=Math.floor((a.w+hz)/10);
    return {a:[a.w,a.z,a.x],l:[a.b,lz,lx],h:[hw,hz,hx]};
  }
  need(cy.all_parent_edges===true&&cy.all_five_row_wraps===true&&
    cy.all_new_eight_word_wraps===true&&cy.all_monitor_seams===true&&
    cy.all_old_masks_retained_by_parent_edges===true&&
    cy.all_linked_witnesses_are_saved_lookups===true&&eq(cy.linked_case_source,r.parent_input),
    "recorded full wrap controls");
  for(let i=0;i<N;i++){
    const x=rows[i],a=actual[i],next=rows[(i+1)%N],h=historyAt(x.product_id),p=ports(a);
    need(x.p===i%6&&["p","w","z","x","b"].every(k=>x[k]===a[k]),"exact returned phase and row");
    need(base.original_ids[dense[i]]===x.original_base_id&&
      x.original_base_id===a.p*13718+(((a.w*19+a.z)*19+a.x)*2+a.b),"original mixed-radix code");
    need(["eleventh_parent_id","tenth_parent_id","ninth_parent_id",
      "high_tail_prefix_code","eight_word_prefix_code"].every(k=>h[k]===x[k]),"exact saved contexts");
    need(h.path.every((v,j)=>v===dense[(i+N-4+j)%N]),"five-row cyclic history");
    need(x.low_z===p.l[1]&&x.low_x===p.l[2]&&
      x.high_w===p.h[0]&&x.high_z===p.h[1]&&x.high_x===p.h[2],"actual derived low/high ports");
    need(base.adjacency[dense[i]].includes(dense[(i+1)%N]),"original closing edge");
    need(r.graph.adjacency[x.product_id].includes(next.product_id)&&
      prior.graph.adjacency[x.eleventh_parent_id].includes(next.eleventh_parent_id)&&
      tenth.graph.adjacency[x.tenth_parent_id].includes(next.tenth_parent_id),"returned closing edge ancestry");
  }
  const edgeDecisionMap=new Map();
  for(const d of prior.graph.edge_decisions){
    const key=d[0]+","+d[1];need(!edgeDecisionMap.has(key),"unique recorded eleventh edge key");
    edgeDecisionMap.set(key,d);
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
  need(Array.isArray(cy.linked_window_cases)&&cy.linked_window_cases.length===N/2,"all recorded even-start case rows");
  for(let offset=0;offset<N;offset+=2){
    const originalOffset=(offset+rotation)%N;
    const windowRows=cy.linked_window_cases.filter(x=>x.start_offset===originalOffset);
    need(windowRows.length===1&&Array.isArray(windowRows[0].case_ids)&&windowRows[0].case_ids.length===3,"exact cached three-column case IDs");
    const ids=windowRows[0].case_ids;
    const sourceId=rows[(offset+4)%N].eleventh_parent_id,targetId=rows[(offset+5)%N].eleventh_parent_id;
    const decisions=(edgeDecisionMap.has(sourceId+','+targetId)?[edgeDecisionMap.get(sourceId+','+targetId)]:[]);
    need(decisions.length===1&&decisions[0].length===6&&decisions[0][2]===0&&eq(decisions[0].slice(3),ids),"exact retained six-window edge decision");
    for(let column=0;column<3;column++){
      const id=ids[column];need(nat(id)&&id<prior.linked_cases.length,"cached Linked case ID");
      const c=prior.linked_cases[id];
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
  need(linkedWitnesses.length===3*N/2,"all exact linked literal witnesses");

  const nonreferenceOffset=actual.findIndex(a=>a.x!==U[a.p]);
  need(nonreferenceOffset>=0,"a returned recurrent nonreference row");
  const afterCodes=rows.map(x=>x.eight_word_prefix_code);
  const beforeCodes=rows.map((_,i)=>afterCodes[(i+N-1)%N]);
  const replacements={
    "@@RESULT_SHA@@":resultPin.sha256,
    "@@PERIOD@@":String(N),
    "@@ROWS@@":leanRows.map(row=>"⟨"+row.join(",")+"⟩").join(",\n   "),
    "@@LOWS@@":actual.map(a=>a.b).join(","),
    "@@LINKED_WITNESSES@@":linkedWitnesses.map(w=>"["+w.join(",")+"]").join(",\n   "),
    "@@ORIGINAL_IDS@@":rows.map(x=>x.original_base_id).join(","),
    "@@PRODUCT_IDS@@":rows.map(x=>x.product_id).join(","),
    "@@PARENT_IDS@@":rows.map(x=>x.eleventh_parent_id).join(","),
    "@@AFTER_CODES@@":afterCodes.join(","),
    "@@BEFORE_STATES@@":beforeCodes.map(q=>"⟨"+q+",by decide⟩").join(","),
    "@@NONREFERENCE_OFFSET@@":String(nonreferenceOffset)
  };
  let source=template;
  for(const [key,value] of Object.entries(replacements)){
    need(source.includes(key),"template token "+key);
    source=source.split(key).join(value);
  }
  need(!source.includes("@@")&&!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source),"complete filled proof source");
  const namespace="UniformSixRelaxationProbe.TwoEightWordsProductCycle";
  const endpointNames=["packed_path_excludes_word","literal_certificate","infinite_certificate",
    "infinite_recorded_inlets","infinite_row_bindings","infinite_monitor_steps",
    "cycle_periodic","recurrent_nonreference","recurrent_relaxation_witness"];
  const audit="import P196."+namespace+"\n"+
    endpointNames.map(e=>"#print axioms "+namespace+"."+e+"\n").join("");
  const sh=hashUtf8(source),ah=hashUtf8(audit);
  need(sh.bytes<=8388608,"bounded literal source artifact");
  const lookup={
    schema:"p196-two-eight-words-literal-exact-lookup.v1",
    status:"EXACT_RETURNED_DATA_LOOKUPS_PENDING_LEAN",
    ancestors:PINS,result_binding:resultPin,template:th,source:sh,audit:ah,
    period:N,rotation,nonreference_offset:nonreferenceOffset,
    original_returned_fields:fields.slice(),original_returned_rows:rawRows.map(x=>x.slice()),
    rotated_rows:rows,boundary_lookups:boundaryLookups,linked_witnesses:linkedProvenance,
    monitor_after_codes:afterCodes,monitor_before_codes:beforeCodes,
    monitor_alignment:"before row i equals saved after code of row (i-1 modulo period)",
    old_certificate:"LinkedSixProductCycle.Certificate retained verbatim as a conjunct",
    new_monitor:"Exact imported Concrete14 packedDelta and packedMonitorOK; kernel finite checks await Lean",
    new_words:"All Fin3 columns, even starts; false LowTwo only inlet2=0; true all inlets free; target7 inlet free",
    original_IDs_and_phase_preserved:true,product_and_parent_IDs_preserved_as_data:true,
    hidden_witnesses_shared_within_each_window_only:true,
    old_support_witness_values_read:false,old_parameter_records_read:true,
    new_query:false,SCC:false,complete_checker_called:false,verifyWitness_called:false,
    monitor_function_called:false,monitor_factory_called:false,
    existential_search:false,compiler:false,old_proof_replay:false,
    query_counts_or_full_product_membership_certified:false,reset_assumed_for_recurrent_cycle:false,
    hidden_period_assumed:false,physical_realization:false,P196_decided:false
  };
  need(hashUtf8(JSON.stringify(lookup)).bytes<=16777216,"bounded lookup artifact");
  return {source,audit,lookup};
}
