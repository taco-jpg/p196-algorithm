function extractActualElevenSixteenLiteral(rawResult, expectedResultSHA, rawBase, rawSavedSix, rawPrior, rawSeventh, rawEighth, template, hashUtf8) {
  "use strict";
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const nat=n=>Number.isSafeInteger(n)&&n>=0;
  need(expectedResultSHA==="203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6","exact immutable ninth result SHA required");
  need(hashUtf8(rawResult).sha256===expectedResultSHA&&hashUtf8(rawResult).bytes===532624,"exact actual ninth result bytes");
  need(hashUtf8(rawBase).sha256==="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","exact saved159 bytes");
  need(hashUtf8(rawSavedSix).sha256==="ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","exact old support bytes");
  need(hashUtf8(template).sha256==="f81c3e08c748cedbe810a555730d2111e768ec4f26078c31228e06b91908e361","exact reviewed template bytes");
  need(hashUtf8(rawPrior).sha256==="bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647","exact sixth result support provenance");
  need(hashUtf8(rawSeventh).sha256==="d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1","exact seventh result provenance");
  need(hashUtf8(rawEighth).sha256==="dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920","exact eighth result provenance");
  const prior=JSON.parse(rawPrior),seventh=JSON.parse(rawSeventh),eighth=JSON.parse(rawEighth);
  const r=JSON.parse(rawResult),base=JSON.parse(rawBase),old=JSON.parse(rawSavedSix),U=[2,4,8,16,14,10];
  need(r.schema==="p196-saved-eighth-eleven-sixteen-filter-v1"&&r.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","actual complete ninth result only");
  need(r.execution.invocations===1&&r.execution.new_products===0&&r.execution.new_graph_filters===1&&r.execution.new_scc_analyses===1&&
    r.execution.old_support_searches===0&&r.execution.old_queries_repeated===0&&
    r.execution.old_gap_filter_repeated===0&&r.execution.compiler_or_checker_calls===0,"actual execution count");
  need(eq(r.inputs,[["172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",9570],["642a5de5fa93045b2b7ec841391702f179562c58","ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",1412837],["2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647",679615],["e995dff877f8c4c6074ba3030758bfd49302cbe0","d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1",384813],["749a6f1783e562b0767369e6525e1386cc59146a","dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920",480699]]),"exact five immutable query inputs");
  need(seventh.schema==="p196-saved-sixth-triple-zero-product-v1"&&
    seventh.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","exact seventh schema");
  need(eighth.schema==="p196-saved-seventh-eleven-ninth-product-v1"&&
    eighth.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","exact eighth schema");
  need(eq(eighth.graph.node_fields,["seventh_parent_id","ninth_prefix_code"])&&
    eq(eighth.graph.parent_graph,seventh.graph),"exact retained seventh graph");
  need(eq(r.graph.node_fields,["eighth_parent_id"])&&
    eq(r.graph.parent_graph,eighth.graph)&&r.graph.all_parent_ids_preserved===true&&
    r.graph.identity_parent_embedding===true,"exact identity-preserving eighth graph");
  need(r.analysis.rank===null&&r.analysis.cycle!==null,"rank/no-literal branch; no replacement search");
  const cy=r.analysis.cycle,N=cy.length;
  need(nat(N)&&N===12,"exact returned period12; no replacement cycle");
  const fields=cy.row_fields,rawRows=cy.rows;
  need(eq(fields,["product_id","eighth_parent_id","seventh_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","ninth_prefix_code"])&&rawRows.length===N&&rawRows.every(x=>x.length===fields.length),"exact ninth returned row schema");
  const rr=rawRows.map(row=>Object.fromEntries(fields.map((k,j)=>[k,row[j]])));
  const rotation=rr.findIndex(row=>row.p===0);need(rotation>=0,"recorded phase-zero row");
  const rows=rr.slice(rotation).concat(rr.slice(0,rotation)),dense=rows.map(x=>x.dense_base_id);
  need(dense.every(x=>nat(x)&&x<159),"base indices");
  const actual=dense.map(x=>base.rows[x]);
  function lookupRow(table,index,label){
    need(Array.isArray(table)&&nat(index)&&index<table.length,label+" index");
    const value=table[index];need(Array.isArray(value),label+" row");return value;
  }
  function actualBaseAt(productId){
    const filtered=lookupRow(r.graph.nodes,productId,"ninth node");
    need(filtered.length===1&&nat(filtered[0])&&filtered[0]===productId,"identity eighth-parent coordinates");
    const node=lookupRow(eighth.graph.nodes,filtered[0],"eighth node");
    need(node.length===2&&nat(node[0])&&nat(node[1]),"eighth product coordinates");
    const seventhNode=lookupRow(seventh.graph.nodes,node[0],"seventh node");
    const sixthNode=lookupRow(prior.graph.nodes,seventhNode[0],"sixth node");
    const fifth=lookupRow(prior.graph.parent_node_payloads,sixthNode[0],"fifth node");
    const middle=lookupRow(prior.graph.middle_node_payloads,fifth[0],"middle node");
    const ancestor=lookupRow(prior.graph.ancestor_node_payloads,middle[0],"ancestor node");
    need(nat(ancestor[0])&&ancestor[0]<old.graph.five_row_nodes.length,"saved five-row index");
    const history=old.graph.five_row_nodes[ancestor[0]];
    need(history&&Array.isArray(history.path)&&history.path.length===5,"saved five-row path");
    return {dense:history.path[4],eighth_parent_id:filtered[0],seventh_parent_id:node[0],ninth_prefix_code:node[1]};
  }
  need(cy.all_parent_edges===true&&cy.all_five_row_wraps===true&&cy.all_sixteen_mask_wraps===true&&
    cy.all_old_masks_retained_by_parent_edges===true,"recorded complete inherited/new wraps");
  for(let j=0;j<N;j++){
    const x=rows[j],a=actual[j],next=rows[(j+1)%N],bound=actualBaseAt(x.product_id);
    need(bound.dense===dense[j]&&bound.eighth_parent_id===x.eighth_parent_id&&bound.seventh_parent_id===x.seventh_parent_id&&
      bound.ninth_prefix_code===x.ninth_prefix_code,"returned row exact parent/history binding");
    need(x.p===j%6&&["p","w","z","x","b"].every(k=>x[k]===a[k]),"exact returned/base label");
    need(x.low_z===ports(a).l[1]&&x.low_x===ports(a).l[2],"exact actual derived low ports");
    need(base.original_ids[dense[j]]===x.original_base_id,"original ID");
    need(base.adjacency[dense[j]].includes(dense[(j+1)%N]),"saved closing edge");
    need(r.graph.adjacency[x.product_id].includes(next.product_id),"actual retained ninth edge");
    need(eighth.graph.adjacency[x.eighth_parent_id].includes(next.eighth_parent_id),"actual retained eighth edge");
    need(seventh.graph.adjacency[x.seventh_parent_id].includes(next.seventh_parent_id),"actual retained seventh edge");
  }
  function ports(a){
    const lz=Math.floor((a.w+a.b)/10),lx=Math.floor((a.z+lz)/10);
    const hx=Math.floor((a.x+Math.floor(U[a.p]/10))/10),hz=Math.floor((a.z+hx)/10),hw=Math.floor((a.w+hz)/10);
    return {a:[a.w,a.z,a.x],l:[a.b,lz,lx],h:[hw,hz,hx]};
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
  const cases=new Map();
  for(const c of prior.gap_filter.cases){
    const key=c.parameters.join(",");
    need(!cases.has(key),"unique returned gap case");
    cases.set(key,c);
  }
  const witnesses=[],witnessProvenance=[];
  for(let j=0;j<N;j+=2)for(let column=0;column<3;column++){
    const ps=Array.from({length:6},(_,i)=>ports(actual[(j+i)%N]));
    const parameters=ps.map(p=>p.a[column]).concat(ps.slice(0,5).map(p=>p.l[column]),ps.slice(0,5).map(p=>p.h[column]));
    const c=cases.get(parameters.join(","));
    need(c&&c.status==="SUPPORTED"&&c.complete===true,"complete returned SAME-witness support");
    need(["SAVED_WITNESS","ALTERNATIVE_WITNESS"].includes(c.method),"explicit returned support method");
    const w=c.witness;
    need(Array.isArray(w)&&w.length===10&&w.every((x,i)=>nat(x)&&x<(i%2?2:19)),"ten bounded values");
    need(nat(c.saved_case_index)&&c.saved_case_index<old.support_checks.length,"original saved case index");
    need(eq(old.support_checks[c.saved_case_index].parameters,parameters),"exact original parameter binding");
    witnesses.push(w.slice());
    witnessProvenance.push({offset:j,column,saved_case_index:c.saved_case_index,method:c.method,parameters,witness:w.slice()});
  }
  const q=actual.findIndex((a,j)=>a.x!==U[j%6]);need(q>=0,"actual nonreference offset");
  const replacements={
    "@@RESULT_SHA@@":expectedResultSHA,
    "@@N@@":String(N),"@@Q@@":String(q),
    "@@ROWS@@":leanRows.map(row=>"⟨"+row.join(",")+"⟩").join(",\n   "),
    "@@LOWS@@":actual.map(a=>a.b).join(","),
    "@@WITNESSES@@":witnesses.map(w=>"["+w.join(",")+"]").join(",\n   ")
  };
  let source=template;
  for(const [key,value] of Object.entries(replacements)){need(source.includes(key),"template token "+key);source=source.split(key).join(value);}
  need(!source.includes("@@")&&!/\b(?:sorry|admit|native_decide|axiom)\b/.test(source),"complete proof source without placeholders");
  const endpoints=["literal_certificate","infinite_certificate","infinite_recorded_inlets","cycle_periodic","recurrent_nonreference","recurrent_relaxation_witness"];
  const audit="import P196.UniformSixRelaxationProbe.ElevenSixteenProductCycle\n"+endpoints.map(e=>"#print axioms UniformSixRelaxationProbe.ElevenSixteenProductCycle."+e+"\n").join("");
  const lookup={status:"EXACT_RETURNED_DATA_LOOKUPS_PENDING_LEAN",actual_result_sha256:expectedResultSHA,
    template:hashUtf8(template),source:hashUtf8(source),audit:hashUtf8(audit),period:N,rotation,
    original_returned_fields:fields.slice(),original_returned_rows:rawRows.map(x=>x.slice()),rotated_rows:rows,
    nonreference_offset:q,boundary_lookups:boundaryLookups,gap_witnesses:witnessProvenance,
    all_old_conditions_retained:true,triple_zero_mask_retained:true,eleven_mask_retained:true,ninth_mask_retained:true,
    full_accepted_eighth_certificate_retained:true,sixteen_mask_added:true,sixteen_source_inlets:[0,1,2,3,4],sixteen_target_inlet_unrestricted:true,
    ninth_source_inlets:[6,7],ninth_target_inlet_unrestricted:true,six_target_inlet_unrestricted:true,
    support_parent_sha256:hashUtf8(rawPrior).sha256,seventh_parent_sha256:hashUtf8(rawSeventh).sha256,
    eighth_parent_sha256:hashUtf8(rawEighth).sha256,original_eighth_parent_ids:rows.map(x=>x.eighth_parent_id),
    terminal_extension_added:true,new_query:false,support_search:false,
    old_proof_replay:false,lean_verified:false,physical_realization:false,P196_decided:false};
  return {source,audit,lookup};
}
