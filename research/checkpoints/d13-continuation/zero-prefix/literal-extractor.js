function extractActualTripleZeroLiteral(rawResult, expectedResultSHA, rawBase, rawSavedSix, rawPrior, template, hashUtf8) {
  "use strict";
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const nat=n=>Number.isSafeInteger(n)&&n>=0;
  need(/^[0-9a-f]{64}$/.test(expectedResultSHA),"immutable actual result SHA required");
  need(hashUtf8(rawResult).sha256===expectedResultSHA,"exact actual result bytes");
  need(hashUtf8(rawBase).sha256==="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","exact saved159 bytes");
  need(hashUtf8(rawSavedSix).sha256==="ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","exact old support bytes");
  need(hashUtf8(template).sha256==="076d3a6e67048ea40af05158601f164bbe0199ce218457807f3b42a96e4f9791","exact reviewed template bytes");
  need(hashUtf8(rawPrior).sha256==="bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647","exact sixth result support provenance");
  const prior=JSON.parse(rawPrior);
  const r=JSON.parse(rawResult),base=JSON.parse(rawBase),old=JSON.parse(rawSavedSix),U=[2,4,8,16,14,10];
  need(r.schema==="p196-saved-sixth-triple-zero-product-v1"&&r.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","actual complete binary result only");
  need(r.execution.invocations===1&&r.execution.old_support_searches===0&&r.execution.old_queries_repeated===0,"actual execution count");
  need(r.analysis.rank===null&&r.analysis.cycle!==null,"rank/no-literal branch; no replacement search");
  const cy=r.analysis.cycle,N=cy.length;
  need(nat(N)&&N>0&&N%6===0,"positive six-divisible actual period");
  const fields=cy.row_fields,rawRows=cy.rows;
  need(new Set(fields).size===fields.length&&rawRows.length===N&&rawRows.every(x=>x.length===fields.length),"returned row schema");
  const rr=rawRows.map(row=>Object.fromEntries(fields.map((k,j)=>[k,row[j]])));
  const rotation=rr.findIndex(row=>row.p===0);need(rotation>=0,"recorded phase-zero row");
  const rows=rr.slice(rotation).concat(rr.slice(0,rotation)),dense=rows.map(x=>x.dense_base_id);
  need(dense.every(x=>nat(x)&&x<159),"base indices");
  const actual=dense.map(x=>base.rows[x]);
  for(let j=0;j<N;j++){
    const x=rows[j],a=actual[j],next=rows[(j+1)%N];
    need(x.p===j%6&&["p","w","z","x","b"].every(k=>x[k]===a[k]),"exact returned/base label");
    need(base.original_ids[dense[j]]===x.original_base_id,"original ID");
    need(base.adjacency[dense[j]].includes(dense[(j+1)%N]),"saved closing edge");
    need(r.graph.adjacency[x.product_id].includes(next.product_id),"actual retained product edge");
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
  const audit="import P196.UniformSixRelaxationProbe.TripleZeroProductCycle\n"+endpoints.map(e=>"#print axioms UniformSixRelaxationProbe.TripleZeroProductCycle."+e+"\n").join("");
  const lookup={status:"EXACT_RETURNED_DATA_LOOKUPS_PENDING_LEAN",actual_result_sha256:expectedResultSHA,
    template:hashUtf8(template),source:hashUtf8(source),audit:hashUtf8(audit),period:N,rotation,
    original_returned_fields:fields.slice(),original_returned_rows:rawRows.map(x=>x.slice()),rotated_rows:rows,
    nonreference_offset:q,boundary_lookups:boundaryLookups,gap_witnesses:witnessProvenance,
    all_old_conditions_retained:true,triple_zero_mask_added:true,support_parent_sha256:hashUtf8(rawPrior).sha256,terminal_extension_added:false,new_query:false,support_search:false,
    old_proof_replay:false,lean_verified:false,physical_realization:false,P196_decided:false};
  return {source,audit,lookup};
}
