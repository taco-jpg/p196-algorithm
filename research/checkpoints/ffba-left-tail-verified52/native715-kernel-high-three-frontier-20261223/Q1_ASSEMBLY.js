async function assembleQ1(tools,store,load,H,J,U,put){
 const current=load("Root18:q1Current"),plan=load("Root18:q1Plan");
 if(current.completed!==7777||current.total!==7777||plan.inputs.length!==7777)throw Error("Incomplete authority");
 let state=load("R14:q1Assembly")||{completed:0,queries:[],components:[]};
 if(state.queries.length!==state.completed)throw Error("Assembly cursor");
 const remaining=current.chunks.filter(d=>d.query_start>=state.completed);
 for(let k=0;k<remaining.length;k+=2){
  const batch=remaining.slice(k,k+2);
  const results=await Promise.allSettled(batch.map(async d=>{
   let t=d.query_start===0?load("R14:q1Chunk1ReadText"):null;
   if(typeof t!=="string")t=U(await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:d.git_blob})).content;
   if(typeof t!=="string")throw Error("No literal chunk "+d.key);
   const id=H.id(t);if(id.bytes!==d.bytes||id.sha256!==d.sha256||id.git_blob!==d.git_blob)throw Error("Chunk identity "+d.key);
   const o=JSON.parse(t);
   for(const name of ["epoch","query_start","query_end","node_start","node_end"])if(o[name]!==d[name])throw Error("Chunk field "+name);
   if(o.queries.length!==d.query_end-d.query_start||o.nodes.length!==d.node_end-d.node_start)throw Error("Chunk coverage");
   for(let i=0;i<o.queries.length;i++){
    const q=o.queries[i],expected=d.query_start+i;
    if(q.index!==expected||q.epoch!==d.epoch||J(q.Q3)!==J(plan.inputs[expected]))throw Error("Query binding "+expected);
    if(!Array.isArray(q.kept_endpoints)||!Array.isArray(q.kept_words)||q.raw_count<q.unique_count||q.unique_count<q.kept_endpoints.length)throw Error("Query shape");
    for(const [w,r,s] of q.kept_endpoints)if(w.length!==10||w.some(x=>!Number.isInteger(x)||x<0||x>18)||![0,1].includes(r)||![0,1].includes(s))throw Error("Endpoint shape");
    const a=[...new Set(q.kept_endpoints.map(row=>JSON.stringify(row[0])))].sort(),b=[...new Set(q.kept_words.map(w=>JSON.stringify(w)))].sort();
    if(JSON.stringify(a)!==JSON.stringify(b)||b.length!==q.kept_words.length)throw Error("Endpoint word projection");
   }
   return{d,queries:o.queries,id};
  }));
  const errors=results.filter(x=>x.status==="rejected");if(errors.length)throw Error(errors.map(x=>String(x.reason)).join("; "));
  for(const result of results){const {d,queries,id}=result.value;if(d.query_start!==state.completed)throw Error("Assembly gap");state.queries.push(...queries);state.completed=d.query_end;state.components.push({...id,query_start:d.query_start,query_end:d.query_end,epoch:d.epoch});}
  store("R14:q1Assembly",state);
  notify({Q1_saved_queries_assembled:state.completed,total:7777,inverse_calls:0});
 }
 if(state.completed!==7777)throw Error("Incomplete assembly");
 const unique=[...new Map(state.queries.flatMap(q=>q.kept_words.map(w=>[JSON.stringify(w),w]))).values()];
 const stats={inputs:7777,nonempty_inputs:state.queries.filter(q=>q.kept_endpoints.length).length,endpoint_occurrences:state.queries.reduce((s,q)=>s+q.kept_endpoints.length,0),word_occurrences:state.queries.reduce((s,q)=>s+q.kept_words.length,0),unique_Q1:unique.length,raw_endpoint_occurrences:state.queries.reduce((s,q)=>s+q.raw_count,0),unique_endpoint_occurrences:state.queries.reduce((s,q)=>s+q.unique_count,0)};
 const out={schema:"p196-q1-complete-saved-row-census/v1",status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",current:load("Root18:q1CurrentBlob"),plan:load("Root18:q1PlanBlob"),assembly_program:load("R14:q1AssemblyProgramBlob"),chunks:state.components,epoch_bases:current.epoch_bases,stats,queries:state.queries,unique_Q1:unique,assembly_inverse_calls:0,assembly_checker_calls:0,scope:"Saved endpoint rows and exact same-word projection. Finite census completeness is not yet a Lean theorem; physical realization and P196 remain unresolved."};
 await put("Root18:q1Complete",out,false,tools,store,load,H,J,U);
 return{stats,blob:load("Root18:q1CompleteBlob")};
}