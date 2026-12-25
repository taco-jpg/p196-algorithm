function sha256Utf8(s){const K=[1116352408,1899447441,3049323471,3921009573,961987163,1508970993,2453635748,2870763221,3624381080,310598401,607225278,1426881987,1925078388,2162078206,2614888103,3248222580,3835390401,4022224774,264347078,604807628,770255983,1249150122,1555081692,1996064986,2554220882,2821834349,2952996808,3210313671,3336571891,3584528711,113926993,338241895,666307205,773529912,1294757372,1396182291,1695183700,1986661051,2177026350,2456956037,2730485921,2820302411,3259730800,3345764771,3516065817,3600352804,4094571909,275423344,430227734,506948616,659060556,883997877,958139571,1322822218,1537002063,1747873779,1955562222,2024104815,2227730452,2361852424,2428436474,2756734187,3204031479,3329325298],H=[1779033703,3144134277,1013904242,2773480762,1359893119,2600822924,528734635,1541459225],raw=unescape(encodeURIComponent(s)),n=raw.length,total=Math.ceil((n+9)/64)*64,b=new Uint8Array(total);for(let i=0;i<n;i++)b[i]=raw.charCodeAt(i);b[n]=128;let bits=n*8;for(let i=0;i<8;i++){b[total-1-i]=bits%256;bits=Math.floor(bits/256);}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Uint32Array(64);for(let off=0;off<total;off+=64){for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],z=w[i-2];w[i]=(w[i-16]+(R(a,7)^R(a,18)^(a>>>3))+w[i-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const t1=(j+(R(f,6)^R(f,11)^R(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function generateLinkedNegativeSources(rawResult, rawSavedSix) {
  const need = (ok, message) => { if (!ok) throw Error(message); };
  const pins = {
    result: {blob:"516770f523e3cbcaf18b43a600824b3c0092077f",sha256:"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8",bytes:1356314},
    saved_six: {blob:"642a5de5fa93045b2b7ec841391702f179562c58",sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",bytes:1412837},
    accepted_search: {blob:"46368b0ef9bbb661720dfb5fdfc9ea17f2976da4",sha256:"fa757880ce55d6d21b33ca68d8045e1708e207fbf2520a02e8a430db5e7bfbcb",bytes:10635}
  };
  for (const [raw,p] of [[rawResult,pins.result],[rawSavedSix,pins.saved_six]]) {
    need(typeof raw==="string" && sha256Utf8(raw)===p.sha256 &&
      unescape(encodeURIComponent(raw)).length===p.bytes,"exact immutable input");
  }
  const result=JSON.parse(rawResult),old=JSON.parse(rawSavedSix);
  need(result.schema==="p196-saved-tenth-linked-six-filter-v1" &&
    result.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","completed Linked query");
  need(result.linked_case_count===1776 && result.linked_cases.length===1776 &&
    result.negative_case_ids.length===381,"exact actual case counts");
  need(result.product_nodes===2946 && result.remaining_product_transitions===4724 &&
    result.rejected_transitions===767 && result.execution.invocations===1,"actual returned summary");
  need(old.support_checks.length===1805,"original parameter lookup table");
  const ids=result.negative_case_ids.slice();
  need(new Set(ids).size===381 && ids.every((v,i)=>Number.isInteger(v)&&v>=0&&v<1776&&(i===0||ids[i-1]<v)),"unique ordered negative IDs");
  need(JSON.stringify(ids)===JSON.stringify(result.linked_cases.filter(x=>x.supported===false).map(x=>x.id)),"all and only stored negative flags");
  const selected=ids.map(id=>{
    const row=result.linked_cases[id];
    need(row.id===id && row.supported===false && row.witness===null &&
      row.exhausted_all_branches===true && row.lean_verified===false,"complete stored negative record");
    need(Array.isArray(row.parameters)&&row.parameters.length===16 &&
      row.parameters.every(Number.isSafeInteger) &&
      row.parameters.slice(0,6).every(x=>x>=0&&x<19) &&
      row.parameters.slice(6).every(x=>x===0||x===1),"bounded exact ports");
    need(Array.isArray(row.old_support_case_ids)&&row.old_support_case_ids.length>0,"saved parameter IDs");
    for(const i of row.old_support_case_ids) {
      need(Number.isInteger(i)&&i>=0&&i<1805 &&
        JSON.stringify(old.support_checks[i].parameters)===JSON.stringify(row.parameters),"exact original parameter identity");
    }
    return {query_case_id:id,parameters:row.parameters.slice(),old_support_case_ids:row.old_support_case_ids.slice(),
      original_record:row};
  });
  const prefix="P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates";
  const ns="UniformSixRelaxationProbe.LinkedSixNegativeCertificates";
  const fields=["a0","a1","a2","a3","a4","a5","l0","l1","l2","l3","l4","h0","h1","h2","h3","h4"];
  const port=p=>"("+ "⟨"+p.join(",")+"⟩ : Ports)";
  const idName=id=>"case_"+String(id).padStart(4,"0")+"_search_false";
  const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 8000000\n";
  const files=[], batches=[];
  for(let offset=0;offset<selected.length;offset+=16){
    const index=Math.floor(offset/16),label="Batch"+String(index).padStart(2,"0"),rows=selected.slice(offset,offset+16);
    let text="import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch\n\n";
    text+="/-! Exact saved negative search certificates. Source only until an actual gate.\n";
    text+="Each closed proof reduces the accepted pruned Boolean search, never the\nexistential Supported decider. Case IDs and every port come from the frozen\nquery11 result; no old solver or selected outer witness is evaluated. -/\n\n";
    text+="namespace "+ns+"."+label+"\n\nopen UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch\n\n"+opts+"\n";
    for(const row of rows)text+="private theorem "+idName(row.query_case_id)+" :\n    search "+port(row.parameters)+" = false := by\n  decide\n\n";
    text+="/-- Original query case IDs paired with their exact sixteen ports. -/\ndef rejectedCases : List (Nat × Ports) :=\n  [";
    text+=rows.map(row=>"("+row.query_case_id+", "+port(row.parameters)+")").join(",\n   ")+"]\n\n";
    text+="theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :\n    search q.2 = false := by\n  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq\n";
    text+="  rcases hq with "+rows.map(()=>"h").join(" | ")+"\n";
    for(const row of rows)text+="  · subst q\n    exact "+idName(row.query_case_id)+"\n";
    text+="\n/-- Accepted false-equivalence applied to every closed search certificate. -/\ntheorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :\n    ¬ SupportedFor q.2 :=\n  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)\n\n";
    const endpoints=[ns+"."+label+".all_search_false",ns+"."+label+".all_not_supported"];
    text+=endpoints.map(e=>"#print axioms "+e).join("\n")+"\n\nend "+ns+"."+label+"\n";
    const module=prefix+"."+label,path="lean/"+module.replaceAll(".","/")+".lean";
    const audit="import "+module+"\n"+endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
    files.push({path,module,kind:"source",content:text},{path:"audit/"+label+".lean",module,kind:"audit",content:audit});
    batches.push({index,label,module,case_ids:rows.map(r=>r.query_case_id),case_count:rows.length,endpoints,source_path:path,audit_path:"audit/"+label+".lean"});
  }
  let aggregate=batches.map(b=>"import "+b.module).join("\n")+"\n\n";
  aggregate+="/-! All381 exact saved negative cases; no graph-completeness claim. -/\nnamespace "+ns+"\n\nopen UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch\n\n"+opts+"\n";
  aggregate+="def rejectedCases : List (Nat × Ports) :=\n  "+batches.map(b=>b.label+".rejectedCases").join(" ++\n  ")+"\n\n";
  aggregate+="theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :\n    search q.2 = false := by\n  simp only [rejectedCases, List.mem_append] at hq\n";
  aggregate+="  rcases hq with "+batches.map(()=>"h").join(" | ")+"\n";
  for(const b of batches)aggregate+="  · exact "+b.label+".all_search_false q h\n";
  aggregate+="\ntheorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :\n    ¬ SupportedFor q.2 :=\n  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)\n\n";
  const aggregateEndpoints=[ns+".all_search_false",ns+".all_not_supported"];
  aggregate+=aggregateEndpoints.map(e=>"#print axioms "+e).join("\n")+"\n\nend "+ns+"\n";
  const amodule=prefix+".All";
  files.push({path:"lean/"+amodule.replaceAll(".","/")+".lean",module:amodule,kind:"source",content:aggregate},
    {path:"audit/All.lean",module:amodule,kind:"audit",content:"import "+amodule+"\n"+aggregateEndpoints.map(e=>"#print axioms "+e).join("\n")+"\n"});
  need(batches.length===24&&batches.slice(0,23).every(x=>x.case_count===16)&&batches[23].case_count===13,"fixed bounded partition");
  need(JSON.stringify(batches.flatMap(b=>b.case_ids))===JSON.stringify(ids),"complete coverage without duplication");
  return {schema:"p196-linked-six-negative-certificate-generation.v1",status:"SOURCE_ONLY_UNCOMPILED",
    pins,tuple_fields:fields,negative_case_ids:ids,cases:selected,batches,
    aggregate:{module:amodule,source_path:"lean/"+amodule.replaceAll(".","/")+".lean",audit_path:"audit/All.lean",endpoints:aggregateEndpoints},
    files,activity:{record_selections:1,parameter_lookups:381,JS_checker_calls:0,graph_queries:0,SCC_calls:0,Lean_compiler_calls:0,existential_decider_calls:0}};
}
