function anchoredFourEdgeSearch(existingResults = [], onResult = () => {}) {
  const encode = s => 4864*s[0]+2432*s[1]+1216*s[2]+64*s[3]+32*s[4]+16*s[5]+8*s[6]+4*s[7]+2*s[8]+s[9];
  const decode = u => [Math.floor(u/4864),Math.floor(u/2432)%2,Math.floor(u/1216)%2,Math.floor((u%1216)/64),Math.floor(u/32)%2,Math.floor(u/16)%2,Math.floor(u/8)%2,Math.floor(u/4)%2,Math.floor(u/2)%2,u%2];
  const phaseFour = s => (s[3]+s[4])%10+(s[3]+s[5])%10;
  const arc = (s,t,d) => t[1]===Math.floor((s[0]+s[1])/10)
    && s[2]===Math.floor((s[0]+t[2])/10)
    && s[3]===(t[0]+t[1])%10+(s[0]+t[2])%10
    && t[4]===Math.floor((s[3]+s[4])/10)
    && s[5]===Math.floor((t[3]+t[5])/10)
    && t[6]===Math.floor((phaseFour(s)+s[6])/10)
    && s[7]===Math.floor((phaseFour(s)+t[7])/10)
    && (()=>{const b=(phaseFour(t)+t[6])%10+(phaseFour(s)+t[7])%10;
      return t[8]===Math.floor((b+s[8])/10)&&s[9]===Math.floor((b+t[9])/10)
        &&(((b+s[8])%10+(b+t[9])%10)%9===d);})();
  const cache=new Map();
  let generatedArcs=0;
  function successors(code){
    if(cache.has(code))return cache.get(code);
    const s=decode(code),out=[],p4=phaseFour(s),l2=Math.floor((s[0]+s[1])/10),l3=Math.floor((s[3]+s[4])/10),l4=Math.floor((p4+s[6])/10);
    for(let h2=0;h2<2;h2++){
      if(s[2]!==Math.floor((s[0]+h2)/10))continue;
      for(let a2=0;a2<19;a2++){
        if(s[3]!==((a2+l2)%10+(s[0]+h2)%10))continue;
        for(let a3=0;a3<19;a3++)for(let h3=0;h3<2;h3++){
          if(s[5]!==Math.floor((a3+h3)/10))continue;
          const tp4=(a3+l3)%10+(a3+h3)%10;
          for(let h4=0;h4<2;h4++){
            if(s[7]!==Math.floor((p4+h4)/10))continue;
            const a5=(tp4+l4)%10+(p4+h4)%10,l5=Math.floor((a5+s[8])/10);
            for(let h5=0;h5<2;h5++){
              if(s[9]!==Math.floor((a5+h5)/10))continue;
              const coefficient=(a5+s[8])%10+(a5+h5)%10;
              const t=[a2,l2,h2,a3,l3,h3,l4,h4,l5,h5],next=encode(t);
              if(!arc(s,t,coefficient%9))throw Error("Generated arc failed independent relation");
              out.push({next,label:coefficient%9,coefficient});generatedArcs++;
            }
          }
        }
      }
    }
    cache.set(code,out);return out;
  }
  const start=[14,1,1,4,0,1,1,0,0,1],startCode=encode(start);
  const terminal=s=>s[5]===0&&s[8]===0&&s[9]===0&&(
    (s[0]===4&&s[2]===0&&s[3]===5&&s[4]===0&&s[7]===1)||
    (s[0]===9&&s[1]===0&&s[2]===1&&s[3]===0&&s[4]===1&&s[7]===0)||
    (s[0]===13&&s[2]===1&&s[3]===5&&s[4]===0&&s[7]===1));
  const results=[...existingResults];
  for(const d of [1,3,4,5,6,8]){
    if(results.some(r=>r.d===d))continue;
    const parent=new Int32Array(184832);parent.fill(-2);
    const coefficient=new Uint8Array(184832),queue=new Uint32Array(184832);
    let read=0,write=0,found=-1,examinedEdges=0;const startKey=2*startCode;
    parent[startKey]=-1;queue[write++]=startKey;
    while(read<write&&found<0){
      const key=queue[read++],u=Math.floor(key/2),parity=key%2,label=parity===0?d:9-d;
      for(const e of successors(u)){
        examinedEdges++;if(e.label!==label)continue;
        const nextKey=2*e.next+1-parity;
        if(parent[nextKey]!==-2)continue;
        parent[nextKey]=key;coefficient[nextKey]=e.coefficient;queue[write++]=nextKey;
        if(terminal(decode(e.next))){found=nextKey;break;}
      }
    }
    let result;
    if(found>=0){
      const keys=[],values=[];let at=found;
      while(at!==-1){keys.push(at);if(parent[at]!==-1)values.push(coefficient[at]);at=parent[at];}
      keys.reverse();values.reverse();
      const codes=keys.map(k=>Math.floor(k/2)),states=codes.map(decode);
      for(let i=0;i<values.length;i++)if(!arc(states[i],states[i+1],i%2===0?d:9-d))throw Error("Reconstructed path failed");
      result={d,status:"REACHABLE_COMPUTATIONAL_COUNTEREXAMPLE_TO_ENDPOINT_ONLY_EXCLUSION",edge_count:values.length,codes,states,phase_six_coefficients:values,terminal_state:states.at(-1),visited_product_states:write,expanded_product_states:read,examined_generated_edges:examinedEdges};
    }else{
      result={d,status:"UNREACHABLE_COMPUTATIONAL_ONLY",visited_product_states:write,expanded_product_states:read,examined_generated_edges:examinedEdges,closed_reachable_product_states:Array.from(queue.slice(0,write)).sort((a,b)=>a-b)};
    }
    results.push(result);onResult(result,results);
  }
  return {schema:"e8-anchored-four-edge-first-reachability-v1",status:"COMPUTATIONAL_EVIDENCE_PENDING_LEAN_AND_ACTUAL_ENDPOINT_ATTACHMENT",start,start_code:startCode,right_predicate:"Three alternatives from RIGHT research note 6ce2e29e; h3next=l5=h5=0; remaining coordinates bounded",parameters:[1,3,4,5,6,8],results,generated_state_count:cache.size,generated_arc_count:generatedArcs,source:"FourEdgeStep 1e8784cb; LEFT draft3ca4829e; RIGHT note6ce2e29e",actual_row_or_return_witness:false,P196_status:"UNDECIDED"};
}
