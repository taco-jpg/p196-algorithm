function constructOneStepBadGuard(data,options){
 const modes=3,states=data.states.length*modes,slot=c=>c===null?0:c/2+1;
 function step(mode,q){if(mode===0)return q>=1&&q<=9?1:q===11?2:-1;if(mode===1)return q>=0&&q<=9?1:-1;return q===0||q===11?2:-1;}
 function bad(mode,c){return mode===0?[2,4,6,8].includes(c):mode===1?[null,0,2,4,6,8].includes(c):[null,0].includes(c);}
 const rows=Array.from({length:states},()=>Array.from({length:19},()=>new Set())),masks=Array(states).fill(0);
 for(const e of data.edges)for(let m=0;m<modes;m++){const q=step(m,e.output);if(q>=0)rows[e.source*modes+m][e.input].add(e.target*modes+q);}
 for(const r of data.terminalRows)for(let m=0;m<modes;m++){const q=r.extra===null?m:step(m,r.extra);if(q>=0&&bad(q,r.outputCenter))masks[r.source*modes+m]|=1<<slot(r.center);}
 const nfaRows=rows.map(row=>row.map(s=>[...s].sort((a,b)=>a-b))),subsets=[],index=new Map(),transitions=[],terminal_masks=[];
 function add(a){const b=[...new Set(a)].sort((x,y)=>x-y),k=b.join(",");if(index.has(k))return index.get(k);if(subsets.length>=options.maximumSubsetStates)throw Error("One-step subset-state bound");const n=subsets.length;index.set(k,n);subsets.push(b);return n;}
 add([0,3]);
 for(let i=0;i<subsets.length;i++){let mask=0;for(const s of subsets[i])mask|=masks[s];terminal_masks.push(mask);transitions.push(Array.from({length:19},(_,q)=>add(subsets[i].flatMap(s=>nfaRows[s][q]))));}
 let classes=[],map=new Map();for(const mask of terminal_masks){if(!map.has(mask))map.set(mask,map.size);classes.push(map.get(mask));}
 const refinementSizes=[map.size];let rounds=0;
 while(true){const ids=new Map(),next=transitions.map((row,i)=>{const key=terminal_masks[i]+":"+row.map(j=>classes[j]).join(",");if(!ids.has(key))ids.set(key,ids.size);return ids.get(key);});rounds++;refinementSizes.push(ids.size);const same=next.every((x,i)=>x===classes[i]);classes=next;if(same)break;if(rounds>subsets.length)throw Error("Partition did not stabilize");}
 const count=Math.max(...classes)+1,representatives=Array(count).fill(-1);classes.forEach((c,i)=>{if(representatives[c]<0)representatives[c]=i;});
 const reducedRows=representatives.map(i=>transitions[i].map(j=>classes[j])),reducedMasks=representatives.map(i=>terminal_masks[i]);
 if(classes[0]!==0)throw Error("Initial quotient index");
 return{schema:"exact-one-step-Bad-preimage-automaton-v1",status:"V8_COMPUTATIONAL_UNCOMPILED",source_physical_states:data.states.length,source_physical_edges:data.edges.length,source_physical_terminal_rows:data.terminalRows.length,output_bad_modes:["empty","first-low-rest-low","first-eleven-rest-zero-or-eleven"],nfa:{states,initial:[0,3],transitions:nfaRows,terminal_masks:masks},determinized:{states:subsets.length,subsets,transitions,terminal_masks},minimized:{states:count,initial:0,transitions:reducedRows,terminal_masks:reducedMasks,classes,representatives,refinementSizes},claim_scope:"Finite preimage construction from exact retained physical transducer and the Ready FiniteBad output recognizer. Source-level algorithm only; no Lean soundness theorem or P196 resolution claimed.",old_product_replays:0,physical_successor_evaluations:0};
}
