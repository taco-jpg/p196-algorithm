function buildCurrentGuardProductCertificate(candidate,guard){
 const N=candidate.transitions.length,G=guard.states,seen=new Uint8Array(N*G),queue=[],parents=[],letters=[],conflicts=[];
 function add(a,g,p,q){const code=a*G+g;if(seen[code])return;seen[code]=1;queue.push(code);parents.push(p);letters.push(q);}
 add(0,guard.initial,-1,-1);
 for(let i=0;i<queue.length;i++){const code=queue[i],a=Math.floor(code/G),g=code%G;let modelMask=0;candidate.terminals[a].forEach((x,j)=>{if(x)modelMask|=1<<j;});if(modelMask&guard.terminal_masks[g])conflicts.push({index:i,state:a,guard_state:g,terminal_mask:modelMask&guard.terminal_masks[g]});for(let q=0;q<19;q++)add(candidate.transitions[a][q],guard.transitions[g][q],i,q);}
 return{schema:"current-emitted-table-guard-product-certificate-v1",candidate_states:N,guard_states:G,initial:[0,guard.initial],reachable:queue.length,rows:Array.from({length:N},(_,a)=>Array.from({length:G},(_,g)=>!!seen[a*G+g])),queue,parents,letters,conflicts,pass:conflicts.length===0,scope:"New emitted-table certificate construction. The guard-language interpretation remains computational until its separate Lean correspondence is checked."};
}
