// Data-only: input maps saved base-19 IDs to {record,file,index}.
// No inverse transition or decimal196 orbit is evaluated.
export function analyzeSavedRows(saved) {
 const decode=id=>{const w=Array(5).fill(0);for(let i=4;i>=0;--i){w[i]=id%19;id=Math.floor(id/19);}return w;};
 const conflict=w=>(w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]);
 const ids=Object.keys(saved).map(Number),good=new Set(),parents=new Map(),queue=[];
 for(const id of ids){if(conflict(decode(id)))good.add(id);for(const p of saved[id].record[3]){if(!parents.has(p[0]))parents.set(p[0],new Set());parents.get(p[0]).add(id);}}
 for(const id of ids)if(!good.has(id)||saved[id].record[3].some(p=>!good.has(p[0])))queue.push(id);
 for(let i=0;i<queue.length;i++){const id=queue[i];if(good.delete(id))for(const p of parents.get(id)||[])if(good.has(p))queue.push(p);}
 const remaining=new Map(),rank={},ready=[];
 for(const id of good){const children=new Set(saved[id].record[3].map(p=>p[0]));remaining.set(id,children.size);if(!children.size){rank[id]=0;ready.push(id);}}
 for(let i=0;i<ready.length;i++){const c=ready[i];for(const p of parents.get(c)||[]){if(!good.has(p))continue;remaining.set(p,remaining.get(p)-1);if(remaining.get(p)===0){rank[p]=1+Math.max(...saved[p].record[3].map(q=>rank[q[0]]));ready.push(p);}}}
 const residual=[...good].filter(id=>rank[id]===undefined);
 return {finite_count:Object.keys(rank).length,cyclic_or_cycle_reaching_count:residual.length,maximum_finite_rank:Math.max(...Object.values(rank)),residual_words:residual.map(decode),ranks:rank};
}
