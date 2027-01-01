module.exports = function explore(roots){
 const carry=(a,x)=>Math.floor((a+x)/10),digit=(a,x)=>(a+x)%10,key=p=>p.join(",");
 const memo=new Map();
 function preds(p){
  const k=key(p);if(memo.has(k))return memo.get(k);
  const out=[];
  function no(i,x,y,s,zs){
   if(i===p.length){if(s[0]>0)out.push({word:s,kind:"noOverflow",z:zs});return;}
   for(let a=0;a<19;a++)for(let z=0;z<2;z++)
    if(carry(a,z)===y&&p[i]===digit(a,x)+digit(a,z))no(i+1,carry(a,x),z,[...s,a],[...zs,z]);
  }
  function grow(i,prev,x,y,s,zs){
   if(i===p.length){for(let z=0;z<2;z++)if(carry(prev,z)===y){out.push({word:s,kind:"overflow",z:zs,terminal:z});break;}return;}
   for(let a=0;a<19;a++)for(let z=0;z<2;z++)
    if(carry(prev,z)===y&&p[i]===digit(a,x)+digit(prev,z))grow(i+1,a,carry(a,x),z,[...s,a],[...zs,z]);
  }
  no(0,0,0,[],[]);
  if(p.length&&0<p[0]&&p[0]<=10){const a=p[0]<=9?p[0]+9:9;grow(1,a,carry(a,0),1,[a],[]);}
  const unique=[...new Map(out.map(e=>[key(e.word),e])).values()];
  memo.set(k,unique);return unique;
 }
 const words=new Map(),queue=[];
 for(const p of roots){const k=key(p);if(!words.has(k)){words.set(k,p);queue.push(k);}}
 for(let i=0;i<queue.length;i++){const k=queue[i];for(const e of preds(words.get(k))){const q=key(e.word);if(!words.has(q)){words.set(q,e.word);queue.push(q);}}if(queue.length>Math.pow(19,roots[0].length))throw Error("state bound");}
 const reverse=new Map(),remaining=new Map(),rank=new Map(),leaves=[];
 for(const k of queue){const ps=preds(words.get(k));remaining.set(k,ps.length);if(!ps.length){leaves.push(k);rank.set(k,0);}for(const e of ps){const q=key(e.word);if(!reverse.has(q))reverse.set(q,[]);reverse.get(q).push(k);}}
 for(let i=0;i<leaves.length;i++){const q=leaves[i];for(const p of reverse.get(q)||[]){remaining.set(p,remaining.get(p)-1);if(remaining.get(p)===0){rank.set(p,1+Math.max(...preds(words.get(p)).map(e=>rank.get(key(e.word)))));leaves.push(p);}}}
 function witness(root){let k=key(root),path=[],seen=new Map();while(!seen.has(k)){seen.set(k,path.length);const e=preds(words.get(k)).find(e=>!rank.has(key(e.word)));if(!e)throw Error("no residual edge");path.push({from:words.get(k),...e});k=key(e.word);}return{path:path.slice(0,seen.get(k)),cycle:path.slice(seen.get(k)),entry:words.get(k)};}
 return{roots:roots.map(p=>({word:p,rank:rank.has(key(p))?rank.get(key(p)):null,witness:rank.has(key(p))?null:witness(p)})),node_count:queue.length,edge_count:queue.reduce((n,k)=>n+preds(words.get(k)).length,0),ranked_count:rank.size,unranked_count:queue.length-rank.size,graph:queue.map(k=>({word:words.get(k),rank:rank.has(k)?rank.get(k):null,predecessors:preds(words.get(k))}))};
};
