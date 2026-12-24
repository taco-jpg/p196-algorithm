
function newSuffixEdges(data,base,newHeads,prefixes){
 const key=JSON.stringify, idx=new Map(prefixes.map((p,i)=>[key(p),i])), seen=new Set(), edges=[];
 function add(a,b,w){let u=idx.get(key(a)),v=idx.get(key(b));if(u===undefined||v===undefined||u===v)throw Error("prefix");if(u>v)[u,v]=[v,u];const k=u+":"+v;if(!seen.has(k)){seen.add(k);edges.push({u,v,w});}}
 for(let i=0;i<20;i++)for(let j=i+1;j<20;j++)add(base[i],base[j],["anchor",i,j]);
 const q=[[6,13],[4,11],[13],[6,10,4,4,6]],forced=[19,16,17,10];
 for(let a=0;a<4;a++)for(let i=0;i<20;i++)if(i!==forced[a]&&!(a===3&&(i===16||i===19)))add(q[a],base[i],["query",a,i]);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)add(q[i],q[j],["query_pair",i,j]);
 const inherited=edges.length, ns=new Set(newHeads.map(r=>key(r.fold)));let checks=0,matches=0,negativeHeads=0;
 data.negatives.forEach((n,ni)=>{if(!ns.has(key(n)))return;negativeHeads++;data.positives.forEach((p,pi)=>{if(p[1]!==n[1])return;for(let k=0;k<=Math.min(p[0].length,n[0].length);k++){checks++;if(key(p[0].slice(p[0].length-k))!==key(n[0].slice(n[0].length-k)))continue;matches++;add(p[0].slice(0,p[0].length-k),n[0].slice(0,n[0].length-k),["new_negative",pi,ni,k]);}});});
 if(negativeHeads!==1532)throw Error("delta");
 return{edges,inherited,new_negative_heads:negativeHeads,checks,matches};
}

