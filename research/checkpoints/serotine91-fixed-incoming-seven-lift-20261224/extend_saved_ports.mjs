// Inputs: histories.json and the previously saved decoded six-column graph.
export const extendHistories = function extendHistories(histories,graph){
 const byEdge=new Map(),results=[];
 for(const hist of histories){
  let states=new Map(Array.from({length:19},(_,a)=>[a,{values:[a],ports:[]}]));
  const layers=[];
  for(let j=0;j<hist.words.length-1;j++){
   const s=hist.words[j],p=hist.words[j+1],key=s.join(",")+"->"+p.join(",");
   let ports=byEdge.get(key);
   if(!ports){
    const node=graph[p.join(",")];if(!node)throw Error("missing target "+p);
    const orig=node.rows.filter(r=>JSON.stringify(r.source)===JSON.stringify(s));if(!orig.length)throw Error("missing edge "+key);
    ports=[];
    for(const r of orig)for(let a=0;a<19;a++)for(let z=0;z<2;z++){
     if(Math.floor((a+z)/10)!==r.back[6])continue;
     const v=(a+r.low[6])%10+(r.carry===0?(a+z)%10:(s[5]+r.back[6])%10);
     ports.push({a,v,carry:r.carry,low:[...r.low,Math.floor((a+r.low[6])/10)],back:[...r.back,z]});
    }
    byEdge.set(key,ports);
   }
   const next=new Map();
   for(const port of ports){const old=states.get(port.a);if(old&&!next.has(port.v))next.set(port.v,{values:[...old.values,port.v],ports:[...old.ports,port]});}
   layers.push({edge:key,input:[...states.keys()].sort((a,b)=>a-b),output:[...next.keys()].sort((a,b)=>a-b),port_count:ports.length});states=next;
  }
  results.push({id:hist.id,lane:hist.lane,words:hist.words,compatible:states.size>0,terminal_values:[...states.keys()].sort((a,b)=>a-b),witnesses:[...states.values()],layers});
 }
 return {results,edges:[...byEdge].map(([key,ports])=>({key,ports})),summary:{histories:histories.length,ten:histories.filter(x=>x.lane==="ten").length,eleven:histories.filter(x=>x.lane==="eleven").length,distinct_edges:byEdge.size,cut:results.filter(x=>!x.compatible).map(x=>({id:x.id,lane:x.lane,first:x.words[0],last:x.words.at(-1)}))}};
};
export const independentForwardPrefix = function forwardPrefix(s,e){let x=0;const low=s.map(a=>{const d=(a+x)%10;x=Math.floor((a+x)/10);return d;});let y=e;const high=Array(s.length);for(let i=s.length-1;i>=0;i--){high[i]=(s[i]+y)%10;y=Math.floor((s[i]+y)/10);}const g=y;return {p:low.map((d,i)=>d+(g===0?high[i]:(i===0?1:high[i-1]))),g};};
