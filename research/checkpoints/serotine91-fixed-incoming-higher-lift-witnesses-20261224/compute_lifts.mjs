// Pure reproducible functions; supply the saved histories/ports and requested width.
export const forwardPrefix = function forwardPrefix(s,e){let x=0;const low=s.map(a=>{const d=(a+x)%10;x=Math.floor((a+x)/10);return d;});let y=e;const high=Array(s.length);for(let i=s.length-1;i>=0;i--){high[i]=(s[i]+y)%10;y=Math.floor((s[i]+y)/10);}const g=y;return {p:low.map((d,i)=>d+(g===0?high[i]:(i===0?1:high[i-1]))),g};};
export const extendEighth = function extendEighth(previous,histories){
 const needed=new Set(histories.flatMap(h=>h.words.slice(1).map((p,i)=>h.words[i].join(",")+"->"+p.join(","))));
 const edges=[];for(const edge of previous.edges){if(!needed.has(edge.key))continue;const ports=[];for(const r of edge.ports)for(let a=0;a<19;a++)for(let z=0;z<2;z++){if(Math.floor((a+z)/10)!==r.back[7])continue;const v=(a+r.low[7])%10+(r.carry===0?(a+z)%10:(r.a+r.back[7])%10);ports.push({s:[r.a,a],p:[r.v,v],carry:r.carry,low:[...r.low,Math.floor((a+r.low[7])/10)],back:[...r.back,z]});}edges.push({key:edge.key,ports});}
 const byEdge=new Map(edges.map(e=>[e.key,e.ports]));const results=[];
 for(const hist of histories){let states=new Map(Array.from({length:361},(_,i)=>[i,[i]]));const layers=[];for(let i=0;i+1<hist.words.length;i++){const key=hist.words[i].join(",")+"->"+hist.words[i+1].join(","),ports=byEdge.get(key),next=new Map();for(const p of ports){const s=p.s[0]*19+p.s[1],v=p.p[0]*19+p.p[1];if(states.has(s)&&!next.has(v))next.set(v,[...states.get(s),v]);}layers.push({key,input:[...states.keys()].sort((a,b)=>a-b),output:[...next.keys()].sort((a,b)=>a-b)});states=next;}
 results.push({id:hist.id,lane:hist.lane,words:hist.words,compatible:states.size>0,terminal_suffixes:[...states.keys()].sort((a,b)=>a-b),witnesses:[...states.values()],layers});
 }
 return {edges,results,summary:{histories:histories.length,edges:edges.length,ports:edges.reduce((a,e)=>a+e.ports.length,0),new_rejected:results.filter(x=>!x.compatible).map(x=>({id:x.id,lane:x.lane,first:x.words[0],last:x.words.at(-1)})),retained:results.filter(x=>x.compatible).length}};
};
export const literalLifts = function literalLifts(histories,k,forward){
 const extra=k-6,count=19**extra,decode=n=>{const a=Array(extra);for(let i=extra-1;i>=0;i--){a[i]=n%19;n=Math.floor(n/19);}return a;},encode=a=>a.reduce((x,v)=>19*x+v,0),results=[];let calls=0;
 for(const hist of histories){let states=new Map(Array.from({length:count},(_,c)=>[c,[c]])),layers=[];
  for(let i=0;i+1<hist.words.length;i++){const s=hist.words[i],p=hist.words[i+1],next=new Map();for(const [code,witness]of states){const w=[...s,...decode(code)];for(let e=0;e<2;e++){calls++;const f=forward(w,e);if(f.p.slice(0,6).join(",")!==p.join(","))continue;const target=encode(f.p.slice(6));if(!next.has(target))next.set(target,[...witness,target]);}}layers.push({input_count:states.size,output_count:next.size});states=next;}
  results.push({id:hist.id,lane:hist.lane,words:hist.words,compatible:states.size>0,terminal_count:states.size,one_witness:states.size?[...states.values()][0]:null,layers});
 }
 return {k,extra,results,summary:{histories:histories.length,forward_evaluations:calls,new_rejected:results.filter(x=>!x.compatible).map(x=>({id:x.id,lane:x.lane,first:x.words[0],last:x.words.at(-1)})),retained:results.filter(x=>x.compatible).length}};
};
