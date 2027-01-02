function observationPrefixCache(sourcePart03,geometrySource,part01Source){
 const n=(s)=>s.trim()===""?[]:s.split(",").map(x=>Number(x.trim()));
 const viewKey=v=>v.kind==="truncated"?"T"+v.xs.join(","):"F"+v.xs.join(",")+"|"+(v.c===null?"N":v.c);
 const same=(a,b)=>viewKey(a)===viewKey(b);
 const readViews=s=>{const out=[];const re=/\(\.full \[([^\]]*)\] (none|\(some ([0-9]+)\))\)|\(\.truncated \[([^\]]*)\]\)/g;let m;while((m=re.exec(s))!==null)out.push(m[4]!==undefined?{kind:"truncated",xs:n(m[4])}:{kind:"full",xs:n(m[1]),c:m[2]==="none"?null:Number(m[3])});return out;};
 const port=x=>x<4?{g:0,l:Math.floor(x/2),h:x%2,d:0}:{g:1,l:Math.floor((x-4)/20),h:Math.floor((x-4)/10)%2,d:(x-4)%10};
 const step=(s,x)=>{const {g,l,h,d}=port(x);
  if(s<11){const c=s===0?null:2*(s-1);if((c===null?l:Math.floor((c+l)/10))!==h)return[];
   return g===1?[[c===null?1+d:11+(c+l)%10+d,null]]:[[c===null?0:1+(c+l)%10,null]];
  }
  const q=s-11,rows=[];for(const b of [0,1])if(Math.floor((q+b)/10)===h){const v=Math.floor((q+l)/10),y=(q+l)%10+(g===1?d:(q+b)%10),e=g===1?4+20*v+10*b+(q+b)%10:2*v+b;rows.push([11+y,e]);}return rows;
 };
 const pair=(p,xs)=>xs.length===0?[[p,[]]]:step(11+xs[0],p).flatMap(([s,o])=>o===null?[]:pair(o,xs.slice(1)).map(([t,ys])=>[t,[s-11,...ys]]));
 const row=(p,xs,c)=>pair(p,xs).flatMap(([r,zs])=>step(c===null?0:1+Math.floor(c/2),r).flatMap(([t,o])=>o!==null?[]:t===0?[[zs,null]]:t<11?[[zs,2*(t-1)]]:[[[...zs,t-11],null]]));
 const nextMemo=new Map();
 const next=(k,p,v)=>{const key=k+";"+p+";"+viewKey(v);if(nextMemo.has(key))return nextMemo.get(key);const result=v.kind==="truncated"?pair(p,v.xs).map(([,ys])=>({kind:"truncated",xs:ys})):row(p,v.xs,v.c).map(([ys,c])=>ys.length<=k?{kind:"full",xs:ys,c}:{kind:"truncated",xs:ys.slice(0,k)});nextMemo.set(key,result);return result;};
 const dedup=xs=>{const seen=new Set(),out=[];for(let i=xs.length-1;i>=0;i--){const k=viewKey(xs[i]);if(!seen.has(k)){seen.add(k);out.push(xs[i]);}}return out.reverse();};
 const setKey=xs=>xs.map(viewKey).slice().sort().join(";");
 const orderKey=xs=>xs.map(viewKey).join(";");
 const prefix=n(geometrySource.match(/^def commonPrefix : List Nat := \[([^\]]*)\]/m)[1]);
 const groups=[0,1,2,3].map(i=>readViews(part01Source.match(new RegExp("^def prefixGroup_2_"+i+" : List CausalView := ([^\\n]*)","m"))[1]));
 const chunks=[];for(const m of sourcePart03.matchAll(/^private def inputChunk_2_(\d+) : List CausalView := ([^\n]*)$/gm))chunks.push({index:Number(m[1]),views:readViews(m[2])});
 if(chunks.length!==36||chunks[0].index!==36||chunks.at(-1).index!==71)throw Error("Unexpected exact pending chunks");
 const layerSets=Array.from({length:prefix.length+1},()=>new Map()),rows=[],unknown=[];
 let maxWidth=0,maxRawWidth=0,transitions=0;
 for(const chunk of chunks)for(let offset=0;offset<chunk.views.length;offset++){
  const v=chunk.views[offset];let states=[v];const path=[orderKey(states)];layerSets[0].set(path[0],states);
  for(let j=0;j<prefix.length;j++){
   const raw=states.flatMap(x=>next(2,prefix[j],x));maxRawWidth=Math.max(maxRawWidth,raw.length);states=dedup(raw);maxWidth=Math.max(maxWidth,states.length);transitions++;
   const key=orderKey(states);layerSets[j+1].set(key,states);path.push(key);
  }
  const group=groups.findIndex(g=>setKey(g)===setKey(states));if(group<0)unknown.push({chunk:chunk.index,offset,v,states});
  rows.push({chunk:chunk.index,offset,input:v,path,group});
 }
 return{schema:"ROOT361_OBSERVATION_EXACT_PENDING_PREFIX_CACHE_DIAGNOSTIC_V1",prefix,groups,chunks,rows,unique_ordered_sets_by_layer:layerSets.map(m=>m.size),layer_sets:layerSets.map(m=>Array.from(m,([key,views])=>({key,views}))),pending_inputs:rows.length,transitions,maxWidth,maxRawWidth,numeric_next_cache_entries:nextMemo.size,unknown,qualification:"Exact deterministic JavaScript transcription of the existing finite numeric functions. Diagnostic only; Lean certificates and original semantic bridges remain required."};
}
