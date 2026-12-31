return function extract(hand,ca,cb) {
 const cache=new Map(),live=hand.lookup.filter(x=>x.plainLive).map(x=>x.word),dead=hand.lookup.filter(x=>!x.plainLive).map(x=>x.word);
 for(const [pin,offset,rows]of[["06055b00dfcdca0565455e6398066b4ac67aa8d7",14353,ca.added],["63671aacfc64f812f5ac32c10ed966f7cc5d53f9",15853,cb.added]])for(const[i,row]of rows.entries()){const key=row.word.join(",");if(cache.has(key))throw Error("duplicate");cache.set(key,{pin,local_index:i,global_index:offset+i,row});}
 const liveKeys=new Set(live.map(w=>w.join(","))),seen=new Map(),active=new Set(),missing=new Set(),cycles=[];
 function visit(w){const key=w.join(",");if(liveKeys.has(key))throw Error("dead reaches live");if(seen.has(key))return seen.get(key).rank;if(active.has(key)){cycles.push(key);return null;}const r=cache.get(key);if(!r){missing.add(key);return null;}active.add(key);const children=r.row.edges.map(visit);active.delete(key);const rank=children.some(x=>x===null)?null:children.length?1+Math.max(...children):0;seen.set(key,{...r,rank});return rank;}
 const roots=dead.map(word=>({word,rank:visit(word)})),records=[...seen.values()].sort((a,b)=>a.global_index-b.global_index),histogram={};for(const r of records)histogram[r.rank]=(histogram[r.rank]??0)+1;
 return {roots,live,records,missing:[...missing],cycles,histogram,max_rank:Math.max(...roots.map(x=>x.rank??-1))};
};