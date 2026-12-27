function prefixInverseRows(word,growth,cap=10000){
 const cache=new Map();let candidates=0,totalArcs=0;
 function choices(c,g,y){const key=[c,g,y].join(",");if(cache.has(key))return cache.get(key);const lo=Math.floor(c%4/2),hi=c%2,delay=Math.floor(c%64/4)-1,started=c>=64,out=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++){candidates++;if(candidates>1000000)throw Error("candidate cap");if((!started&&x===0)||Math.floor((x+b)/10)!==hi)continue;const emit=g===0?(x+lo)%10+(x+b)%10:(x+lo)%10+Math.max(delay,0);if(emit===y)out.push([x,64+4*(g?((x+b)%10)+1:0)+2*Math.floor((x+lo)/10)+b]);}cache.set(key,out);return out;}
 const layers=[[growth.map(g=>g?9:0)]],arcs=[];
 for(let i=0;i<word.length;i++){const next=[],edges=[];for(let p=0;p<layers[i].length;p++){const ss=layers[i][p];function visit(r,y,xs,ts){if(r===growth.length){next.push(ts);edges.push({from:p,inputs:xs,next:ts});totalArcs++;if(next.length>cap||totalArcs>200000)throw Error("raw prefix cap");return;}for(const[x,t]of choices(ss[r],growth[r],y))visit(r+1,x,xs.concat(x),ts.concat(t));}visit(0,word[i],[],[]);}layers.push(next);arcs.push(edges);}
 return{word,growth,counts:layers.map(x=>x.length),first_empty_column:layers.findIndex((x,i)=>i>0&&x.length===0),layers,arcs,stats:{row_queries:cache.size,candidate_pairs:candidates,raw_product_arcs:totalArcs},capped:false};
}
