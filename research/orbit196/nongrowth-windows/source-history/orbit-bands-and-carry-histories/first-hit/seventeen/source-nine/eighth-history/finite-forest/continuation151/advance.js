function advanceEightForest(limit) {
 const inverse=eval("("+load("RootPrefixInverseFunction")+")");
 const guardRows=JSON.parse(load("RootOldGuardPacketBody")).guards.concat([{name:"actual_three_six_high_impossible",source:{blob:"0d40aee8797a80c2c702df80b822e04c7bdb47a3",bytes:20737},predicate:"w=>w[0]===3&&w[1]===6&&w[2]>=14"}]);
 const gs=guardRows.map(g=>eval("("+g.predicate+")"));
 let S=load("RootEighthForest");
 if(!S){const roots=[];for(const [a,b] of [[0,1],[1,0],[1,1]])for(const w of [0,1])for(let beta=0;beta<=w;beta++)for(const offset of [0,1])roots.push({a,b,w,beta,offset,word:[18,11,12,8+9*a,8+9*b,0,9+9*w,9*beta+offset]});S={schema:"p196.exploration.constrained-eighth-prefix-forest.v1",roots,nodes:[],cursor:0,inverse_calls:0,version:0,guards:guardRows.map(({name,source,predicate})=>({name,source,predicate})),qualification:"Exploratory exact integer inverse enumeration on 18 new constrained eight-prefix roots. No actual-orbit theorem or closed certificate is claimed by this data. No old seven-prefix inverse calls are repeated."};for(const r of roots){r.id=S.nodes.length;S.nodes.push({word:r.word,depth:0,edges:null,guard:null,closed:false});}}
 const map=new Map(S.nodes.map((n,i)=>[n.word.join(","),i]));let used=0;
 while(S.cursor<S.nodes.length&&used<limit){
  const n=S.nodes[S.cursor];if(n.edges!==null||n.guard!==null){S.cursor++;continue;}
  const gi=gs.findIndex(g=>g(n.word));if(gi>=0){n.guard=gi;n.closed=true;n.rank=0;S.cursor++;continue;}
  const ps=inverse(n.word);S.inverse_calls++;used++;n.edges=[];
  for(const word of ps){const k=word.join(",");let id=map.get(k);if(id===undefined){id=S.nodes.length;map.set(k,id);S.nodes.push({word,depth:n.depth+1,edges:null,guard:null,closed:false});}n.edges.push(id);}
  n.edges=[...new Set(n.edges)];if(n.edges.length===0){n.closed=true;n.rank=0;}S.cursor++;
 }
 let changed=true;while(changed){changed=false;for(const n of S.nodes)if(!n.closed&&n.edges!==null&&n.edges.every(i=>S.nodes[i].closed)){n.closed=true;n.rank=n.edges.length?1+Math.max(...n.edges.map(i=>S.nodes[i].rank)):0;changed=true;}}
 S.version++;store("RootEighthForest",S);
 return {version:S.version,inverse_calls:S.inverse_calls,new_inverse_calls:used,nodes:S.nodes.length,cursor:S.cursor,closed:S.nodes.filter(n=>n.closed).length,frontier:S.nodes.filter(n=>n.edges===null&&n.guard===null).length,root_status:S.roots.map(r=>({word:r.word,closed:S.nodes[r.id].closed,rank:S.nodes[r.id].rank})),max_depth:Math.max(...S.nodes.map(n=>n.depth))};
}