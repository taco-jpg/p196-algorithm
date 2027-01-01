function classifyDeeperHistory(tables,words,previous,maxDepth){
 const P=tables.image481,cache=new Map(previous.parent_dag.map(x=>[x.word,x.parents])),checks=[];
 function nextWord(w){
  const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,q=xs.concat(z?[2*(z-1)]:[],[...xs].reverse()),d=[];let carry=0;
  for(const x of q){const t=x+carry;d.push(t%10);carry=Math.floor(t/10);}if(carry)d.push(carry);
  let out="";for(let i=0;i<Math.floor(d.length/2);i++)out+=String.fromCharCode(97+d[i]+d[d.length-1-i]);
  return out+String.fromCharCode(d.length%2?66+d[Math.floor(d.length/2)]:65);
 }
 function slot(c){return c===null?"A":String.fromCharCode(66+c/2);}
 function parents(word){
  if(cache.has(word))return cache.get(word);
  let live=[{p:0,word:""},{p:1,word:""}],done=[];
  for(const a of word.slice(0,-1)){
   const x=a.charCodeAt(0)-97,n=[];done=[];
   for(const v of live){
    for(const e of P.arcs[v.p])if(e.output===x)n.push({p:e.target,word:v.word+String.fromCharCode(97+e.input)});
    for(const e of P.ends[v.p])if(e.extra===x)done.push(v.word+slot(e.inputCenter));
   }
   live=n;if(live.length>250000)throw Error("INCOMPLETE_PARENT_PATH_CAP:"+word);
  }
  const z=word.charCodeAt(word.length-1)-65,c=z?2*(z-1):null,out=new Set(c===null?done:[]);
  for(const v of live)for(const e of P.ends[v.p])if(e.extra===null&&e.center===c)out.add(v.word+slot(e.inputCenter));
  const arr=[...out].sort();for(const v of arr)if(nextWord(v)!==word)throw Error("PHYSICAL_FORWARD_MISMATCH:"+v+"->"+word);
  cache.set(word,arr);return arr;
 }
 function mod11(w){const xs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),z=w.charCodeAt(w.length-1)-65,q=xs.concat(z?[2*(z-1)]:[],[...xs].reverse());return q.reduce((a,x)=>(10*a+x)%11,0);}
 const records=[],started=Date.now();let pending=null;
 for(const word of words){
  let frontier=[word],layers=[];try{for(let d=1;d<=maxDepth;d++){
   if(Date.now()-started>15000||cache.size>30000)throw Error("BOUNDED_EXPLORATION_CAP");
   const all=[...new Set(frontier.flatMap(parents))].sort();
   for(const child of frontier)for(const parent of parents(child))if(mod11(parent)===0&&mod11(child)!==0)throw Error("M_CLOSURE_CONTRADICTION");
   frontier=all.filter(w=>mod11(w)===0);
   layers.push({depth:d,complete:true,parent_count_before_M:all.length,valid_count:frontier.length,valid_words:frontier});
  }records.push({word,layers,final_member:frontier.length>0,completed_depth:maxDepth});
  }catch(e){pending={word,error:String(e),completed_layers:layers,frontier};break;}
 }
 return{schema:"P196_EIGHT_ALIAS_DEEPER_M_HISTORY_V1",status:pending?"PARTIAL_COMPUTATIONAL":"COMPLETE_FINITE_COMPUTATIONAL",maxDepth,records,pending,parent_dag:[...cache].map(([word,parents])=>({word,parents})),physical_forward_checks:[...cache.values()].reduce((n,a)=>n+a.length,0),qualification:"M-valid ancestors are retained at every layer. This equals M-valid exact-depth ancestry using accepted original M forward closure; every retained edge also passes independent original arithmetic. This is finite computational evidence, with Lean attachment pending."};
}