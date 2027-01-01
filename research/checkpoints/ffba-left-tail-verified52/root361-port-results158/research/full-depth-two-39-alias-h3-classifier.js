function classifyThirdHistory(tables,words){
 const P=tables.image481,cache=new Map(),checks=[];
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
 const records=[];
 for(const word of words){
  let frontier=[word],layers=[];for(let d=1;d<=3;d++){frontier=[...new Set(frontier.flatMap(parents))].sort();const valid=frontier.filter(w=>mod11(w)===0);layers.push({depth:d,total:frontier.length,valid_count:valid.length,residues:[...new Set(frontier.map(mod11))].sort((a,b)=>a-b),valid_words:valid});}
  records.push({word,layers,in_H3:layers[2].valid_count>0});
 }
 return{schema:"P196_FULL_DEPTH_TWO_39_ALIAS_EXACT_PHYSICAL_H3_CLASSIFICATION_V1",status:"COMPUTATIONAL_EXACT_ENUMERATION_NOT_LEAN_VERIFIED",target:"qqengjchA",records,parent_dag:[...cache].map(([word,parents])=>({word,parents})),physical_forward_checks:[...cache.values()].reduce((n,a)=>n+a.length,0),accepted:records.filter(x=>x.in_H3).map(x=>x.word),excluded:records.filter(x=>!x.in_H3).map(x=>x.word),qualification:"Complete finite predecessor enumeration using the supplied exact physical table, including terminal extra and center cases. Every emitted parent independently passes original coefficient arithmetic. Coverage is computational; the general Lean coverage obligation is tracked in the cec139 source. No P196 resolution is claimed."};
}