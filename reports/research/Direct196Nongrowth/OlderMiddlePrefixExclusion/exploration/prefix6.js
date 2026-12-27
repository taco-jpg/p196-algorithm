function inversePrefix(target,growth,prefixes) {
 const all=[];
 for(const prefix of prefixes){
  let rows=[{low:0,back:growth,previous:0,word:[],cuts:[[0,growth]]}];
  for(let k=0;k<target.length;k++){
   const next=[];
   for(const row of rows)for(let q=0;q<=18;q++)for(let inner=0;inner<=1;inner++){
    if(k===0&&q===0)continue;
    if(k<prefix.length&&q!==prefix[k])continue;
    if(Math.floor((q+inner)/10)!==row.back)continue;
    const digit=(q+row.low)%10;
    const produced=growth===0?digit+(q+inner)%10:digit+(k===0?1:(row.previous+row.back)%10);
    if(produced!==target[k])continue;
    const low=Math.floor((q+row.low)/10);
    next.push({low,back:inner,previous:growth===0?0:q,word:[...row.word,q],cuts:[...row.cuts,[low,inner]]});
   }
   rows=next;
  }
  all.push(...rows.map(row=>({prescribed_prefix:prefix,...row})));
 }
 return all;
}
function run(I){
 const output={schema:"p196-sixth-prefix-exploration-v1",status:"NECESSARY_PREFIX_OVERAPPROXIMATION_ONLY",branch2:[],branch3:[],native:0};
 for(const group of ["branch2","branch3"])for(const h5 of I.H5_values){
  const c=I[group],J=inversePrefix([...c.H,h5],0,[c.J]),chains=[];let Kcount=0;
  for(const j of J){const K=inversePrefix(j.word,0,[c.K]);Kcount+=K.length;
   for(const k of K)for(const m of inversePrefix(k.word,1,I.fork_prefixes))
    chains.push({J:j.word,K:k.word,M:m.word,J_cuts:j.cuts,K_cuts:k.cuts,M_cuts:m.cuts});
  }
  output[group].push(group==="branch2"?{H5:h5,J_prefixes:J.length,K_prefixes:Kcount,complete_prefix_chains:chains.length,chains}:{H5:h5,complete_prefix_chains:chains.length,chains});
 }
 return output;
}
if(typeof module!=="undefined")module.exports={run};
