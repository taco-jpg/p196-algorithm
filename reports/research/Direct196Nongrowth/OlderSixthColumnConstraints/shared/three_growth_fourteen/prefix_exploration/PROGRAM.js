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
function runFutureCurrentSix(I) {
const E=inversePrefix(I.D,1,[[]]),branches=[];
for(const b of I.branches){
const rows=[];
for(const e of E)for(const a of inversePrefix(e.word,1,[I.A]))
for(const f of inversePrefix(a.word,1,[b.F]))
for(const g of inversePrefix(f.word,0,[b.G]))
for(const h of inversePrefix(g.word,0,[b.H]))
rows.push({E:e.word,A:a.word,F:f.word,G:g.word,H:h.word,cuts:{E:e.cuts,A:a.cuts,F:f.cuts,G:g.cuts,H:h.cuts}});
branches.push({branch:b.index,prefixes:b,complete_prefix_chains:rows.length,H5:[...new Set(rows.map(r=>r.H[5]))].sort((a,b)=>a-b),G5:[...new Set(rows.map(r=>r.G[5]))].sort((a,b)=>a-b),F5:[...new Set(rows.map(r=>r.F[5]))].sort((a,b)=>a-b),A5:[...new Set(rows.map(r=>r.A[5]))].sort((a,b)=>a-b),E5:[...new Set(rows.map(r=>r.E[5]))].sort((a,b)=>a-b),rows});
}
return {schema:"p196-current-six-middle-ancestor-prefix-result-v1",status:"NECESSARY_PREFIX_OVERAPPROXIMATION_ONLY",source_E_prefixes:E.length,branches,scope:I.scope,native:0};
}
if(typeof module!=="undefined")module.exports={runFutureCurrentSix};
