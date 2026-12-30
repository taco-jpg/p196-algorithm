export function run() {
  function grow(prefix,prev=11,low=1,far=1) {
    let rows=[{source:[],low,far,prev,steps:[]}];
    for(const y of prefix){
      const next=[];
      for(const r of rows)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
        if(Math.floor((r.prev+z)/10)!==r.far)continue;
        if(((a+r.low)%10)+((r.prev+z)%10)!==y)continue;
        next.push({source:r.source.concat(a),low:Math.floor((a+r.low)/10),far:z,prev:a,steps:r.steps.concat({output:y,source:a,low:r.low,far:r.far,far_next:z})});
      }
      rows=next;
    }
    return rows;
  }
  const profiles=[];
  for(let b=0;b<2;b++){
    const seed=grow([7,7,5+2*b]);
    for(const r of seed){
      const values=[];
      for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
        if(Math.floor((r.prev+z)/10)!==r.far)continue;
        const v=(a+r.low)%10+(r.prev+z)%10;
        values.push({source:a,reverse_next:z,value:v});
      }
      if(values.length)profiles.push({b,first_four:[11,...r.source],low:r.low,far:r.far,values,maximum:Math.max(...values.map(x=>x.value))});
    }
  }
  let ng=[{source:[],low:0,far:0,low_word:[],far_word:[]}];
  for(const y of [4,14,14,15,15]){
    const out=[];
    for(const r of ng)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
      if(Math.floor((a+z)/10)!==r.far||(a+r.low)%10+(a+z)%10!==y)continue;
      const l=Math.floor((a+r.low)/10);
      out.push({source:r.source.concat(a),low:l,far:z,low_word:r.low_word.concat(l),far_word:r.far_word.concat(z)});
    }
    ng=out;
  }
  const checks=[
    {name:"nonempty for both b",pass:[0,1].every(b=>profiles.some(x=>x.b===b))},
    {name:"all growing raw fifth bounds",pass:profiles.every(x=>x.maximum<=13+2*x.b)},
    {name:"bounds attained locally, not orbit occurrence",pass:[0,1].every(b=>profiles.some(x=>x.b===b&&x.maximum===13+2*b))},
    {name:"unique exact nongrowing source",pass:ng.length===1&&JSON.stringify(ng[0].source)===JSON.stringify([2,7,7,7,17])},
    {name:"required17 exceeds exact growing bound15",pass:ng[0]?.source[4]>15}
  ];
  return {schema:"p196.four_fourteen_fifth.bounded_scalar.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,growing_profiles:profiles,nongrowing_profiles:ng,qualification:"Bounded five-column scalar equations only. Existing actual277 forced-growing theorem is not recomputed or reproved. No full-word or actual-orbit occurrence claim.",native_actions:0};
}
