export function run() {
 function ng(target){
  let rows=[{source:[],low:0,far:0,low_word:[],far_word:[]}];
  for(const v of target){
   const next=[];
   for(const r of rows)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
    if(Math.floor((a+z)/10)!==r.far||(a+r.low)%10+(a+z)%10!==v)continue;
    const low=Math.floor((a+r.low)/10);
    next.push({source:r.source.concat(a),low,far:z,low_word:r.low_word.concat(low),far_word:r.far_word.concat(z)});
   }
   rows=next;
  }
  return rows;
 }
 function grow(tail,prev,low,far){
  let rows=[{source:[prev],prev,low,far}];
  for(const v of tail){
   const next=[];
   for(const r of rows)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
    if(Math.floor((r.prev+z)/10)!==r.far||(a+r.low)%10+(r.prev+z)%10!==v)continue;
    next.push({source:r.source.concat(a),prev:a,low:Math.floor((a+r.low)/10),far:z});
   }
   rows=next;
  }
  return rows;
 }
 const branches=[0,1].map(h=>({h,target:[4,9,15,1,1+5*h],source:ng([4,9,15,1,1+5*h]),earlier:ng([2,4,17,10,2*h])}));
 const terminal=grow([2,8,15,0],10,1,1);
 const zeroCell=[];
 for(let x=0;x<=18;x++)for(let b=0;b<2;b++)if(Math.floor((x+b)/10)===0&&(x+1)%10+(x+b)%10===0)zeroCell.push({x,b});
 const checks=[
 {name:"h0 exact canonical-source candidate",pass:branches[0].source.length===1&&JSON.stringify(branches[0].source[0].source)==="[2,4,17,10,0]"},
 {name:"h1 exact canonical-source candidate",pass:branches[1].source.length===1&&JSON.stringify(branches[1].source[0].source)==="[2,4,17,10,2]"},
 {name:"h0 earlier NG impossible",pass:branches[0].earlier.length===0},
 {name:"h1 unique earlier NG source",pass:branches[1].earlier.length===1&&JSON.stringify(branches[1].earlier[0].source)==="[1,2,8,15,0]"},
 {name:"forced-G128150 has no local profile",pass:terminal.length===0},
 {name:"low1 far0 output0 cell impossible",pass:zeroCell.length===0}
 ];
 return {schema:"p196.two_four_seventeen_ten.bounded.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,branches,terminal_growing_profiles:terminal,zero_cell_profiles:zeroCell,qualification:"Bounded new five-cell arithmetic only. Existing actual head-one and2417 mode facts are reused, not replayed. No complete-word or actual orbit occurrence claim.",native_actions:0};
}
