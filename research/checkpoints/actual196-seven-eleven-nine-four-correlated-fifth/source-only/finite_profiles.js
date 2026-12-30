"use strict";
function enumerateProfiles() {
  const memo = new Map();
  function pred(word, low=0, high=0) {
    const key=word.join(",")+"|"+low+"|"+high;
    if(memo.has(key))return memo.get(key);
    if(!word.length)return [[]];
    const rows=[],v=word[0],tail=word.slice(1);
    for(let a=0;a<19;a++)for(let z=0;z<2;z++)
      if(Math.floor((a+z)/10)===high && v===(a+low)%10+(a+z)%10)
        for(const s of pred(tail,Math.floor((a+low)/10),z))rows.push([a,...s]);
    memo.set(key,rows);return rows;
  }
  function bounds([t,v,u,x,z,y,r]) {
    return (v!==4||u<=4)&&(v!==9||u<=4||(u===9&&t===9))&&
      (x!==12||z<=1)&&(x!==9||[9,10,11,12,14].includes(z))&&
      (x!==14||[9,10,11,14].includes(z))&&(y!==5||r===10)&&
      (x!==9||y!==4||[4,5,6,7].includes(r))&&
      (y!==9||[4,5,6,9].includes(r))&&(y!==6||[9,14,15,17].includes(r));
  }
  const rows=[];
  for(let t=0;t<10;t++)for(const f of pred([16,13,14,9,t]))
    for(const g of pred(f))for(const h of pred(g))
      rows.push([t,f[3],f[4],g[3],g[4],h[3],h[4]]);
  const even=rows.filter(r=>[0,2,4,6].every(i=>r[i]%2===0));
  const expected=[[2,9,0,9,10,9,4],[4,4,2,12,0,5,10]];
  return {schema:"p196-root95-five-column-three-predecessor-enumeration-v1",
    status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN_VERIFIED",
    row_count:rows.length,unique_row_count:new Set(rows.map(JSON.stringify)).size,rows,
    profile_failures:rows.filter(r=>!bounds(r)),middle_even_candidates:even,
    middle_cases_exact:JSON.stringify(even)===JSON.stringify(expected),
    g14_rows:rows.filter(r=>r[4]===14),native_calls:0,
    qualification:"Finite coefficient predecessor arithmetic only. No candidate is asserted to occur in the actual orbit. Lean source uses the accepted noPred2 completeness theorem and ordinary decide."};
}
module.exports=enumerateProfiles;
if(typeof require!=="undefined"&&require.main===module)
  process.stdout.write(JSON.stringify(enumerateProfiles(),null,2)+"\n");
