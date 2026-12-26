
function width14BoundaryCertificate() {
 const fold=q=>{const L=q.length,c=[0],d=[];for(let i=0;i<L;i++){const s=q[i]+c[i];d.push(s%10);c.push(Math.floor(s/10));}if(c[L]!==0)d.push(c[L]);return {input:q,carry:c,digits:d,output:d.map((x,i)=>x+d[d.length-1-i])};};
 const rows=[],survivors=[],mod11zero=[];
 for(const h1 of [4,13])for(const h2 of [5,14])for(const h3 of [5,14])for(const h4 of [9,18])for(const h5 of [0,9])for(let z=0;z<10;z++){
  const q=[10,h1,h2,h3,h4,h5,2*z,h5,h4,h3,h2,h1,10];let r=q;const steps=[];for(let j=0;j<4;j++){const s=fold(r);steps.push(s);r=s.output;}
  const widths=[13,...steps.map(s=>s.output.length)],selected=JSON.stringify(widths)==="[13,14,14,14,14]"&&r.slice(0,4).join(",")==="10,4,18,9";
  const mod3=(10+h1+h2+h3+h4+h5+z)%3,mod11=((10-h1+h2-h3+h4-h5+z)%11+11)%11;
  const record={parameters:[h1,h2,h3,h4,h5,z],initial:q,widths,final_prefix:r.slice(0,7),mod3,mod11,selected};
  rows.push(record);if(selected){survivors.push({...record,steps});if(mod11===0)mod11zero.push({...record,steps});}
 }
 if(rows.length!==320)throw Error("Exact finite parameter product");
 if(mod11zero.some(r=>r.mod3!==0))throw Error("Modular exclusion FALSE");
 return {schema:"p196-width14-complete-coefficient-boundary-v1",status:"COMPUTATIONAL_EVIDENCE_LEAN_PENDING",coefficient_cases:rows.length,parameter_domains:[[4,13],[5,14],[5,14],[9,18],[0,9],[0,1,2,3,4,5,6,7,8,9]],surviving_cases:survivors.length,mod11zero_cases:mod11zero.length,mod11zero,rows,survivors,claim:"For every width13 paired row in the complete retained profiles whose next four widths are14 and final prefix104189, modulus11 zero implies modulus3 zero.",scope:"Complete finite coefficient boundary from retained profiles; no scan of the196 orbit; no actual occurrence or whole conjecture claim."};
}
