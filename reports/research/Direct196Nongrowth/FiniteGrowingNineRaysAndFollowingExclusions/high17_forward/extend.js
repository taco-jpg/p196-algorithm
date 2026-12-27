function extendHighSeventeenZero(input){
 if(JSON.stringify(input.prefix)!==JSON.stringify([18,16,13,5,17,6,9,17,0])||input.column!==9||input.depth!==10)throw Error("exact new scope");
 function frame(q,e){
  const n=q.length,l=Array(n+1).fill(0),b=Array(n+1).fill(0);b[n]=e;
  for(let i=0;i<n;i++){if(q[i]<0||q[i]>18||!Number.isInteger(q[i]))throw Error("coefficient");l[i+1]=Math.floor((q[i]+l[i])/10);}
  for(let i=n-1;i>=0;i--)b[i]=Math.floor((q[i]+b[i+1])/10);
  const c=b[0],out=q.map((v,i)=>(v+l[i])%10+(c===0?(v+b[i+1])%10:i===0?1:(q[i-1]+b[i])%10));
  return{q,l,b,c,out};
 }
 function guard(a,s,t){const r=a%5;return r===0||(r===1&&2*s+t<=5)||(r===2&&s===0&&t<=1)||(r===4&&(s===2||(s===1&&t>=1)));}

 const cases=[];let checked=0;
 for(let x=0;x<=18;x++){
  const records=[],failed=Array(10).fill(0),other=[];
  for(let mask=0;mask<1024;mask++){
   let q=[...input.prefix,x];const rows=[];
   for(let j=0;j<10;j++){const r=frame(q,(mask>>>j)&1);rows.push(r);q=r.out;}
   checked++;
   const compact=rows.map(r=>[...r.q.slice(7,10),...r.l.slice(7,11),...r.b.slice(7,11),r.c]);
   if(rows.slice(7).some(r=>r.c!==0)){other.push([mask,compact]);continue;}
   const S=rows[7],T=rows[8];let pass=true;
   for(let i=0;i<10;i++)if(!guard(S.q[i],S.l[i]+S.b[i+1],T.l[i]+T.b[i+1])){pass=false;failed[i]++;}
   if(pass)records.push([mask,compact]);
  }
  cases.push({F9:x,assignments:1024,surviving:records.length,failed_guards:failed,other_clocks:other.length,records,other});
 }
 return{schema:"p196-high17-zero-column9-future-extension-v1",status:"DATA_ONLY_NECESSARY_PREFIX_CONDITIONS",scope:input,assignments:checked,record_order:["mask","ten_rows[q7,q8,q9,low7,low8,low9,low10,back7,back8,back9,back10,terminalCarry]"],allowed_F9:cases.filter(c=>c.surviving||c.other_clocks).map(c=>c.F9),cases,old_producer_runs:0,native:0,qualification:"New tenth-column extension only. Every passing mask and all boundary state triples are retained; independent reflected boundary bits are an overapproximation, not a finite or actual196 realization."};
}