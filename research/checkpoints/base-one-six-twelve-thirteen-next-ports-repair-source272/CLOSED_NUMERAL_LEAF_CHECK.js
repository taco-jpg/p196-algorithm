function source272RepairClosedCells(){
 const rows=[],floor=(n,d)=>Math.floor(n/d),small=v=>[0,1,4].includes(v%5);
 const q12=[1,2,3,6,7,8,10,11,12,15,16,17],q13=[0,1,2,5,6,7,9,10,11,14,15,16];
 for(const p of [12,13])for(let q=0;q<=18;q++)for(let e=0;e<=1;e++){
   const v=(q+1)%10+(p+floor(q+e,10))%10;
   const premise=small(v),conclusion=(p===12?q12:q13).includes(q);
   rows.push({lemma:p===12?"twelve_q_support":"thirteen_q_support",q,e,v,premise,conclusion,pass:!premise||conclusion});
 }
 for(let u=9;u<=14;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
   const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10;
   const premise=floor(u+a,10)===1&&floor(t+b,10)===0&&floor(r+c,10)===0&&q12.includes(q);
   const ten=u===10&&t===a&&r===1+2*a+b&&q===2+4*a+2*b+c&&[2,3,6,7,8].includes(q);
   const eleven=u===11&&t===2+a&&r===5+2*a+b&&q===10+4*a+2*b+c&&[10,11,12,15,16,17].includes(q);
   const conclusion=floor(u,10)===1&&floor(t+1,10)===0&&floor(r,10)===0&&(ten||eleven);
   rows.push({lemma:"twelve_rows",u,a,b,c,t,r,q,premise,conclusion,pass:!premise||conclusion});
 }
 for(let u=12;u<=14;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
   const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10;
   const premise=floor(u+a,10)===1&&floor(t+b,10)===0&&floor(r+c,10)===1&&q13.includes(q);
   const twelve=u===12&&t===4+a&&r===9+2*a+b&&[0,1,2,5,9].includes(q);
   const thirteen=u===13&&t===6+a&&r===13+2*a+b&&[6,7,9,10,11].includes(q);
   const fourteen=u===14&&((a===0&&t===8&&r===17+b&&[14,15,16].includes(q))||(a===1&&b===0&&c===1&&t===9&&r===9&&q===9));
   const conclusion=twelve||thirteen||fourteen;
   rows.push({lemma:"thirteen_rows_range_branch",u,a,b,c,t,r,q,premise,conclusion,pass:!premise||conclusion});
 }
 const groups=Object.fromEntries([...new Set(rows.map(r=>r.lemma))].map(k=>{const a=rows.filter(r=>r.lemma===k);return[k,{cells:a.length,antecedent_true:a.filter(x=>x.premise).length,all_pass:a.every(x=>x.pass)}];}));
 return {schema:"p196-source272repair01-explicit-numeral-leaf-DATA-v1",cells:rows.length,groups,all_pass:rows.every(x=>x.pass),rows,qualification:"Only the explicit closed scalar leaves introduced by the current proof repair:38+38+48+24. This is not the old608-cell theorem-author suite, a whole admissible history search, a Lean compilation, or a performance measurement. The unchanged thirteen_rows nines branch is reused separately."};
}