function scalar286(){
 const rows=[],failures=[];
 const add=(family,input,applicable,conclusion)=>{const row={family,input,applicable,conclusion,pass:!applicable||conclusion};rows.push(row);if(!row.pass)failures.push(row);};
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){const t=7+a,r=2*t+b,q=(r+1)%10+(r+c)%10;add("three_fifteen",{a,b,c,t,r,q},q===15,a===1&&b===1&&c===0&&t===8&&r===17);}
 for(let u=9;u<=16;u++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
  const t=u%10+(u+a)%10,r=t%10+(t+b)%10;
  const high=Math.floor((u+a)/10)===1&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===0;
  const nine=u===9&&t===9&&r===9&&a===1&&b===1&&c===0;
  const fourteen=u===14&&t===9&&r===9&&a===1&&b===1&&c===0;
  add("low001_high110",{u,t,r,a,b,c},high,nine||fourteen||(u===15&&t===10+a&&r===2*a+b)||(u===16&&t===12+a&&r===4+2*a+b));
 }
 for(const base of[3,6])for(let next=0;next<=9;next++){const u=base+next;add("matched_phase",{base,next,u},[9,14,15,16].includes(u),u===9?(next===3||next===6):u===14?(base===6&&next===8):u===15?(base===6&&next===9):false);}
 for(const base of[3,6,8,9])for(let d=0;d<2;d++)add("nonhead",{base,d,p:base+9*d},true,base+9*d!==10);
 for(let r=0;r<=5;r++)for(let c=0;c<2;c++)add("small_r_q",{r,c},true,(r+1)%10+(r+c)%10===2*r+1+c);
 for(let b=0;b<2;b++)for(let c=0;c<2;c++){const r=4+b;add("upper16_q",{b,c,r},true,2*r+1+c===9+2*b+c);}
 return{schema:"p196-source286-current-closed-scalar-evidence-v1",rows,failures,cells:rows.length,applicable:rows.filter(r=>r.applicable).length,qualification:"Only new closed Nat implications used by Source286. Necessary local compatibility is not a complete trajectory. Finite exit follows from the separate width-decreasing Lean proof. No historical suite or native execution."};
}
