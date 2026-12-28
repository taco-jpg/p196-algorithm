// DATA only; not Lean execution or an all-Nat proof.
const rows=[];
for(let u=9;u<=19;u++) for(let a=0;a<=1;a++) for(let b=0;b<=1;b++) for(let c=0;c<=1;c++) {
  const t=u%10+(u+a)%10;
  const r=(t+1)%10+(t+b)%10;
  const q=(r+1)%10+(r+c)%10;
  if(Math.floor((u+a)/10)===1 && Math.floor((t+b)/10)===0 && Math.floor((r+c)/10)===0 && (q===3 || q===12)) rows.push([u,t,r,q,a,b,c]);
}
const expected=[[10,0,1,3,0,0,0],[11,2,5,12,0,0,1]];
if(JSON.stringify(rows)!==JSON.stringify(expected)) throw new Error('Unexpected rows');
