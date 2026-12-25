const results=[];const counterexamples=[];
for(const x0 of [2,4,6,8,9])for(let mask=0;mask<64;mask++){
 const b=Array.from({length:6},(_,i)=>(mask>>i)&1);
 const x=[x0];x[1]=2*x[0]+b[0];
 x[2]=(x[1]+1)%10+8+Math.floor((x[1]+b[1])/10);
 x[3]=(x[2]+1)%10+(x[2]+b[2])%10;
 x[4]=(x[3]+1)%10+6+Math.floor((x[3]+b[3])/10);
 x[5]=(x[4]+1)%10+(x[4]+b[4])%10;
 x[6]=x[5]%10+(x[5]+b[5])%10;
 const premises=x.every(v=>0<=v&&v<=18)&&x[0]+b[0]<10&&10<=x[2]+b[2]&&10<=x[4]+b[4]&&10<=x[5]+b[5]&&[4,5,6,7,9].includes(x[6]);
 if(!premises)continue;
 const conclusion=([2,6].includes(x[0])&&[4,5,9].includes(x[6]))||([4,8].includes(x[0])&&x[6]===9)||(x[0]===9&&[4,5,6,7,9].includes(x[6]));
 results.push({x,b,conclusion});if(!conclusion)counterexamples.push({x,b});
}
return {status:"FINITE_PROOF_DEBUG_ONLY_NOT_LEAN_VERIFICATION",inputs:320,accepted:results.length,pairs:[...new Set(results.map(r=>r.x[0]+","+r.x[6]))].sort(),counterexamples};