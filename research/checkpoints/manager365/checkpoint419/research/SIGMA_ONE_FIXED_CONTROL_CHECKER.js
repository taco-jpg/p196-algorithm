function verifyFixedSigmaOne(){
 const n=9,K=8*n+9,h=4*n+4,W=K+1,L=K+2;
 const U=i=>(i===0||i===K-1)?7:(i===1||i===K-2)?6:i===h?8:i%4===0?3:i%4===2?13:1;
 const V=i=>(i===0||i===K-1)?14:(i===1||i===K-2)?13:i===h?16:i%2===0?6:3;
 const P=i=>(i===0||i===W-1)?5:(i===1||i===W-2)?9:(i===2||i===W-3||i===h||i===h+1)?10:9;
 const G=i=>(i===0||i===W-1)?11:(i===1||i===W-2)?9:(i===2||i===W-3)?1:(i===h||i===h+1)?2:0;
 const E=i=>(i===0||i===L-1)?2:(i===1||i===L-2)?1:(i===2||i===L-3)?11:(i===3||i===L-4)?1:(i===h||i===h+2)?2:i===h+1?4:0;
 const D=i=>(i===0||i===L-1)?4:(i===1||i===L-2)?3:(i===2||i===L-3)?2:(i===3||i===L-4)?3:(i===h||i===h+2)?4:i===h+1?8:0;
 const profiles=[{name:"u",N:K,f:U},{name:"v",N:K,f:V},{name:"w",N:W,f:P},{name:"g",N:W,f:G},{name:"e",N:L,f:E},{name:"d",N:L,f:D}];
 function carry(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
 function next(q){const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c[q.length]===1)d.push(1);return{c,d,q:d.map((x,i)=>x+d[d.length-1-i])};}
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok});
 const rows=profiles.map(r=>{const q=Array.from({length:r.N},(_,i)=>r.f(i)),a=next(q);check(r.name+":bounded",q.every(x=>x<=18));check(r.name+":symmetric",q.every((x,i)=>x===q[r.N-1-i]));check(r.name+":true-center",r.N%2===0||q[(r.N-1)/2]%2===0);return{name:r.name,width:r.N,coefficients:q,carry:a.c,next_digits:a.d,next_coefficients:a.q};});
 for(let j=0;j<5;j++)check("full-map:"+rows[j].name+"->"+rows[j+1].name,JSON.stringify(rows[j].next_coefficients)===JSON.stringify(rows[j+1].coefficients));
 check("true-width-clock",JSON.stringify(rows.map(r=>r.carry[r.width]))===JSON.stringify([0,1,0,1,0,0]));
 check("u-ordinary-trace",rows[0].carry.every((x,i)=>x===(i%4===3?1:0)));
 check("v-ordinary-trace",rows[1].carry.every((x,i)=>x===([1,2,h+1,K-1,K].includes(i)?1:0)));
 check("w-ordinary-trace",rows[2].carry.every((x,i)=>x===(3<=i&&i<=W-1?1:0)));
 check("g-ordinary-trace",rows[3].carry.every((x,i)=>x===([1,2,W].includes(i)?1:0)));
 check("e-ordinary-trace",rows[4].carry.every((x,i)=>x===([3,L-2].includes(i)?1:0)));
 const q=rows[3].coefficients,cq=rows[3].carry,e=rows[4].coefficients,ce=rows[4].carry;
 const guard=Array.from({length:L},(_,i)=>{
  const coeff=(i===0||i===W)?q[0]%10+1:
   (q[i]+Math.floor((q[i-1]+cq[i-1])/10))%10+(q[i-1]+Math.floor((q[i]+cq[W-1-i])/10))%10;
  const low=ce[i],high=ce[W-i],image=(coeff+low)%10+(coeff+high)%10;
  return{i,sourceCoefficient:coeff,actualMiddle:e[i],ordinary:low,reflected:high,actualFinal:rows[5].coefficients[i],image,pass:coeff===e[i]&&image===rows[5].coefficients[i]&&image<=9};
 });
 check("whole-original-source-guard-via-criterion",guard.every(r=>r.pass));
 const digits=rows[0].coefficients.map((x,i)=>i<=h?Math.floor(x/2):x-Math.floor(x/2));
 const value=a=>BigInt([...a].reverse().join(""));
 let number=value(digits);const orbit=[];
 for(let j=0;j<=6;j++){
  const str=String(number),ds=[...str].reverse().map(Number),pal=str===[...str].reverse().join("");
  orbit.push({local_step:j,value:str,width:ds.length,digit_sum:ds.reduce((a,b)=>a+b,0),palindrome:pal});
  if(j<6){check("canonical-column-alignment:"+j,ds.length===rows[j].width&&ds.every((x,i)=>x+ds[ds.length-1-i]===rows[j].coefficients[i]));}
  if(j<6)number+=BigInt([...str].reverse().join(""));
 }
 check("first-palindrome-in-six-step-window",orbit.slice(0,6).every(r=>!r.palindrome)&&orbit[6].palindrome);
 const mass=digits.reduce((a,b)=>a+b,0),alternating=digits.reduce((a,b,i)=>a+(i%2===0?b:-b),0);
 check("derived-mass",mass===31+18*n);
 check("derived-alternating-sum",alternating===14*n+17);
 check("late-width-and-residues",K>=47&&n%11===9&&BigInt(orbit[0].value)%11n===0n&&mass%9===4);
 check("candidate-clock-filter",147>=110&&147%6===3&&(147-5)%6===4);
 check("late-width-upper-room",K<=47+(147-5-100));
 const failed=checks.filter(r=>!r.ok);
 return{parameter:n,widths:[K,K,W,W,L,L],center_indices:[h,h,h,h,h+1,h+1],rows,guard,orbit,source_digit_mass:mass,source_alternating_sum:alternating,hypothetical_clock:147,checks,passed:checks.length-failed.length,total:checks.length,failed,qualification:"One fixed analytically selected n=9 physical control, not a search. Numeric seed is not196 and no equality to orbit196(t-5), global first-hit history or original G_K2 instance is asserted. Clock147 is only a residue/width consistency witness."};
}