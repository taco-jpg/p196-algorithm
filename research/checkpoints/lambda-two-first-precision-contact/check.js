const rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n);
const eq=(a,b)=>String(a)===String(b),check=(x,s)=>{if(!x)throw Error(s)};
const val=(blocks,T)=>blocks.reduce((a,b)=>a*T+b,0n),R=(x,h)=>BigInt(String(x).padStart(h,'0').split('').reverse().join(''));
let cases=0;
for(const s of [5,6,7,8,10,14]){
 const Y=10n**BigInt(s-1),T=1000n*Y,h=s+2,M=T*T-1n,N=(A,B)=>M*(A*(T*T+1n)-B*(T/10n));
 const n5=N(88n*Y+22n,9570n*Y-649n),n6=N(176n*Y-66n,19030n*Y-308n),n7=N(836n*Y+363n,99330n*Y+7601n),a=N(150n*Y+414n,3000n*Y+7631n);
 check(f(n5)===n6&&f(n6)===n7,'actual links');
 const old=[176n*Y-68n,97n*Y+30n,800n*Y+1n,903n*Y-31n,24n*Y+66n],oldR=[240n*Y-429n,30n*Y+790n,100n*Y+8n,970n*Y-791n,660n*Y+420n];
 const nu=[150n*Y+413n,700n*Y-764n,900n*Y,300n*Y+762n,950n*Y-414n],nuR=[314n*Y+51n,633n*Y-4n,9n,267n*Y+3n,686n*Y-51n];
 check(val(old,T)===n6&&val(nu,T)===a&&old.every((x,i)=>R(x,h)===oldR[i])&&nu.every((x,i)=>R(x,h)===nuR[i]),'block reversal');
 check(f(a)-f(n6)===99n*T**4n/10n,'actual contact debt');
 check([n5,n6,n7,a,f(a)].every(v=>v!==rev(v))&&[n6,n7,a,f(a)].every(v=>String(v).length===5*h),'literal safety/width');
 const ds=String(n6).split('').map(Number),q=Array.from({length:h},(_,i)=>ds[i]+ds[ds.length-1-i]);
 check(eq(q,[7,13,5,...Array(h-6).fill(9),13,5,2]),'outer cap');
 cases++;
}
console.log(JSON.stringify({status:'PASS',cases,actualLinks:12,contactControls:6}));