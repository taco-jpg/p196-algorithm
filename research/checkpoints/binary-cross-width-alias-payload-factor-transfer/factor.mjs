const rv=n=>BigInt(String(n).split("").reverse().join("")),f=n=>n+rv(n),ck=(p,s)=>{if(!p)throw Error(s)},ten=k=>10n**BigInt(k);
function poly(b){let B=0n,P=0n;for(let i=0,Q=1n;i<b.length;i++,Q*=100n){B+=BigInt(b[i])*Q;if(i&&b[i-1]&&!b[i])P+=Q}return {B,P}}
function start(b){let {B}=poly(b),X=ten(2*b.length);return (100000n*X*X-1989n*X-1n+891n*B)/9n}
function six(b){let n=start(b);for(let t=0;t<6;t++){ck(n!==rv(n),"unsafe");n=f(n)}ck(n!==rv(n)&&n%99n===0n,"endpoint");return n/99n}
let seed=13789,rand=n=>((seed=Math.imul(seed,1664525)+1013904223>>>0)%n),checks=0,refs=[];
for(let k of [18,36,54,72,90]){let c=[...Array(k/2).fill(0),...Array(k/2).fill(1)],Wc=six(c),C=poly(c),X=ten(2*k),Pmod=1n+10000n*X;let Z=ten(k),res=9909n*X+2n*(X/10n-1n)/9n,Q=(7205n*X+990n*Z+715n)/4455n;ck((7205n*X+990n*Z+715n)%4455n===0n&&Wc===res+Pmod*Q&&res<Pmod,"exact reference residue");refs.push({k,residue:String(res),quotient:String(Q)});
 for(let j=0;j<80;j++){let h=[...Array(4).fill(0),...Array.from({length:k/2-4},()=>rand(2))],b=h.concat(h.slice().reverse().map(x=>1-x)),z=poly(b),dP=z.P-C.P,dB=z.B-C.B;ck(dP%5n===0n,"P/5");ck(six(b)-Wc===Pmod*(9n*(dP/5n)-22n*dB),"payload factor");checks++}}
console.log(JSON.stringify({checks,refs}));