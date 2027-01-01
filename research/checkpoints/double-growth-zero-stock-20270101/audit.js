function audit(){
const assert=(b,m)=>{if(!b)throw Error(m)};
const rev=n=>BigInt([...String(n)].reverse().join(""));
const step=n=>n+rev(n);
const folded=n=>{let s=String(n),q=[];for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);return [q,s.length%2?+s[Math.floor(s.length/2)]:null]};
const realize=q=>BigInt(q.map(x=>Math.min(x,9)).join("")+q.slice().reverse().map(x=>Math.max(x-9,0)).join(""));
const edges=([l,v,p])=>{let z=[];for(let q=0;q<=18;q++)for(let k=0;k<=1;k++){let u=Math.floor((q+l)/10),a=(q+l)%10,b=(q+k)%10;if(Math.floor((q+k)/10)===v&&a+p===9)z.push({q,to:[u,k,b]})}return z};
let edgeCount=0,checks=0,clocks=0,mixed=0;
for(let l=0;l<2;l++)for(let v=0;v<2;v++)for(let p=0;p<10;p++)for(let e of edges([l,v,p])){
edgeCount++;let [u,k,b]=e.to,z=p+l-v,zz=b+u-k;
if(e.q===9&&l!==k){assert(l===u&&v===k&&p===b,"mixed loop")}else assert(z+zz===9,"potential");
}
function check(a,qs){
const L=qs.length, n=realize([18,a,...qs]), n1=step(n), n2=step(n1);
let [row,c]=folded(n1);
assert(JSON.stringify(row)===JSON.stringify([9,9+a,...Array(L).fill(9)])&&c===9-a,"first folded");
let expected=BigInt("10"+a+"0".repeat(L)+(9-2*a)+"0".repeat(L)+(a-1)+"9");
assert(n2===expected,"second literal");
assert(String(n1).length===String(n).length+1&&String(n2).length===String(n1).length+1,"growth");
assert([n,n1,n2].every(x=>x!==rev(x)),"safety");
checks++;clocks+=2;
}
for(let a=1;a<=4;a++)for(let k=1;k<=100;k++){let qs=[];for(let i=0;i<2*k-1;i++)qs.push(i%2?a:9-a);check(a,qs)}
let seed=12345;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
for(let a=1;a<=4;a++)for(let j=0;j<1000;j++){
let L=2*rand(100)+1,s=[0,0,a],qs=[];
for(let i=0;i<L;i++){let es=edges(s);if(i===L-1)es=es.filter(e=>e.to[0]===e.to[1]&&e.to[2]===9-a);if(!es.length)break;let e=es[rand(es.length)];qs.push(e.q);s=e.to}
if(qs.length===L){check(a,qs);if(qs.some((q,i)=>q!==(i%2?a:9-a)))mixed++}
}
return {edgeCount,checks,clocks,mixed};
}
console.log(audit());
