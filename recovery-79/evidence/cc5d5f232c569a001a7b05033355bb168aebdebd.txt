
const assert=(b,s)=>{if(!b)throw Error(s)};
const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n);
function raw(n){let a=Array.from(String(n),Number),q=[];for(let i=0;i<a.length>>1;i++)q.push(a[i]+a[a.length-1-i]);return{q,c:a.length%2?2*a[a.length>>1]:null,W:a.length}}
const rep=(a,k)=>Array.from({length:k},()=>a).flat(),pal=(a,whole)=>BigInt(a.join('')+(whole?a:a.slice(0,-1)).slice().reverse().join('')),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(k,n,odd){
 let u=[9,5,0,1,0,1].concat(rep([0,1,0,1],k),[0,1,6,5,5,9,9],Array(n).fill(9));
 let p=[5,2,0,1,1,0].concat(rep([0,1,1,0],k),[0,1,4,3,7,9,9],Array(n).fill(9));
 let K=u.length,W=2*K+Number(odd),P=pal(u,odd),Q=pal(p,odd),A=10n*P,B=100n*Q;
 assert(rev(P)===P&&rev(Q)===Q,'literal pal quotients');
 let qa=raw(A),qb=raw(B),sA=[9,14,5,1,1,1].concat(Array(4*k).fill(1),[1,1,7,11,10,14,18],Array(n).fill(18)),sB=[5,2,5,3,1,1].concat(Array(4*k).fill(1),[1,1,4,4,11,12,16],Array(n).fill(18),odd?[18]:[]);
 assert(qa.W===W&&qb.W===W+1&&eq(qa.q,sA)&&eq(qb.q,sB)&&qa.c===(odd?18:null)&&qb.c===(odd?null:18),'true source widths/centers and raw');
 let Y=f(A),Z=f(B),y=raw(Y),z=raw(Z),expected=[10,4,10,6,2,2].concat(Array(4*k).fill(2),[2,2,8,9,3,6,14],Array(n).fill(18),odd?[18]:[]);
 assert(y.W===W+1&&z.W===W+1&&eq(y,z)&&eq(y.q,expected)&&y.c===(odd?null:18),'complete actual G/F folded equality');
 assert(Y!==Z&&f(Y)===f(Z),'distinct first and literal common second');
 for(let v of [A,B,Y,Z,f(Y)])assert(v>0n&&v!==rev(v),'all actual rows safe');
 return{k,n,odd,Awidth:W,Bwidth:W+1,commonWidth:String(f(Y)).length,half:K}
}
const cases=[];
for(let odd of [false,true])for(let [k,n] of [[0,0],[1,0],[0,1],[3,7],[20,2],[2,50],[100,120]])cases.push([k,n,odd]);
console.log(JSON.stringify(cases.map(x=>check(...x))));
