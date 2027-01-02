// Standalone V8/Node literal checker. Finite verification supports the analytic theorem, not recurrence.
const x=10n, R=n=>BigInt([...String(n)].reverse().join("")), f=n=>n+R(n);
const assert=(b,msg)=>{if(!b) throw Error(msg)};
let cases=0, rows=0, columns=0;
function check(str) {
 const m=str.length, r=str.match(/^1+/)[0].length, J=m-r, B=BigInt(str), rev=R(B); 
 const U=BigInt("1".repeat(r)), H=U*x**BigInt(m+1-r), X=x**BigInt(m);
 const E=[4n*B+6n*rev,8n*B+2n*rev,6n*B+4n*rev+H,-34n*B+44n*rev+11n*H-U,31n*B+87n*rev+12n*H-2n*U-X];
 const bits=[...str].reverse().map(Number), rb=bits.map(v=>1-v);
 const get=(a,i)=>i>=0&&i<a.length?a[i]:0;
 const p=(a,i)=>a===bits?get(bits,i):get(rb,i);
 const e=(t,i)=>{
   if(t===0)return 4*get(bits,i)+6*get(rb,i);
   const h=j=>j>=J+1&&j<=m?1:0, u=j=>j>=0&&j<r?1:0;
   const z=j=>get(bits,j)-get(rb,j);
   if(t===1)return get(bits,i-1)-2*z(i);
   if(t===2)return get(bits,i-1)-4*z(i)+h(i);
   return get(bits,i-1)-4*(z(i)+z(i-1))+h(i)+h(i-1)-u(i)
 };
 const expectedBeta=(t,i)=>{
   if(t===0)return get(rb,i);
   if(t===1||t===2)return get(bits,i-2)+(i<r?1:0);
   return get(rb,i)+get(rb,i-1)-get(rb,i-2)-(i===1?1:0)+(i>=J+3&&i<=m+2?1:0)
 };
 assert(rev+B===BigInt("1".repeat(m)),"anti");
 assert(str.match(/(0+|1+)/g).length>=4&&str.match(/(0+|1+)/g).every(s=>s.length>=3),"runs");
 let n=99n*E[0];
 for(let t=0;t<5;t++){
   assert(n===99n*E[t],"E"+t);
   assert(String(n).length===m+[2,2,3,3,4][t],"width"+t);
   assert(n!==R(n),"pal"+t);
   rows++;
   if(t===4)break;
   const len=m+[0,1,1,2][t], d=len+1;
   let beta=0, val=0n, Bstar=0n;
   for(let i=0;i<=d;i++){
     const q=e(t,i-2)-e(t,i);
     const b=-Math.floor((q-beta)/10), digit=q-beta+10*b;
     assert(digit>=0&&digit<=9,"digit");
     assert(b===expectedBeta(t,i),"beta "+t+" "+i+" "+str+" got "+b);
     val+=BigInt(digit)*x**BigInt(i);
     if(i<d)Bstar+=BigInt(b)*x**BigInt(d-1-i);
     beta=b;columns++;
   }
   assert(val===n,"signed norm");
   const re=Array.from({length:len},(_,i)=>BigInt(e(t,i))*x**BigInt(len-1-i)).reduce((a,b)=>a+b,0n);
   const pad=99n*(Bstar-re), drop=t===1||t===3;
   assert(pad===R(n)*(drop?10n:1n),"true rev");
   n=f(n);
 }
 cases++;
}
function anti(half){return half+[...half].reverse().map(x=>x==="1"?"0":"1").join("")}
for(let a=3;a<=12;a++)for(let b=3;b<=10;b++)for(let c=3;c<=8;c++)check(anti("1".repeat(a)+"0".repeat(b)+"1".repeat(c)));
for(let j=0;j<64;j++){let h="1".repeat(3+j%5);for(let k=0;k<5;k++)h+=(k%2?"1":"0").repeat(3+((j>>k)&1));check(anti(h))}
check(anti("1".repeat(20)+"0".repeat(70)+"1".repeat(100)+"0".repeat(40)+"1".repeat(8)));
console.log({status:"PASS",cases,rows,columns});