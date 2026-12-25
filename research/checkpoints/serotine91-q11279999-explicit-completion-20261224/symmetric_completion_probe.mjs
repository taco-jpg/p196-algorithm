import fs from "node:fs";
const probe=function(){
const P=[11,2,7,9,9,9,9],centers=[[]];
for(let c=0;c<=18;c+=2)centers.push([c]);
for(let c=0;c<=18;c++)centers.push([c,c]);
for(let a=0;a<=18;a++)for(let c=0;c<=18;c+=2)centers.push([a,c,a]);
for(let a=0;a<=18;a++)for(let c=0;c<=18;c++)centers.push([a,c,c,a]);
const rev=n=>BigInt(n.toString().split("").reverse().join(""));
const values=centers.map(center=>{
const q=[...P,...center,...P.slice().reverse()],L=q.length,d=Array(L).fill(0);
for(let i=0;i<Math.floor(L/2);i++){d[i]=Math.floor(q[i]/2);d[L-1-i]=q[i]-d[i];}
if(L%2)d[Math.floor(L/2)]=q[Math.floor(L/2)]/2;
const value=ds=>ds.reduce((a,x,i)=>a+BigInt(x)*10n**BigInt(i),0n);
let n=value(d);
if(L%2===0){let found=false;for(let a=2;a<=9&&!found;a++)for(let c=0;c<=2&&!found;c++){const ds=d.slice();ds[0]=a;ds[L-1]=11-a;ds[1]=c;ds[L-2]=2-c;const v=value(ds);if(v%11n===0n){d.splice(0,d.length,...ds);n=v;found=true;}}}
for(let i=0;i<L;i++)if(d[i]+d[L-1-i]!==q[i])throw Error("paired columns mismatch");
const orbit=[n],clock=[];
for(let i=0;i<4;i++){const next=orbit[i]+rev(orbit[i]);clock.push(next.toString().length-orbit[i].toString().length);orbit.push(next);}
return{center,paired_word:q,digits_le:d,n:n.toString(),divisible11:n%11n===0n,orbit:orbit.map(x=>x.toString()),clock,palindrome4:orbit[4]===rev(orbit[4]),matches:clock.join("")==="1000"&&orbit[4]===rev(orbit[4])};});
return{schema:"p196-r91-symmetric-q-tail-micro-v1",status:"COMPUTATIONAL_ONLY",prefix:P,rows:values,summary:{candidates:values.length,matches:values.filter(x=>x.matches).length,mod11_matches:values.filter(x=>x.matches&&x.divisible11).length,clock1000:values.filter(x=>x.clock.join("")==="1000").length,palindrome4:values.filter(x=>x.palindrome4).length}};
};
const output=process.argv[2];if(!output)throw new Error("provide output JSON path");
fs.writeFileSync(output,JSON.stringify(probe())+"\n");
