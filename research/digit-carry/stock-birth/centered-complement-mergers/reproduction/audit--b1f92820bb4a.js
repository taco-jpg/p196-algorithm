// Exact integer regressions of unrestricted GF merger formulas.
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const step=n=>n+rev(n);
const folded=n=>{const s=n.toString(),h=Math.floor(s.length/2);return {q:Array.from({length:h},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?+s[h]:null}};
const physical=(q,c)=>BigInt(q.map(x=>Math.min(x,9)).join('')+(c===null?'':c)+q.slice().reverse().map(x=>Math.max(x-9,0)).join(''));
const rep=(q,k)=>Array(k).fill(q);
const eq=(n,q,c)=>{let f=folded(n);assert(f.c===c&&JSON.stringify(f.q)===JSON.stringify(q),'folded mismatch '+JSON.stringify({f,q,c}))};
let cases=0,flat=0,growth=0,extra=0,excluded=0,survivor=0;
for(let a=10;a<=18;a++)for(let b=0;b<=8;b++)for(let c=0;c<=4;c++)
for(const K of [1,2,3,8,31,100])for(const J of [1,2,4,9,23]){
 const A=a-9,B=a+b-9,C=b+10,e=+(B>=10),d=+(B>=9);
 const n=physical([a,b,...rep(9,K),14,...rep(9,J)],c);
 const n1=step(n),n2=step(n1);
 eq(n1,[A,B,C,...rep(9,K-1),4,4,...rep(9,J-1),10+2*c],null);
 assert(n1.toString().length===n.toString().length+1,'G width');
 assert(n!==rev(n)&&n1!==rev(n1),'first safety');
 cases++;
 if(a===18){assert(n2.toString().length===n1.toString().length+1,'GG branch');growth++;continue;}
 assert(n2.toString().length===n1.toString().length,'F width');
 eq(n2,[2*A+d,2*B+1-10*(e+d),2*b+e,...rep(9,K+J),4*c+1],null);
 assert(n2!==rev(n2),'F safety');flat++;
 if(a>=15&&b===4&&c===2){
 const R=K+J+2,D=2*A+1,E=2*B-19,n3=step(n2);
 eq(n2,[D,E,...rep(9,R)],null);
 eq(n3,[D-9,D+E-9,E+9,...rep(18,R-1)],9);
 assert(n3.toString().length===n2.toString().length+1&&n3!==rev(n3),'extra G safety');extra++;
 }
 if(a===10&&b===0){
 const n3=step(n2);
 if(c<=2){assert(n3===rev(n3),'excluded center');excluded++;}
 if(c===3){assert(n3!==rev(n3)&&step(n3)===rev(step(n3)),'c3 excluded');excluded++;}
 if(c===4){
 const n4=step(n3),n5=step(n4),n6=step(n5);
 eq(n3,[4,6,1,...rep(9,K+J),15],null);
 eq(n4,[8,12,3,...rep(9,K+J),11],null);
 eq(n5,[17,4,8,...rep(9,K+J),3],null);
 eq(n6,[8,12,12,17,...rep(18,K+J-1),12],3);
 assert([n3,n4,n5,n6].every(x=>x!==rev(x)),'c4 survival');survivor++;
 }
 }
}
console.log({cases,flat,growth,extra,excluded,survivor});
