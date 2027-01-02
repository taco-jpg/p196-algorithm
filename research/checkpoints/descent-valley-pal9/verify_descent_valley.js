// Original literal DescentValley role for arbitrary j>=1.
// Numeric words proved by DescentValley.lean for all j.
const rev=x=>BigInt(x.toString().split('').reverse().join(''));
const f=x=>x+rev(x);
const assert=(x,s)=>{if(!x)throw Error(s)};
const X=1000000n;
function val(lo,mid,cap,j){let x=BigInt(cap);for(let i=1;i<j;i++)x=X*x+BigInt(mid);return X*x+BigInt(lo)}
let count=0,columns=0;
for(let j=1;j<=150;j++){
 let U=BigInt('424212'.repeat(j)+'424'),E=BigInt('101001'.repeat(j)+'101');
 let P=BigInt('999'+'811899'.repeat(j-1)+'8118999');
 let N=val(911816,911817,3817,j),F=val(108999,108999,9999,j),Y=val(128998,128997,19997,j),P10=val(189990,189981,99981,j),V=val(308989,308979,109979,j),Q=val(118999,118998,9998,j);
 assert(N===9n*U&&F===99n*E&&P===Q&&P10===10n*P&&V===11n*P,'literal factors');
 assert(P===rev(P)&&U===rev(U),'literal pal quotient');
 assert(f(N)===F&&f(F)===Y&&f(Y)===V&&f(P10)===V,'original commonfuture');
 let rows=[N,F,Y,P10,V],widths=[6*j+4,6*j+4,6*j+5,6*j+5,6*j+6];
 assert(rows.every((x,i)=>x.toString().length===widths[i]&&x!==rev(x)),'widths safety');
 count++;columns+=widths.reduce((a,b)=>a+b,0)
}
console.log({count,columns});
