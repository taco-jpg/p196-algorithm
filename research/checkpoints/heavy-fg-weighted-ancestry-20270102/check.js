// Literal check of the selected width-boundary family, not an orbit search.
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const step=n=>n+rev(n);
function fold(n) {
 const s=n.toString(), q=[];
 for(let i=0;i<Math.floor(s.length/2);i++)q.push(+s[i]+ +s[s.length-1-i]);
 return [q,s.length%2 ? 2*+s[s.length>>1]:null];
}
function realize(q,mode) {
 const lo=q.map((x,i)=>{
   let a=Math.max(0,x-9),b=Math.min(x,9);
   return mode===0?a:mode===1?b:(i%2?a:b)
 });
 return BigInt(q.map((x,i)=>x-lo[i]).join('')+'8'+lo.reverse().join(''));
}
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify([a,b]))}
let cases=0;
for(let r=0;r<=5;r++)for(let i=0;i<(1<<r);i++) {
 let U=[],V=[];
 for(let j=0;j<r;j++){let b=(i>>j)&1;U.push(...(b?[14,9,4,9]:[9,9,9,9]));V.push(...(b?[4,4,14,14]:[9,9,9,9]))}
 const rows=[
 [[10,7,9,...U,14,9,4],16],
 [[1,8,17,...V,4,4,14,11],null],
 [[2,17,14,...Array(4*r).fill(9),9,9,9,4],null],
 [[5,15,...Array(4*r+5).fill(9)],null],
 [[11,11,...Array(4*r+5).fill(0)],null]];
 for(let mode=0;mode<3;mode++){
   let n=realize(rows[0][0],mode);
   if(n%11n!==0n)throw Error('mod11');
   for(let j=0;j<5;j++){
     eq(fold(n),rows[j]);
     if(n.toString().length!==8*r+13+(j>0?1:0)||n===rev(n))throw Error('width/safety');
     n=step(n);
   }
   if(n!==121n*(10n**BigInt(8*r+12)+1n)||n!==rev(n)||n.toString().length!==8*r+15)throw Error('terminal');
   cases++;
 }
}
console.log('selected exact width-entry overlaps verified:',cases);
