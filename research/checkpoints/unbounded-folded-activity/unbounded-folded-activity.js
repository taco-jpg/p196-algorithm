'use strict';
const A=(x,m)=>{if(!x)throw Error(m)};
const cols=[];
for(let q=0;q<=18;q++)for(let l=0;l<=1;l++)for(let H=0;H<=1;H++){
 const x=q+l,y=q+H;cols.push({q,l,H,L:Math.floor(x/10),h:Math.floor(y/10),u:x%10,v:y%10});
}
const adjacent=(x,y)=>x.L===y.l&&x.H===y.h;
const extreme=(x,t)=>x.q===t;
let both=0,pairs=0,inherit=0,changes=0,term=0;
for(let x of cols)for(let t of [0,18]){
 if(x.u+x.v!==t)continue;both++;
 if(t===0){if(x.q===0)A(x.l===0&&x.H===0&&x.L===0&&x.h===0,"zero input ports");else A((x.q===9||x.q===10)&&x.L===1&&x.h===1,"zero-emitting active")}
 else {if(x.q===18)A(x.l===1&&x.H===1&&x.L===1&&x.h===1,"high input ports");else A((x.q===8||x.q===9)&&x.L===0&&x.h===0,"nine-emitting active")}
}
for(let x of cols)for(let y of cols)if(adjacent(x,y)){
 pairs++;
 for(let t of [0,18]){
  if(x.u+x.v===t&&y.u+y.v===t)A(extreme(x,t)===extreme(y,t),"adjacent emitting type mismatch");
  if(y.q===t&&y.u+y.v===t&&y.u+x.v===t){inherit++;A(x.q===t,"left G inheritance")}
  if(x.q===t&&x.u+x.v===t&&y.u+x.v===t){inherit++;A(y.q===t,"right G inheritance")}
 }
 if((x.q===0&&y.q===18)||(x.q===18&&y.q===0)){
  changes++;const z=x.q===0?x:y;A(z.u+z.v>=1&&z.u+z.v<=2,"flat extreme boundary");A(y.u+x.v===9,"growth extreme boundary");
 }
 if(x.q===y.q&&(x.q===0||x.q===18)){
  const d=x.q/2,b=d?1:0;
  // A two-cell suffix that reaches a true matching center.
  if(y.L===y.H || y.H===Math.floor((2*d+y.L)/10)){
   // For either matching true terminal equation, the last cell has both incoming carries b.
   term++;A(y.l===b&&y.H===b&&y.u===d&&y.v===d,"matching terminal suffix");
   A((2*d+y.L)%10===d,"matching true center emission");
  }
 }
}
for(let x of cols)if(x.l===0){
 let g=x.h===1;if(g)A(1+x.u>=1&&1+x.u<=10,"growth head");
 else if(x.u+x.v===18)A(x.q===9,"flat high prefix must start active");
}
let rows=0,G=0,F=0,O=0;
function shape(s){const a=[...s].map(Number).reverse(),m=Math.floor(a.length/2),q=Array.from({length:m},(_,i)=>a[i]+a[a.length-1-i]);return {a,m,q,d:a.length%2?a[m]:null}}
for(let n=10;n<=100000;n++){
 let s=String(n),{a,m,q,d}=shape(s),len=a.length,c=[0],out=[];
 for(let i=0;i<len;i++){let v=a[i]+a[len-1-i]+c[i];out[i]=v%10;c[i+1]=Math.floor(v/10)}
 let g=c[len],next=BigInt(n)+BigInt([...s].reverse().join('')),t=shape(String(next));
 A(t.a.length===len+g,"true width");
 A(out.every((v,i)=>v===t.a[i]),"true emitted digits");if(g)A(t.a[len]===1,"true leading carry");
 let u=Array.from({length:m},(_,i)=>out[i]),v=Array.from({length:m},(_,i)=>out[len-1-i]);
 if(!g){F++;A(t.q.every((x,i)=>x===u[i]+v[i]),"flat folded formula");if(d!==null)A(t.d===out[m],"flat center")}
 else{G++;A(t.q[0]===1+u[0],"growth head formula");for(let i=1;i<m;i++)A(t.q[i]===u[i]+v[i-1],"growth ordinary formula");
 if(d===null){A(t.d===v[m-1],"even growth true middle")}
 else{O++;A(t.q[m]===out[m]+v[m-1],"odd growth last pair")}}
 rows++;
}
console.log("PASS local columns",cols.length,"both-extreme",both,"adjacent",pairs,"inherit",inherit,"boundaries",changes,"terminal",term);
console.log("PASS literal diagnostic",rows,"rows",F,"flat",G,"growth",O,"odd growth");
