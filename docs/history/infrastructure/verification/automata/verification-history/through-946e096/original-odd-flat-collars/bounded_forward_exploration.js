
function full(w) { return [...w.pairs,...(w.center===null?[]:[w.center]),...[...w.pairs].reverse()]; }
function step(w) {
 const q=full(w),d=[];let carry=0;
 for(const x of q){const z=x+carry;d.push(z%10);carry=Math.floor(z/10);}
 if(carry)d.push(carry);
 const out=d.map((x,i)=>x+d[d.length-1-i]),n=Math.floor(out.length/2);
 return {pairs:out.slice(0,n),center:out.length%2?out[n]:null};
}
function residue(w){let z=0;for(const x of full(w).reverse())z=(10*z+x)%33;return z;}
function bad(w){const q=full(w);return q.every(x=>x<=9)||(q[0]===11&&q.every(x=>x===0||x===11));}
function evenNear(w){return w.center===null&&w.pairs.length>=3&&w.pairs.slice(1,-1).every(x=>x===18);}
function oddFlat(a,b,c,m){return {pairs:[a,...Array(m-2).fill(9),b],center:c};}
function explore(a,b,c,m,budget){
 let w=oddFlat(a,b,c,m);const r=residue(w);
 if(r!==11&&r!==22)return null;
 const prefix=[w];
 for(let t=0;t<=budget;t++){
  if(bad(w)||evenNear(w))return {a,b,c,m,residue:r,status:bad(w)?"FINITE_BAD":"EVEN_NEAR_FULL18",steps:t,terminal:w,prefix:prefix.slice(0,5)};
  if(t===budget)return {a,b,c,m,residue:r,status:"UNRESOLVED_BOUNDED",steps:t,terminal:w,prefix:prefix.slice(0,5)};
  w=step(w);if(prefix.length<5)prefix.push(w);
 }
}
