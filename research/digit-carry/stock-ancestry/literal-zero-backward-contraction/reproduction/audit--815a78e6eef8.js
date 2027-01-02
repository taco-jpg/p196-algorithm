// Exact carry and original integer regression; no external libraries.
const edges=(l,v,pred)=>{let out=[];for(let q=0;q<=18;q++)for(let k=0;k<=1;k++){const u=Math.floor((q+l)/10),vv=Math.floor((q+k)/10),x=(q+l)%10,y=(q+k)%10;if(vv===v&&pred(x,y))out.push({q,k,u,x,y,l,v})}return out};
let total=0, centerControls=0;
for(let L=2;L<=32;L++){
 let paths=[];
 for(let l=0;l<=1;l++)for(let v=0;v<=1;v++)paths.push({l,v,es:[]});
 for(let i=0;i<=L;i++){
  let p=i===0?(x,y)=>y===0:i===L?(x,y)=>x===0:(x,y)=>x===0&&y===0;
  paths=paths.flatMap(t=>edges(t.l,t.v,p).map(e=>({l:e.u,v:e.k,es:[...t.es,e]})));
 }
 const patterns=[...new Set(paths.map(t=>t.es.map(e=>e.q).join(",")))];
 const expected=[Array(L+1).fill(0).join(","),Array(L+1).fill(9).join(",")]; if(L===2)expected.push("9,10,9");
 if(patterns.length!==expected.length||patterns.some(p=>!expected.includes(p)))throw Error("pattern");
 for(const t of paths){if(t.l===t.v){if(t.es.at(-1).y!==0)throw Error("even source center");centerControls++}}
 let mid=[];
 for(let l=0;l<=1;l++)for(let v=0;v<=1;v++)mid.push({l,v,es:[]});
 for(let i=0;i<L;i++){let p=i===0?(x,y)=>y===0:(x,y)=>x===0&&y===0;mid=mid.flatMap(t=>edges(t.l,t.v,p).map(e=>({l:e.u,v:e.k,es:[...t.es,e]})))}
 for(const t of mid)for(let c=0;c<=9;c++)if(2*c+t.l===10*t.v){if(c!==0||t.es.some(e=>e.q!==0))throw Error("odd center");centerControls++}
 total+=paths.length;
}
console.log({total,centerControls});
let seed=8123;const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
let inputs=0,growth=0,windows=0,flat=0,even=0,odd=0,anomaly=0;
for(let z=0;z<12000;z++){
 let q=[1+rnd(18),rnd(19),rnd(19)],b=rnd(2)?9:0,L=2+rnd(25);
 if(z%4===0)q.push(9,10,9);else q.push(...Array(L).fill(b));
 if(z%3!==0)q.push(rnd(19),rnd(19));
 let c=z%2?rnd(10):null;
 let left=q.map(x=>Math.min(x,9)).join(""),right=q.map(x=>Math.max(0,x-9)).reverse().join("");
 let s=left+(c===null?"":c)+right,n=BigInt(s),r=BigInt([...s].reverse().join("")),t=String(n+r),h=Math.floor(t.length/2),g=t.length-s.length;inputs++;growth+=g;
 for(let i=0;i<h;i++){
  if(t[i]!=="0"||t[t.length-1-i]!=="0")continue;
  let j=i;while(j<h&&t[j]==="0"&&t[t.length-1-j]==="0")j++;
  let m=j-i;if(m>=2){windows++;
   if(g===0){const a=q.slice(i,j);if(!(a.every(x=>x===0)||a.every(x=>x===9)))throw Error("flat");flat++}
   else if(j<=q.length){let a=q.slice(i-1,j);if(a.length!==m+1)throw Error("length");if(!(a.every(x=>x===0)||a.every(x=>x===9)||(m===2&&a.join(",")==="9,10,9")))throw Error("growth");if(a.join(",")==="9,10,9")anomaly++;if(j===h&&c===null){if(t[h]!=="0")throw Error("center");even++}}
   else{if(c!==0||!q.slice(i-1).every(x=>x===0))throw Error("odd");odd++}
  }i=j-1;
 }
}
console.log({inputs,growth,windows,flat,even,odd,anomaly});
