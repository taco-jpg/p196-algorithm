// Exact finite carry-set closure, no external dependencies.
function audit(){
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 const keys=S=>[...S.keys()].sort().join(";");
 function advance(S,t,mode){
  const T=new Map();
  for(const [k,word] of S){const [l,h,a,b,z]=k.split(",").map(Number);
   for(let q=0;q<=18;q++)for(let H=0;H<=1;H++)for(let B=0;B<=1;B++){
    if(word.length===0&&q===0)continue;
    if(Math.floor((q+H)/10)!==h)continue;
    const d=(q+l)%10,e=(q+H)%10;
    const w=mode==="FG"?d+e:z+d;
    if(Math.floor((w+B)/10)!==b)continue;
    const u=(w+a)%10,v=(w+B)%10;
    if((mode==="FG"?z+u:u+v)!==t)continue;
    const next=[Math.floor((q+l)/10),H,Math.floor((w+a)/10),B,mode==="FG"?v:e].join(",");
    T.set(next,[...word,q]);
   }
  }return T;
 }
 function accept(k,mode){
  const [l,h,a,b,z]=k.split(",").map(Number);
  if(mode==="FG")return l===0&&h===1&&b===1&&z+6+a===9;
  const w=z+8+l,B=Math.floor((w+a)/10);
  return h===1&&Math.floor((w+B)/10)===b&&(w+a)%10+(w+B)%10===9;
 }
 const rev=n=>BigInt([...String(n)].reverse().join(""));
 const step=n=>n+rev(n);
 const folded=n=>{const s=String(n);return Array.from({length:Math.floor(s.length/2)},(_,i)=>+s[i]+ +s[s.length-1-i]);};
 const stock=n=>{const s=String(n),m=Math.floor(s.length/2),p=s.length%2;if(p&&s[m]!=="9")return 0;let j=0;while(j<m&&s[m-1-j]==="9"&&s[m+p+j]==="9")j++;return 2*j+p;};
 const realize=q=>BigInt(q.map(x=>Math.min(9,x)).join("")+"9"+[...q].reverse().map(x=>Math.max(0,x-9)).join(""));
 const result={};
 for(const mode of ["FG","GF"]){
  let S=new Map([[mode==="FG"?"0,0,0,1,1":"0,1,0,0,1",[]]]);
  for(const t of [8,10,4])S=advance(S,t,mode);
  const seen=new Map(),rows=[];let i=0;
  for(;;i++){
   const good=[...S.entries()].filter(([k])=>accept(k,mode));
   rows.push([i,S.size,good.length]);
   if(seen.has(keys(S)))break;
   seen.set(keys(S),i);
   S=advance(S,9,mode);
  }
  const start=seen.get(keys(S));
  check(mode==="FG"?start===1&&i===3:start===5&&i===7,"unexpected period");
  check(rows.every(([k,n,c])=>mode==="FG"?Boolean(c)===(k%2===0):c===0),"acceptance pattern");
  result[mode]={rows,repeat:[start,i]};
  S=new Map([[mode==="FG"?"0,0,0,1,1":"0,1,0,0,1",[]]]);
  for(const t of [8,10,4])S=advance(S,t,mode);
  let witnesses=0;
  for(let r=1;r<=80;r++){
   const good=[...S.entries()].filter(([k])=>accept(k,mode));
   check(Boolean(good.length)===(mode==="FG"&&r%2===1),"rank parity");
   for(const [,q] of good){
    const n=realize(q),w=step(n),y=step(w),x=step(y);
    check(stock(n)===1&&stock(w)===0,"contact stock");
    check(String(w).length-String(n).length===(mode==="FG"?0:1),"first width");
    check(String(y).length-String(w).length===(mode==="FG"?1:0),"second width");
    check(folded(y).join(",")===[8,10,4,...Array(r).fill(9)].join(","),"target folded");
    check(String(x)==="904"+"9".repeat(2*r)+"508","literal return");
    witnesses++;
   }
   S=advance(S,9,mode);
  }
  result[mode].witnesses=witnesses;
 }
 return result;
}
console.log(JSON.stringify(audit(),null,2));
