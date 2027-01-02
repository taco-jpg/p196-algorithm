function research(table,replay){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,11),B=Array.from({length:p},(_,i)=>a.slice(11+i*b,11+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(11+p*b+i*m,11+p*b+(i+1)*m));
 const eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]),rev=x=>x.slice().reverse(),pair=x=>x.map((v,i)=>v+x[x.length-1-i]);
 function norm(x,c=0){let d=[];for(let v of x){let z=v+c;d.push(z%10);c=Math.floor(z/10)}return [d,c]}
 const A=B.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(rev(x))[1]),M=B.map((x,t)=>G[t]?norm(rev(x),R[t])[0].slice(0,1):[]);
 function template(t,q,c){let v=B[t].concat(...Array.from({length:q},()=>W[t]));return v.concat(c,rev(v))}
 function value(x){let n=0n;for(let i=x.length-1;i>=0;i--)n=n*10n+BigInt(x[i]);return n}
 const rv=n=>BigInt(n.toString().split("").reverse().join(""));
 function advance(t,c){let [d,h]=norm(c,A[t]),[e,o]=norm(rev(W[t]),h);if(o!==R[t])throw Error("outlet");let j=(t+1)%8,u=pair(L[t].concat(d,e,M[t])),k=0;while(u.length>=40&&eq(u.slice(0,m),W[j])&&eq(u.slice(-m),rev(W[j]))){u=u.slice(m,-m);k++}return [j,u,k-1]}
 function canonical(t,c){return c.length<40||!eq(c.slice(0,20),W[t])}
 function initial(t){let out=[];for(let h=0;h<2;h++){let [e,o]=norm(rev(W[t]),h);if(o!==R[t])throw Error("outlet");let outer=L[t].map((v,i)=>v+(G[t]?(i===0?M[t][0]:e[m-i]):e[m-1-i]));if(eq(outer,W[(t+1)%8]))out.push([A[t],h,e[0],0]);}return out}
 // state = (left carry, right carry, previous right digit, canonical-prefix mismatch).
 // Required q may be null, in which case all physical output coefficients are allowed.
 function move(t,s,n,i,q,fix=null){let [l,r,v,f]=s,out=[],half=Math.floor(n/2);
   if(i<half){for(let x=0;x<=18;x++){if(fix!==null&&x!==fix)continue;for(let ri=0;ri<2;ri++){let dl=(x+l)%10,dr=(x+ri)%10,lo=Math.floor((x+l)/10);if(Math.floor((x+ri)/10)!==r)continue;let y=dl+(G[t]?v:dr);if(q!==null&&y!==q)continue;out.push({s:[lo,ri,dr,Number(f||(i<20&&x!==W[t][i]))],x,y});}}}
   else if(i===half&&n%2){for(let x=0;x<=18;x+=2){if(fix!==null&&x!==fix)continue;let d=(x+l)%10;if(Math.floor((x+l)/10)!==r)continue;let y=G[t]?d+v:2*d;if(q!==null&&y!==q)continue;out.push({s:[r,r,d,f],x,y});}}
   else if(i===half&&G[t]&&n%2===0){let y=2*v;if(l===r&&fix===null&&(q===null||q===y))out.push({s:[r,r,v,f],x:null,y});}
   return out;
 }
 function accept(s,n){return s[0]===s[1]&&(n<40||s[3]===1)}
 function add(map,key,rec){let old=map.get(key);if(old)old.count+=rec.count;else map.set(key,rec)}
 const key=s=>s.join(",");
 function prefix(t,n){let states=new Map();for(let s of initial(t))add(states,key(s),{s,count:1n,x:[]});for(let i=0;i<20;i++){let next=new Map();for(let v of states.values())for(let u of move(t,v.s,n,i,W[(t+1)%8][i])){if(u.x===null)throw Error("prefix width");add(next,key(u.s),{s:u.s,count:v.count,x:v.x.concat(u.x)});}states=next}return states}
 function halfword(n,h){if(h.length!==Math.ceil(n/2))throw Error("half length");return h.concat(rev(h.slice(0,Math.floor(n/2))))}

 function blocks(t) {
 const j=(t+1)%8,k=(t+2)%8,states=new Map(),id=(a,b)=>key(a)+';'+key(b);
 for(let v of prefix(t,119).values())for(let b of initial(j))add(states,id(v.s,b),{a:v.s,b,count:v.count,x:v.x,y:[]});
 function block(states,kind){
  let i0=kind==='first'?0:20,nY=kind==='tail'?79:200,nX=kind==='tail'?119:240;
  for(let i=0;i<20;i++){let next=new Map();for(let v of states.values())for(let u of move(j,v.b,nY,i0+i,W[k][i]))for(let w of move(t,v.a,nX,20+i0+i,u.x))add(next,id(w.s,u.s),{a:w.s,b:u.s,count:v.count,x:v.x.concat(w.x),y:v.y.concat(u.x)});states=next;}return states;
 }
 let v=block(states,'first');for(let [id,x] of v)if(!x.a[3]||!x.b[3])v.delete(id);
 let w=block(v,'repeat');if(v.size!==w.size||[...v].some(([id,x])=>w.get(id)?.count!==62976n*x.count))throw Error('eigen');
 let start=null,loop=null,tail=null;
 for(let [id,h] of v){let singleton=new Map([[id,{a:h.a,b:h.b,count:1n,x:[],y:[]}]]),u=block(singleton,'repeat').get(id);
 if(!u)continue;
 for(let q of block(singleton,'tail').values()){if(accept(q.a,119)&&accept(q.b,79)){start=h;loop=u;tail=q;break;}}if(start)break;}
 if(!start)throw Error('no loop');
 let rows=[],tests=0;for(let e of [2,3,4,5,10,20,40]){
 let repeat=x=>Array.from({length:e-2},()=>x).flat(),x=halfword(40*e+39,start.x.concat(repeat(loop.x),tail.x)),y=halfword(40*e-1,start.y.concat(repeat(loop.y),tail.y));let [jj,yy,d1]=advance(t,x),[kk,zz,d2]=advance(j,y);
 if(jj!==j||kk!==k||d1!==1||d2!==e||!eq(yy,y)||zz.length||!canonical(t,x)||!canonical(j,y))throw Error('bad');
 let n=value(template(t,1,x));let seed=String(n);if(n===rv(n))throw Error('pal0');n+=rv(n);if(n!==value(template(j,2,y))||n===rv(n))throw Error('pal1');n+=rv(n);if(n!==value(template(k,e+2,[]))||n===rv(n))throw Error('pal2');tests+=2;
 let c=[],q=e+2,phase=k;
 for(let i=0;i<e+1;i++){let d;[phase,c,d]=advance(phase,c);q+=d;if(q<1)throw Error('reserve');n+=rv(n);if(n!==value(template(phase,q,c))||n===rv(n))throw Error('pal later');tests++}
 rows.push({e,seed: e===2?seed:undefined,initialWidth:String(value(template(t,1,x))).length,checkedOrdinaryTransitions:e+3,terminalReserve:q});
 }
 let serial=v=>[...v].map(([id,x])=>[id,String(x.count)]).sort();
 return {t,start:{x:start.x,y:start.y,state:id(start.a,start.b)},loop:{x:loop.x,y:loop.y},tail:{x:tail.x,y:tail.y,state:id(tail.a,tail.b)},vector:serial(v),nextVector:serial(w),rows,tests};
 }
 return [3,5,7].map(blocks);
 }
const fs=require('fs');console.log(JSON.stringify(research(fs.readFileSync(process.argv[2]||"calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl",'utf8'),null),null,2));
