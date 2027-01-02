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
 // Exact product of two inverse transducers, sharing every coefficient of the intermediate centre.
 function double(t,z){let j=(t+1)%8,k=(t+2)%8,nY=z.length+40-G[j],nX=nY+40-G[t],sY=Math.ceil(nY/2),qB=i=>i<20?W[k][i]:z[i-20];
   if(!canonical(k,z))throw Error("noncanonical target");
   let states=new Map();for(let v of prefix(t,nX).values())for(let s of initial(j))add(states,key(v.s)+";"+key(s),{a:v.s,b:s,count:v.count,x:v.x,y:[]});
   let frontier=[states.size];
   for(let i=0;i<sY;i++){let next=new Map();for(let v of states.values())for(let u of move(j,v.b,nY,i,qB(i)))for(let w of move(t,v.a,nX,20+i,u.x)){
     if(u.x===null)throw Error("B source absent");add(next,key(w.s)+";"+key(u.s),{a:w.s,b:u.s,count:v.count,x:w.x===null?v.x:v.x.concat(w.x),y:v.y.concat(u.x)});
   }states=next;frontier.push(states.size);if(!states.size)break}
   let total=0n,sample=null;
   if(frontier.length===sY+1)for(let v of states.values()){
     if(!accept(v.a,nX))continue;
     const bs=(nY%2===0&&G[j])?move(j,v.b,nY,sY,qB(sY)).map(u=>u.s):[v.b];
     for(let b of bs){if(!accept(b,nY))continue;total+=v.count;if(!sample){let x=halfword(nX,v.x),y=halfword(nY,v.y);let [jj,yy,d1]=advance(t,x),[kk,zz,d2]=advance(j,y);if(jj!==j||kk!==k||d1!==1||d2!==1||!eq(yy,y)||!eq(zz,z)||!canonical(t,x)||!canonical(j,y))throw Error("product failure");sample={t,x,j,y,k,z};}}
   }
   return {count:total,sample,frontier};
 }
 // Prefix necessary for all nY>=41: nX>=80, so both consume 20 genuine pairs.
 function universalPrefix(t){let j=(t+1)%8,k=(t+2)%8,states=new Map();for(let v of prefix(t,82).values())for(let s of initial(j))add(states,key(v.s)+";"+key(s),{a:v.s,b:s,count:v.count,x:[],y:[]});let hist=[states.size];
   for(let i=0;i<20;i++){let next=new Map();for(let v of states.values())for(let u of move(j,v.b,42,i,W[k][i]))for(let w of move(t,v.a,82,20+i,u.x)){
      // nY>=41 makes y canonical iff some outer 20 coefficient differs from W[j].
      add(next,key(w.s)+";"+key(u.s),{a:w.s,b:u.s,count:v.count,x:[],y:[]});
   }states=next;hist.push(states.size)}
   let count=0n,validStates=0;for(let v of states.values())if(v.a[3]&&v.b[3]){count+=v.count;validStates++}
   return {phase:t,frontier:hist,canonicalStates:validStates,canonicalPrefixHistories:String(count)};
 }
 function* cores(n){if(n===0){yield [];return}if(n===1){for(let x=0;x<=18;x+=2)yield [x];return}for(let c of cores(n-2))for(let x=0;x<=18;x++)yield [x,...c,x]}
 let universals=Array.from({length:8},(_,t)=>universalPrefix(t)),rows=[],samples=[],tests=0,positive=0,checks=0,max=0,cycles=[];
 function test(t,z,tag){
   let {count,sample,frontier}=double(t,z);tests++;if(!sample){if(count!==0n)throw Error("count no sample");return {t,z,tag,count:String(count),frontier};}
   positive++;let {x,j,y,k}=sample;
   let raw=template(t,3,x),n=value(raw);for(let [phase,q,c] of [[j,4,y],[k,5,z]]){if(n===rv(n))throw Error("palindrome");n+=rv(n);if(n!==value(template(phase,q,c)))throw Error("integer mismatch");checks++}
   let c=z,g=2,high=2,t2=k,seen=new Map(),gainTimes=[1,2],min=0;
   for(let i=2;i<=162;i++){let id=t2+":"+c.join(",");if(seen.has(id)){let old=seen.get(id),T=i-old.i,e=g-old.g;if(T!==80*e||e<=0)throw Error("cycle accounting");cycles.push({phase:t2,centre:c,T,e});break}seen.set(id,{i,g});if(i===162||c.length>600)break;let dg;[t2,c,dg]=advance(t2,c);g+=dg;high=Math.max(high,g);min=Math.min(min,g);if(dg>0)gainTimes.push(i+1);}
   max=Math.max(max,high);let record={...sample,count:String(count),tag,gainTimes,maximumCumulativeGain:high,finalGain:g,minimumCumulativeGain:min,finalWidth:c.length};samples.push(record);
   return {t,z,tag,count:String(count),frontier};
 }
 // All true centres of width 0..3, plus every concrete prior double-gain target.
 for(let t=0;t<8;t++)for(let n=0;n<=3;n++)for(let z of cores(n))rows.push(test(t,z,"short-exhaustive"));
 for(let r of replay.result){let t=(r.targetPhase+6)%8;rows.push(test(t,r.target,"prior-double-gain-target"))}
 // If the product admits positive prefixes, also test a deterministic finite random sample of larger targets.
 let seed=34897;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 for(let r of universals)if(r.canonicalStates){for(let n=4;n<=20;n++)for(let a=0;a<25;a++){let h=Array.from({length:Math.floor(n/2)},()=>rng(19));if(n%2)h.push(2*rng(10));let z=halfword(n,h);rows.push(test(r.phase,z,"larger-sample"));}}
 return {universals,tests,positive,checks,max,cycles,rows,samples};
}
const fs=require('fs');console.log(JSON.stringify(research(fs.readFileSync(process.argv[2]||"calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl",'utf8'),JSON.parse(fs.readFileSync(process.argv[3]||"research/checkpoints/rec0-shortcore-composition-20270101/replay.json",'utf8'))),null,2));
