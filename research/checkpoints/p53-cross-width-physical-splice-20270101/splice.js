// Exact mixed-width physical splice experiment, standalone Node.js.
function experiment(trials=25000,seed=196202701) {
 const L=[1,0,0,1,0,1,0,1,1,0,1,0], rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}, R=n=>rng()%n;
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 const ck=(b,msg)=>{if(!b)throw Error(msg)};
 const stats={trials:0,splices:0,spliceControls:0,physicalControls:0,inverse:0,invSuccess:0,max:0,maxByH:{},witness:null,novel:0};
 function step(s,trace=false){
  const {a,t,e}=s,w=a.length-e,p=L[t],g=+(t%4===0);
  if(g&&e&&a[0]!==9)return null;
  let l=p,h=1-p,A=[],B=[],ls=[l],hs=[h];
  // Full normalization obtains both carries at every genuine spatial cut.
  let d=[],c=l,n=2*w+e,carry=[c];
  for(let i=0;i<n;i++){let q=a[i<w?i:i===w&&e?w:n-1-i];let v=q+c;d.push(v%10);c=Math.floor(v/10);carry.push(c)}
  if(c!==h)return null;
  for(let i=0;i<w;i++){A.push(d[i]);B.push(d[n-1-i])}
  let sig=[];
  for(let i=1;i<w;i++)sig[i]=((carry[i]*2+carry[n-i])*11+(g?(e?A[i]:B[i-1])+1:0));
  if(g){if(e)d.shift();else d.push(9*p)}
  const b=d.slice(0,Math.ceil(d.length/2)).map((v,i)=>v+d[d.length-1-i]);
  return {a:b,t:(t+1)%12,e:e^g,sig};
 }
 function inv(s){
  stats.inverse++;
  const t=(s.t+11)%12,g=+(t%4===0),e=s.e^g,w=s.a.length-s.e,p=L[t],b=s.a,a=Array(w+e),dead=new Set();
  function rec(i,l,h,z){
   const id=((i*2+l)*2+h)*11+z+1;if(dead.has(id))return false;
   if(i===w){
    if(!e){if(l===h&&(!g||2*z===b[w]))return true}
    else for(let q=0;q<=18;q+=2){let v=q+l,C=v%10;if(Math.floor(v/10)===h&&(g?C+z===b[w-1]:2*C===b[w])){a[w]=q;return true}}
    dead.add(id);return false;
   }
   const opts=[];
   for(let q=0;q<19;q++){let v=q+l,A=v%10,u=Math.floor(v/10);for(let k=0;k<2;k++){let B=q+k-10*h;if(B<0||B>9)continue;
    if(!g?A+B===b[i]:!e?A+(i?z:9*p)===b[i]:i?A+z===b[i-1]:q===9&&A===9*(1-p))opts.push([q,u,k,B]);}}
   while(opts.length){let j=R(opts.length),o=opts[j];opts[j]=opts[opts.length-1];opts.pop();a[i]=o[0];if(rec(i+1,o[1],o[2],g?o[3]:-1))return true}
   dead.add(id);return false;
  }
  if(!rec(0,p,1-p,-1))return null;
  const x={a,t,e},y=step(x);ck(y&&eq(y.a,b)&&y.e===s.e&&y.t===s.t,"inverse");stats.invSuccess++;return x;
 }
 const H0=[9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10].reverse(),H=[];
 let hh=H0.slice();
 for(let t=0;t<12;t++){H.push(hh);let a=[],b=[],c=0,p=L[t],g=+(t%4===0);for(let q of hh){let v=q+c;a.push(v%10);c=Math.floor(v/10)}ck(c===p,"head low");c=1-p;
  for(let q of hh.slice().reverse()){let v=q+c;b.push(v%10);c=Math.floor(v/10)}ck(c===g,"head high");b.reverse();if(g){ck(b.pop()===9*p,"head growth");b.unshift(1)}hh=a.map((v,i)=>v+b[i]);
 }ck(eq(hh,H0),"head period");
 function full(s,k){let a=H[s.t].concat(Array(k).fill(9),s.a.slice(0,s.a.length-s.e));return a.concat(s.e?[s.a[s.a.length-1]]:[],a.slice().reverse())}
 function physical(x,y){
  let k=1+R(5),q=full(x,k),n=q.length,d=Array(n);
  for(let i=0;i<Math.floor(n/2);i++){d[i]=Math.max(0,q[i]-9);d[n-1-i]=Math.min(9,q[i])}
  if(n%2)d[Math.floor(n/2)]=q[Math.floor(n/2)]/2;
  ck(d[n-1]>0,"leading");
  // actual independent integer operation
  let N=BigInt(d.slice().reverse().join("")),M=N+BigInt(N.toString().split("").reverse().join(""));
  let ms=M.toString();ck(ms!==ms.split("").reverse().join(""),"palindrome");
  let dd=ms.split("").reverse().map(Number),Q=dd.map((v,i)=>v+dd[dd.length-1-i]);
  ck(eq(Q,full(y,k+(x.e&&x.t%4===0?1:0))),"whole integer");stats.physicalControls++;
 }
 function path(s){let a=[s],seen=new Map();for(let j=0;j<240;j++){
   let x=a[j],key=x.t+":"+x.e+":"+x.a.join(",");
   if(seen.has(key)){stats.witness={start:a[seen.get(key)],period:j-seen.get(key),end:x};return a}
   seen.set(key,j);let y=step(x);if(!y)break;x.sig=y.sig;a.push(y)
  }stats.max=Math.max(stats.max,a.length-1);return a}
 const horizons=[4,8,12,16,20,24],bins=new Map(),elite=[],limit=90000;
 function register(a){
  const len=a.length-1,s=a[0],w=s.a.length-s.e;
  if(len>=4){elite.push({s,len});if(elite.length>180){elite.sort((a,b)=>b.len-a.len);elite.length=120}}
  if(bins.size>limit)bins.clear();
  for(const h of horizons){if(len<h)break;for(let i=1;i<w;i++){
   let key=s.t+":"+s.e+":"+h+":"+a.slice(0,h).map(v=>v.sig[i]).join(",");
   let old=bins.get(key);
   if(old&&old.path!==a&&R(4)!==0){
    const k=old.i,b=old.path,ow=b[0].a.length-b[0].e,neww=i+ow-k;
    if(neww>=4&&neww<=64){
     let z={a:s.a.slice(0,i).concat(b[0].a.slice(k)),t:s.t,e:s.e};
     if(!eq(z.a,s.a)&&!eq(z.a,b[0].a)){
      stats.splices++;let c=z;
      for(let j=0;j<=h;j++){
       let expected=a[j].a.slice(0,i).concat(b[j].a.slice(k));ck(eq(c.a,expected),"splice equation");stats.spliceControls++;
       if(j<h){let next=step(c);ck(next,"splice step");if(R(37)===0)physical(c,next);c=next}
      }
      const zz=path(z),life=zz.length-1;stats.maxByH[h]=Math.max(stats.maxByH[h]||0,life);
      if(life>Math.max(len,b.length-1)){stats.novel++;if(life>=4)elite.push({s:z,len:life})}
     }
    }
   }
   if(!old||R(3)===0)bins.set(key,{i,path:a});
  }}
 }
 for(let j=0;j<trials&&!stats.witness;j++){
  stats.trials++;
  let s;
  if(elite.length&&R(4)!==0){let x=elite[R(Math.min(elite.length,120))];s={a:x.s.a.slice(),t:x.s.t,e:x.s.e};if(R(2)===0){
    let k=1+R(3);while(k--){let i=R(s.a.length);s.a[i]=s.e&&i===s.a.length-1?2*R(10):R(19)}
   }else{let k=1+R(12);while(k--){let x=inv(s);if(!x)break;s=x}}
  }else{let w=7+R(34),t=R(12),e=R(2),a=Array.from({length:w},()=>R(19));if(e){a.push(2*R(10));if(t%4===0)a[0]=9}s={a,t,e}}
  let a=path(s);if(a.length>1&&R(5)===0)physical(a[0],a[1]);register(a);
 }
 stats.bins=bins.size;return stats;
}
console.log(JSON.stringify(experiment(Number(process.argv[2]||18000)),null,2));
