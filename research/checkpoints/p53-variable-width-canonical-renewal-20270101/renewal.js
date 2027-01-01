function run(trials=30000,seed=1960127){
 const L=[1,0,0,1,0,1,0,1,1,0,1,0], H0=[9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10].reverse(),H=[];
 const R=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}, eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]),ck=(x,msg)=>{if(!x)throw Error(msg)};
 const stats={trials:0,steps:0,inverse:0,inverseSuccess:0,controls:0,growthOddNon9:0,trimFlat:0,max:0,maxWidth:0,return24:0,positiveGainReturns:0,witness:null,best:null};
 let hh=H0;
 for(let t=0;t<12;t++){H.push(hh);let a=[],b=[],c=0,p=L[t],g=+(t%4===0);for(let q of hh){let v=q+c;a.push(v%10);c=Math.floor(v/10)}ck(c===p,"head low");c=1-p;for(let q of hh.slice().reverse()){let v=q+c;b.push(v%10);c=Math.floor(v/10)}ck(c===g,"head high");b.reverse();if(g){ck(b.pop()===9*p,"head growth");b.unshift(1)}hh=a.map((v,i)=>v+b[i])}ck(eq(hh,H0),"head period");
 function canon(a,e){let r=0;while(r<a.length-e&&a[r]===9)r++;return {a:a.slice(r),r}}
 function step(s,count=false){let {a,t,e}=s,w=a.length-e,n=2*w+e,p=L[t],g=+(t%4===0),c=p,d=[];if(n===0)return null;
  for(let i=0;i<n;i++){let q=a[i<w?i:i===w&&e?w:n-1-i],v=q+c;d.push(v%10);c=Math.floor(v/10)}if(c!==1-p)return null;
  if(g)d.push(9*p);
  let b=d.slice(0,Math.ceil(d.length/2)).map((v,i)=>v+d[d.length-1-i]),z=canon(b,e^g);
  if(count){stats.steps++;if(g&&e&&a[0]!==9)stats.growthOddNon9++;if(!g)stats.trimFlat+=z.r;stats.maxWidth=Math.max(stats.maxWidth,z.a.length-(e^g))}
  return {a:z.a,t:(t+1)%12,e:e^g,r:z.r};
 }
 function full(s,k){let a=H[s.t].concat(Array(k).fill(9),s.a.slice(0,s.a.length-s.e));return a.concat(s.e?[s.a[s.a.length-1]]:[],a.slice().reverse())}
 function physical(s,y){let k=1+R(5),q=full(s,k),n=q.length,d=Array(n);for(let i=0;i<Math.floor(n/2);i++){d[i]=Math.max(0,q[i]-9);d[n-1-i]=Math.min(9,q[i])}if(n%2)d[Math.floor(n/2)]=q[Math.floor(n/2)]/2;ck(d[n-1]>0,"leading");
  let N=BigInt(d.slice().reverse().join("")),M=N+BigInt(N.toString().split("").reverse().join("")),ms=M.toString(),dd=ms.split("").reverse().map(Number),Q=dd.map((v,i)=>v+dd[dd.length-1-i]);ck(ms!==ms.split("").reverse().join(""),"palindrome");ck(eq(Q,full(y,k+y.r)),"physical");stats.controls++}
 function inv(s){stats.inverse++;let t=(s.t+11)%12,g=+(t%4===0),e=s.e^g,p=L[t];let pads=[0,1,2,3];for(let i=pads.length-1;i>0;i--){let j=R(i+1);[pads[i],pads[j]]=[pads[j],pads[i]]}
  for(let pad of pads){let b=Array(pad).fill(9).concat(s.a),w=b.length-s.e-(g&&e?1:0);if(w<0||2*w+e===0)continue;let a=Array(w+e),dead=new Set();
   function rec(i,l,h,z){let key=(((i*2+l)*2+h)*11+z);if(dead.has(key))return false;
    if(i===w){if(!e){if(l===h&&(!g||2*z===b[w]))return true}else for(let q=0;q<=18;q+=2){let v=q+l,C=v%10;if(Math.floor(v/10)===h&&(g?C+z===b[w]:2*C===b[w])){a[w]=q;return true}}dead.add(key);return false}
    let opts=[];for(let q=0;q<=18;q++){let v=q+l,A=v%10,u=Math.floor(v/10);for(let k=0;k<2;k++){let B=q+k-10*h;if(B>=0&&B<=9&&(!g?A+B===b[i]:A+z===b[i]))opts.push([q,u,k,B])}}
    while(opts.length){let j=R(opts.length),o=opts[j];opts[j]=opts[opts.length-1];opts.pop();a[i]=o[0];if(rec(i+1,o[1],o[2],g?o[3]:0))return true}dead.add(key);return false}
   if(rec(0,p,1-p,g?9*p:0)){let x={a:canon(a,e).a,t,e},y=step(x);ck(y&&eq(y.a,s.a)&&y.e===s.e&&y.t===s.t,"inverse replay");stats.inverseSuccess++;return x}
  }return null
 }
 function path(s){let seen=new Map(),states=[],gain=0,x=s;for(let j=0;j<=600;j++){let key=x.t+":"+x.e+":"+x.a.join(",");if(seen.has(key)){let old=seen.get(key);stats.witness={start:states[old.j],period:j-old.j,gain:gain-old.gain};return states}
   seen.set(key,{j,gain});states.push(x);if(j>=24&&j%24===0){stats.return24++;if(gain>0)stats.positiveGainReturns++}
   let y=step(x,true);if(!y)break;if(R(31)===0)physical(x,y);gain+=y.r;x=y;
  }if(states.length-1>stats.max){stats.max=states.length-1;stats.best={seed:s,end:states[states.length-1],gain}}return states}
 let elite=[],keys=new Set();
 function register(s,len){if(len<6)return;let key=s.t+":"+s.e+":"+s.a.join(",");if(keys.has(key))return;elite.push({s,len,key});keys.add(key);if(elite.length>220){elite.sort((a,b)=>b.len-a.len);for(let x of elite.slice(140))keys.delete(x.key);elite.length=140}}
 for(let j=0;j<trials&&!stats.witness;j++){stats.trials++;let s;if(elite.length&&R(5)!==0){let x=elite[R(elite.length)];s={a:x.s.a.slice(),t:x.s.t,e:x.s.e};if(R(3)===0){let k=1+R(15);while(k--){let y=inv(s);if(!y)break;s=y}}else{let k=1+R(3);while(k--){let w=s.a.length-s.e;if(w===0||R(5)===0)s.a.splice(R(w+1),0,R(19));else if(w>1&&R(7)===0)s.a.splice(R(w),1);else{let i=R(s.a.length);s.a[i]=s.e&&i===s.a.length-1?2*R(10):R(19)}}s.a=canon(s.a,s.e).a}}
  else{let w=3+R(45),t=R(12),e=R(2),a=Array.from({length:w},()=>R(19));if(e)a.push(2*R(10));s={a:canon(a,e).a,t,e}}
  let p=path(s);register(s,p.length-1);if(p.length>20&&R(5)===0){let i=R(Math.min(8,p.length-1));register(p[i],p.length-1-i)}
 }return stats
}
console.log(JSON.stringify(run(Number(process.argv[2]||30000)),null,2));
