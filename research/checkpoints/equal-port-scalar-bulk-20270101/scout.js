// Equal-port scalar bulk, exact ordinary coefficient head dynamics. Node >=18.
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function norm(a,c){const d=[];for(const q of a){let x=q+c;d.push(x%10);c=+(x>=10)}return[d,c]}
function step(H,q){
 const p=+(q>=10),s=(q+p)%10,Q=2*s;
 const [a,l]=norm(H,0);if(l!==p)return null;
 const [bb,g]=norm(H.slice().reverse(),p),b=bb.reverse();
 if(g){a.push(s);b.unshift(1)}
 const safe=!eq(a,b);
 const next=a.map((x,i)=>x+b[i]);while(next.at(-1)===Q)next.pop();
 if(!next.length||!next[0])return {safe:false};
 return {H:next,q:Q,g,safe};
}
const row=(H,q,m)=>H.concat(Array(m).fill(q),H.slice().reverse());
const value=d=>BigInt(d.slice().reverse().join(''));
function control(H,q,x,m){
 const [a,g]=norm(row(H,q,m),0);if(g)a.push(g);
 const N=value(a),R=BigInt(N.toString().split('').reverse().join(''));
 const m2=m+x.g+2*(H.length-x.H.length);
 if(m2<1)return false;
 const [b,h]=norm(row(x.H,x.q,m2),0);if(h)b.push(h);
 if(value(b)!==N+R||x.safe!==(N!==R)||g!==x.g)throw Error('physical mismatch');
 return true;
}
let seed=91027;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
let stats={exhaustive:0,sampled:0,steps:0,fail:0,pal:0,cut:0,cycles:0,controls:0,max:0,best:null,witness:null};
function run(H,q,limit=120){
 const start=H.slice(),root=q;const seen=new Map();
 for(let t=0;t<limit;t++){
  const key=q+':'+H.join(',');if(seen.has(key)){stats.cycles++;stats.witness={start,root,cycleStart:seen.get(key),period:t-seen.get(key),H,q};return}
  seen.set(key,t);const x=step(H,q);if(!x){stats.fail++;return}if(!x.safe){stats.pal++;return}
  stats.steps++;if(stats.controls<20000&&control(H,q,x,2*H.length+9))stats.controls++;
  if(t+1>stats.max){stats.max=t+1;stats.best={start,root,H:x.H,q:x.q}}
  H=x.H;q=x.q;if(H.length>180){stats.cut++;return}
 }stats.cut++;
}
function enumerate(a,n){
 if(a.length===n){for(let q=0;q<=18;q+=2){if(a.at(-1)===q)continue;stats.exhaustive++;run(a,q);if(stats.witness)return}return}
 for(let i=a.length?0:1;i<19;i++){enumerate(a.concat(i),n);if(stats.witness)return}
}
function main(){for(let n=1;n<=4;n++){enumerate([],n);if(stats.witness)return stats}
 for(let k=0;k<250000;k++){let n=5+rnd(80),a=Array.from({length:n},()=>rnd(19));a[0]=1+rnd(18);let q=2*rnd(10);while(a.at(-1)===q)a.pop();if(!a.length)continue;stats.sampled++;run(a,q);if(stats.witness)break}
 return stats}
console.log(JSON.stringify(main(),null,2));