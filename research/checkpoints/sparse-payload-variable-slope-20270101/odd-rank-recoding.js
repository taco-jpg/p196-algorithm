// Exact BigInt corroboration, not a Lean proof.
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const step=n=>n+rev(n);
const digits=n=>Array.from(n.toString()).reverse().map(Number);
const val=d=>d.reduceRight((n,x)=>10n*n+BigInt(x),0n);
const fold=(d,e)=>{const a=Array(e).fill(0);d.forEach((x,i)=>a[i%e]+=x);return a};
const rank=e=>10n**BigInt(e)-1n;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const assert=(p,m)=>{if(!p)throw Error(m)};
function check(e,z,xs){
 const f=2*e+1,s=1+2*e*z,w=4*e+s;
 assert(s%f===0,'alignment');
 const b=Array.from({length:2*e},(_,i)=>{let j=i%e,x=xs[Math.floor(j/4)];return i<e?(j%2===0?4:j%4===1?x:2):(j%2===0?5:j%4===1?14-x:2)});
 const q=b.concat(Array(s).fill(0),b.slice().reverse());
 const N=Array(w).fill(-1),done=Array(e).fill(false),k=(w-1)%e;
 for(let j=0;j<e;j++){
  if(done[j])continue;let jj=(k-j+e)%e;done[j]=done[jj]=true;
  if(j===jj){for(let i=j;i<w;i+=e){let h=w-1-i;if(i>h)continue;if(i===h){N[i]=q[i]/2;continue}let a=i===0?2:Math.max(0,q[i]-9);N[i]=a;N[h]=q[i]-a}}
  else{let inds=[];for(let i=j;i<w;i+=e)inds.push(i);let left=9-inds.reduce((n,i)=>n+Math.max(0,q[i]-9),0);
  for(let i of inds){let lo=Math.max(0,q[i]-9),hi=Math.min(9,q[i]),x=lo+Math.min(left,hi-lo);left-=x-lo;N[i]=x;N[w-1-i]=q[i]-x}assert(left===0,'split')}
 }
 const n=val(N),y=step(n),t=step(y),u=step(t),v=step(u),a=step(v);
 assert([n,y,t,u,v,a].every(x=>x!==rev(x)),'safe');
 assert([n,y,t,u,v,a].map(x=>digits(x).length).join()=== [w,w,w,w+1,w+2,w+3].join(),'width');
 assert(n%rank(e)===0n&&y%rank(e)===0n&&t%rank(e)===0n&&u%rank(e)===0n,'old factor');
 assert(gcd(v,rank(e))===99n,'old gcd');
 assert(gcd(u,rank(f))===9n&&v%rank(f)===0n,'birth');
 assert(a%rank(f)!==0n,'next loss');
 let d=digits(u),tf=fold(d,f),te=fold(d,e);
 assert(tf.every((x,j)=>x===(j===0?8:j===f-2?10:9)),'new fold');
 assert(te.every((x,j)=>x===(j===1?28:j===2?17:18)),'old fold');
 let raw=d.map((x,i)=>x+d[d.length-1-i]);
 assert(fold(raw,f).every(x=>x===18),'raw fold');
 const stock=n=>{let D=digits(n),i=Math.floor((D.length-1)/2),j=Math.floor(D.length/2);while(i>=0&&D[i]===0&&D[j]===0){i--;j++}return j-i-1};
 assert([n,y,t,u,v,a].map(stock).join()===[s,s,s,s-1,s-2,s-3].join(),'stock');
 return {n,y,t,u,v,a};
}
function main(){
 let cases=0, example;
 for(let e=8;e<=128;e+=4){let r=e/4;
  for(let z of [1,1+(2*e+1)])for(let j=0;j<12;j++){
   let xs=Array.from({length:r},(_,i)=>[10,12,14][(Math.min(i,r-1-i)*17+j)%3]);let a=check(e,z,xs);cases++;if(e===8&&z===1&&j===1)example=a;
  }
 }
 let exhaust=0;
 for(let e of [8,12,16,20,24]){let r=e/4,h=Math.ceil(r/2);for(let k=0;k<3**h;k++){let p=k, xs=Array(r).fill(0);for(let i=0;i<h;i++){xs[i]=xs[r-1-i]=[10,12,14][p%3];p=Math.floor(p/3)}check(e,1,xs);exhaust++}}
 return {cases,exhaust,example:Object.fromEntries(Object.entries(example).map(([k,v])=>[k,v.toString()]))};
}

console.log(main());
