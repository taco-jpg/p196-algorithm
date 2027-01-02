// Node.js 18+; exact safe-integer affine arithmetic, BigInt controls.
function experiment(){
const P=Array.from('15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>',c=>c.charCodeAt(0)-48);
const W=Array.from('4528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=A',c=>c.charCodeAt(0)-48);
const check=(b,m)=>{if(!b)throw Error(m)};
function push(r,x,a,b=0){if(r.length&&r[r.length-1][0]===x){r[r.length-1][1]+=a;r[r.length-1][2]+=b}else r.push([x,a,b]);}
function init(params,center){let h=[];for(let [u,v,y,z] of params){for(let x of P)push(h,x,1);push(h,9,u);for(let x of W)push(h,x,1);push(h,18,v);for(let x of [...W].reverse())push(h,x,1);push(h,9,y);for(let x of W)push(h,18-x,1);push(h,0,z)}let q=[];for(let [x,a] of h)push(q,x,a);for(let x of center)push(q,x,1);for(let [x,a] of [...h].reverse())push(q,x,a);return q}
function step(q,req=()=>{}){let d=[],c=0;for(let [x,a,b] of q){check(a>0,"positive");let v=x+c;push(d,v%10,1);c=Math.floor(v/10);if(a===1)req(a-1,b,true);else{req(a-2,b,false);v=x+c;check(Math.floor(v/10)===c,"carry");push(d,v%10,a-1,b)}}if(c)push(d,c,1);
let pal=true;for(let i=0;i<d.length;i++){let [x,a,b]=d[i],[y,e,f]=d[d.length-1-i];if(x!==y){pal=false;break}if(a!==e){let s=Math.sign(a-e);req(s*(a-e)-1,s*(b-f),false);pal=false;break}}
let r=[],i=0,j=d.length-1,a=d[i][1],b=d[i][2],e=d[j][1],f=d[j][2];while(i<d.length&&j>=0){let x=d[i][0]+d[j][0];if(a===e){req(a-e,b-f,true);push(r,x,a,b);i++;j--;if(i<d.length){a=d[i][1];b=d[i][2]}if(j>=0){e=d[j][1];f=d[j][2]}}else if(a<e){req(e-a-1,f-b,false);push(r,x,a,b);e-=a;f-=b;i++;if(i<d.length){a=d[i][1];b=d[i][2]}}else{req(a-e-1,b-f,false);push(r,x,e,f);a-=e;b-=f;j--;if(j>=0){e=d[j][1];f=d[j][2]}}}
check(i===d.length&&j===-1,"zip");return [r,pal]}
const sig=q=>q.map(([x,a])=>x+":"+([0,9,18].includes(x)&&a>=4?"*":a)).join(",");
const width=q=>q.reduce((s,r)=>s+r[1],0);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function certificate(old,now,T){let ds=old.map((r,i)=>now[i][1]-r[1]);let q=old.map(([x,a],i)=>[x,a,ds[i]]);let J=Infinity;function req(a,b,eq){check(Number.isSafeInteger(a)&&Number.isSafeInteger(b),"exact");if(eq){check(a===0,"eq");if(b)J=0}else{check(a>=0,"ineq");if(b<0)J=Math.min(J,Math.floor(a/(-b)))}}
for(let i=0;i<T;i++){let p;[q,p]=step(q,req);if(p)return null}if(!equal(q,now.map(([x,a],i)=>[x,a,ds[i]])))return null;return {J,ds}}
function scan(q,horizon,explicitLimit,control=false){let t=0,seen=new Map(),jumps=0,skipped=0,explicit=0,failed=0,contacts=0,maxJump=0,post=0,closed=false;let history=[];while(t<horizon&&explicit<explicitLimit&&q.length<9000){let s=sig(q),prev=seen.get(s);if(prev&&t-prev.t<=48){let T=t-prev.t,cert=certificate(prev.q,q,T);if(cert&&cert.J>=1){if(cert.J===Infinity){closed=true;break}let j=Math.min(cert.J,Math.floor((horizon-t)/T));if(j>=1){let before=q; q=q.map(([x,a],i)=>[x,a+j*cert.ds[i],0]);check(q.every(r=>Number.isSafeInteger(r[1])&&r[1]>0),"jump length");if(control){let v=before;for(let k=0;k<j*T;k++){let p;[v,p]=step(v);check(!p,"control palindrome")}check(equal(v,q),"jump control")};t+=j*T;skipped+=j*T;jumps++;maxJump=Math.max(maxJump,j*T);if(j===cert.J){contacts++;history.push({clock:t,period:T,laps:j,runs:q.length,width:width(q),negative:cert.ds.filter(x=>x<0).length});}seen.clear();continue}}else failed++}
for(let [key,val] of seen)if(t-val.t>48)seen.delete(key);seen.set(s,{t,q});let p;[q,p]=step(q);t++;explicit++;if(contacts)post++;if(p)return {q,t,jumps,skipped,explicit,failed,contacts,maxJump,post,closed,pal:true,history}}
return {q,t,jumps,skipped,explicit,failed,contacts,maxJump,post,closed,pal:false,history}}
function real(q){let a=q.flatMap(([x,n])=>Array(n).fill(x));let s=a.map((x,i)=>i<a.length/2?Math.ceil(x/2):Math.floor(x/2));if(a.length%2)s[(a.length-1)/2]=a[(a.length-1)/2]/2;return BigInt(s.join(""))}
function integerControl(q,T){let n=real(q);for(let i=0;i<T;i++){n+=BigInt([...String(n)].reverse().join(""));let d=Array.from(String(n),Number),r=[];for(let j=0;j<d.length;j++)push(r,d[j]+d[d.length-1-j],1);let p;[q,p]=step(q);check(equal(r,q)&&p===(String(n)===[...String(n)].reverse().join("")),"integer control")}}
let seed=1960214;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
let small=[],large=[];for(let k=0;k<2;k++){let m=2+k;let q=init([[3*m+9,3*m+6,3*m+11,3*m+3]],[0]);integerControl(q,120);let z=scan(q,240,240,true);delete z.q;small.push(z)}
for(let k=0;k<6;k++){let m=1000+rand(9000);let params=[];for(let i=0;i<1+k%3;i++){let n=m+rand(2000);params.push([3*n+9+rand(3),3*n+6+rand(3),3*n+11+rand(3),3*n+3+rand(3)])}if(k===0)params=[[3*m+9,3*m+6,3*m+11,3*m+3]];let center=k%2?[0]:[];let q=init(params,center);let z=scan(q,300000,900,false);z.finalWidth=width(z.q);z.finalRuns=z.q.length;delete z.q;large.push({params,center,...z})}
return {small,large}
}
console.log(JSON.stringify(experiment(),null,2));
