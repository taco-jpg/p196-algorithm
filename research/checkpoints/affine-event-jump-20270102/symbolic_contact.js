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
function scan(q,horizon,explicitLimit,control=false){let t=0,seen=new Map(),jumps=0,skipped=0,explicit=0,failed=0,contacts=0,maxJump=0,post=0,closed=false;let history=[];while(t<horizon&&explicit<explicitLimit&&q.length<4500){let s=sig(q),prev=seen.get(s);if(prev&&t-prev.t<=48){let T=t-prev.t,cert=certificate(prev.q,q,T);if(cert&&cert.J>=1){if(cert.J===Infinity){closed=true;break}let j=Math.min(cert.J,Math.floor((horizon-t)/T));if(j>=1){let before=q; q=q.map(([x,a],i)=>[x,a+j*cert.ds[i],0]);check(q.every(r=>Number.isSafeInteger(r[1])&&r[1]>0),"jump length");if(control){let v=before;for(let k=0;k<j*T;k++){let p;[v,p]=step(v);check(!p,"control palindrome")}check(equal(v,q),"jump control")};t+=j*T;skipped+=j*T;jumps++;maxJump=Math.max(maxJump,j*T);if(j===cert.J){contacts++;history.push({clock:t,period:T,laps:j,runs:q.length,width:width(q),negative:cert.ds.filter(x=>x<0).length});}seen.clear();continue}}else failed++}
seen.set(s,{t,q});let p;[q,p]=step(q);t++;explicit++;if(contacts)post++;if(p)return {q,t,jumps,skipped,explicit,failed,contacts,maxJump,post,closed,pal:true,history}}
return {q,t,jumps,skipped,explicit,failed,contacts,maxJump,post,closed,pal:false,history}}
function real(q){let a=q.flatMap(([x,n])=>Array(n).fill(x));let s=a.map((x,i)=>i<a.length/2?Math.ceil(x/2):Math.floor(x/2));if(a.length%2)s[(a.length-1)/2]=a[(a.length-1)/2]/2;return BigInt(s.join(""))}
function integerControl(q,T){let n=real(q);for(let i=0;i<T;i++){n+=BigInt([...String(n)].reverse().join(""));let d=Array.from(String(n),Number),r=[];for(let j=0;j<d.length;j++)push(r,d[j]+d[d.length-1-j],1);let p;[q,p]=step(q);check(equal(r,q)&&p===(String(n)===[...String(n)].reverse().join("")),"integer control")}}

const m0=100000,T=12;
function family(offsets,center,m){return init(offsets.map(([u,v,y,z])=>[3*m+9+u,3*m+6+v,3*m+11+y,3*m+3+z]),center)}
const digits=q=>q.map(r=>r[0]).join(",");
function replay(q,T){let reqs=[];for(let t=0;t<T;t++){let p;[q,p]=step(q,(a,b,e)=>reqs.push([a,b,e]));check(!p,"palindrome in replay")}return [q,reqs]}
function symbolic(offsets,center){
let a=family(offsets,center,m0),b=family(offsets,center,m0+1);
check(digits(a)===digits(b),"initial shape");
let bm=a.map((r,i)=>b[i][1]-r[1]);
let [n]=replay(a,T);check(digits(n)===digits(a),"not twelve-clock shape");
let bj=a.map((r,i)=>n[i][1]-r[1]);
let [qm,cm]=replay(a.map(([x,l],i)=>[x,l,bm[i]]),T);
let [qj,cj]=replay(a.map(([x,l],i)=>[x,l,bj[i]]),T);
check(equal(qm,n.map(([x,l],i)=>[x,l,bm[i]])),"m coefficient return");
check(equal(qj,n.map(([x,l],i)=>[x,l,bj[i]])),"j coefficient return");
check(cm.length===cj.length,"branch count");
let J=Infinity,cs=[];
for(let i=0;i<cm.length;i++){let [v,u,e]=cm[i],[v2,j,e2]=cj[i];check(v===v2&&e===e2,"same branch");cs.push([v,u,j,e]);if(e){check(v===0&&u===0&&j===0,"equality chamber")}else if(j<0){J=Math.min(J,Math.floor(v/(-j)));check(u+j>=0,"negative endpoint slope")}else check(v>=0&&u>=0,"positive endpoint slope")}
check(Number.isFinite(J)&&J>=0,"finite contact");
let exact=false;
for(let [v,u,j,e] of cs)if(!e&&j<0){check(v+j*J>=0,"endpoint");if(v+j*(J+1)<0&&u+j===0)exact=true}
check(exact,"not exact contact");
let q=a.map(([x,l],i)=>[x,l+(J+1)*bj[i],bm[i]+bj[i]]);
let contactRuns=q.length,contactWidth=width(q),minRuns=Infinity,maxRuns=0,returns=[],certified=0;
for(let t=1;t<=888;t++){let p,valid=true;[q,p]=step(q,(v,u,e)=>{if(e? v!==0||u!==0 : v<0||u<0)valid=false});if(p||!valid)break;certified=t;minRuns=Math.min(minRuns,q.length);maxRuns=Math.max(maxRuns,q.length);if(digits(q)===digits(a))returns.push(t)}
return {offsets,center,m0,period:T,J0:J,contactClock:12*(J+1),contactClockSlope:12,contactRuns,contactWidth,certified,minRuns,maxRuns,returns,finalRuns:q.length,inequalities:cs.length};
}
let configs=[[[[0,0,0,0]],[]],[[[0,0,0,0]],[0]],[[[0,0,0,0],[3,3,3,3]],[]],[[[0,0,0,0],[9,6,12,3]],[0]],[[[0,0,0,0],[3,3,3,3],[6,6,6,6]],[]],[[[0,0,0,0],[12,9,6,3],[3,6,9,12]],[0]]];
return configs.map(([offsets,center])=>{try{return symbolic(offsets,center)}catch(e){return {offsets,center,error:String(e)}}})
}
console.log(JSON.stringify(experiment(),null,2));
