const P="15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>",W="4528>>82476=18==?B:9>898549;41=6:@;:964B824<7?:8967=A";
function zero(n){return Array(n).fill(0);}
function unit(n,b){let v=zero(n);v[0]=b;return v;}
function plus(a,b){return a.map((x,i)=>x+b[i]);}
function sub(a,b){return a.map((x,i)=>x-b[i]);}
function empty(a){return a.every(x=>x===0);}
function pos(a){return a[0]>0&&a.every(x=>x>=0);}
function add(r,x,v){if(empty(v))return;if(!pos(v))throw Error("length degeneracy");if(r.length&&r[r.length-1][0]===x)r[r.length-1][1]=plus(r[r.length-1][1],v);else r.push([x,v]);}
function normal(q){let d=[],c=0,n=q[0][1].length,e=unit(n,1);for(let[x,v]of q){let s=x+c;add(d,s%10,e);c=Math.floor(s/10);s=x+c;if(Math.floor(s/10)!==c)throw Error("carry");add(d,s%10,sub(v,e));}add(d,c,unit(n,c));return d;}
function le(a,b){return a.every((x,i)=>x<=b[i]);}
function fold(d){let r=[],i=0,j=d.length-1,[x,a]=d[i],[y,b]=d[j];while(i<d.length&&j>=0){let v;if(le(a,b))v=a;else if(le(b,a))v=b;else throw Error("unresolved comparison");add(r,x+y,v);a=sub(a,v);b=sub(b,v);if(empty(a)){i++;if(i<d.length)[x,a]=d[i];}if(empty(b)){j--;if(j>=0)[y,b]=d[j];}}if(i!==d.length||j!==-1)throw Error("width");return r;}
function safe(d){for(let i=0;i<d.length;i++){let[x,a]=d[i],[y,b]=d[d.length-1-i];if(x!==y||pos(sub(a,b))||pos(sub(b,a)))return true;}return false;}
function init(copies,mode,k){let r=[],n=4*copies,idx=1;function lit(s){for(let x of s)add(r,x.charCodeAt(0)-48,unit(n,1));}function stock(x,b,small){let v=unit(n,b);if(!small)v[idx++]=1;add(r,x,v);}let R=Array.from(W).reverse().join(""),C=Array.from(W,x=>String.fromCharCode(114-x.charCodeAt(0))).join("");for(let i=0;i<copies;i++){lit(P);stock(9,512+3*i,false);lit(W);stock(18,mode===1&&i===0?k:512+7*i,mode===1&&i===0);lit(R);stock(9,512+5*i,false);lit(C);stock(0,mode===0&&i===0?k:512+11*i,mode===0&&i===0);}if(idx!==n)throw Error("variables");let h=r.map(([x,v])=>[x,v.slice()]).reverse();add(r,0,unit(n,1));for(let[x,v]of h)add(r,x,v);return r;}
function expand(r,vals){return r.flatMap(([x,v])=>Array(v[0]+vals.reduce((s,z,i)=>s+z*v[i+1],0)).fill(x));}
function seed(q,vals){let w=expand(q,vals),h=w.slice(0,(w.length-1)/2),a=h.map(x=>Math.floor(x/2)),b=h.map(x=>Math.ceil(x/2));a[0]=1;b[0]=0;return BigInt(a.join("")+"0"+b.reverse().join(""));}
function run(){let res={families:0,completed:0,steps:0,controls:0,aborts:{},snapshots:[]};for(let copies of [2,3,4])for(let mode of [0,1])for(let k of [1,2,3,4]){res.families++;let q=init(copies,mode,k),t=0,vals=Array.from({length:4*copies-1},(_,i)=>(i*17+3)%11),n=(copies===2&&k===1)?seed(q,vals):null;try{for(;t<360;t++){let d=normal(q);if(!safe(d))throw Error("uniform safety unresolved");if(n!==null&&t<20){let s=n.toString();n+=BigInt(s.split("").reverse().join(""));if(n.toString()!==expand(d,vals).reverse().join(""))throw Error("integer discrepancy");res.controls++;}q=fold(d);res.steps++;}res.completed++;}catch(e){res.aborts[e.message]=(res.aborts[e.message]||0)+1;}if(k===1){let v=q.filter(([x,a])=>a.slice(1).some(x=>x)).map(([x,a])=>({value:x,offset:a[0],terms:a.slice(1).map((z,i)=>z?[i+1,z]:null).filter(Boolean)}));res.snapshots.push({copies,mode,t,v});}}return res;}
console.log(JSON.stringify(run(),null,2));
