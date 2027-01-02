'use strict';
const assert=require('node:assert/strict');
let J=4,T=4;
function pos(a,b,c){if(a<0||b<0||(!a&&!b&&c<=0))throw Error("nonpositive affine length "+[a,b,c]);while(a*J+b*T+c<=0){if(a>0)J++;else if(b>0)T++;else throw Error("constant")}}
function add(w,x,a,b,c){if(!a&&!b&&!c)return;pos(a,b,c);let z=w.at(-1);if(z&&z[0]===x){z[1]+=a;z[2]+=b;z[3]+=c}else w.push([x,a,b,c])}
function word(xs){let w=[];for(let x of xs)add(w,x,0,0,1);return w}
function join(...ws){let w=[];for(let u of ws)for(let [x,a,b,c] of u)add(w,x,a,b,c);return w}
function rv(w){return w.slice().reverse().map(x=>x.slice())}
function less(A,B){let a=A[1]-B[1],b=A[2]-B[2],c=A[3]-B[3];if(!a&&!b)return c<=0;if(a<=0&&b<=0){pos(-a,-b,-c);return true}if(a>=0&&b>=0){pos(a,b,c);return false}throw Error("incomparable "+JSON.stringify([A,B]))}
function zip(w,z){let A=w.map(x=>x.slice()),B=z.map(x=>x.slice()),i=0,j=0,out=[];while(i<A.length&&j<B.length){let [x]=A[i],[y]=B[j],u=less(A[i],B[j])?A[i].slice(1):B[j].slice(1);add(out,x+y,...u);for(let k=0;k<3;k++){A[i][k+1]-=u[k];B[j][k+1]-=u[k]}if(A[i].slice(1).some(x=>x))pos(...A[i].slice(1));else i++;if(B[j].slice(1).some(x=>x))pos(...B[j].slice(1));else j++;}assert.equal(i,A.length);assert.equal(j,B.length);return out}
function step(w){let d=[],c=0;for(let [x,a,b,z] of w){let y=x+c;add(d,y%10,0,0,1);c=y>=10?1:0;let h=x+c;assert.equal(h>=10?1:0,c);if(a||b||z>1)add(d,h%10,a,b,z-1)}let g=c;if(g)add(d,1,0,0,1);return [zip(d,rv(d)),g]}
function sym(q,c){return join(q,word([c]),rv(q))}
function raw(n){let s=n.toString();return [...s].map((x,i)=>+x+ +s.at(-1-i))}
function expand(w,j,t){return w.flatMap(([x,a,b,c])=>Array(a*j+b*t+c).fill(x))}
function rev(n){return BigInt(n.toString().split("").reverse().join(""))}
function seed(j,t){return BigInt("175"+"9".repeat(4*j)+"3"+"2".repeat(4*t+2)+"4"+"0".repeat(4*j)+"66")}
function safe(w,g){return g? w[0][0]!==11||w.some(x=>x[0]!==0&&x[0]!==11):w.some(x=>x[0]>9)}
let w=sym(join(word([7,13,5]),[[9,4,0,-1]],word([13,5]),[[4,0,2,0]]),4),rows=[w],cal="";
for(let i=0;i<11;i++){let [v,g]=step(w);assert(safe(w,g));cal+=g;w=v;rows.push(w)}
for(let [j,t] of [[J,T],[J+1,T],[J,T+1],[J+7,T+3],[20,20]]){let n=seed(j,t),cc="";for(let i=0;i<=11;i++){assert.deepEqual(raw(n),expand(rows[i],j,t));assert.notEqual(n,rev(n));if(i<11){let m=n+rev(n);cc+=m.toString().length-n.toString().length;n=m}}assert.equal(cc,cal)}
console.log(JSON.stringify({J,T,cal,rows:rows.map((r,i)=>[i,r]),scope:"mixed a7 protected 11-clock release, exact two-param"}))
