'use strict';
const assert=require('node:assert/strict');
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const P=n=>10n**BigInt(n);
const val=s=>BigInt(s||"0");
const rs=s=>s.split('').reverse().join('');
// Affine run length ar+b, unbounded integer parameter r.
// All symbolic comparisons are asymptotic; require positivity by R.
let R=11;
function positive([a,b]){if(a<0||a===0&&b<=0)throw Error('nonpositive symbolic length '+[a,b]);if(a>0)R=Math.max(R,Math.floor(-b/a)+1)}
function add(w,x,a,b){if(!a&&!b)return;positive([a,b]);const z=w.at(-1);if(z&&z[0]===x){z[1]+=a;z[2]+=b}else w.push([x,a,b]);}
function word(xs){let w=[];for(let x of xs)add(w,x,0,1);return w}
function join(...ws){let w=[];for(let u of ws)for(let [x,a,b] of u)add(w,x,a,b);return w}
function reversal(w){return w.slice().reverse().map(x=>x.slice())}
function zip(w,z){let A=w.map(x=>x.slice()),B=z.map(x=>x.slice()),i=0,j=0,out=[];
 while(i<A.length&&j<B.length){
  let [x,a,b]=A[i],[y,c,d]=B[j];let left=(a<c||a===c&&b<=d),u=left?a:c,v=left?b:d;
  add(out,x+y,u,v);A[i][1]-=u;A[i][2]-=v;B[j][1]-=u;B[j][2]-=v;
  if(A[i][1]||A[i][2])positive(A[i].slice(1));else i++;
  if(B[j][1]||B[j][2])positive(B[j].slice(1));else j++;
 }assert.equal(i,A.length);assert.equal(j,B.length);return out;
}
function step(w){let d=[],c=0;for(let [x,a,b] of w){
 let v=x+c;add(d,v%10,0,1);c=Math.floor(v/10);let h=x+c;assert.equal(Math.floor(h/10),c);
 if(a||b>1)add(d,h%10,a,b-1);
 }let g=c;if(g)add(d,1,0,1);return [zip(d,reversal(d)),g]}
function sym(q,c=null){return join(q,c===null?[]:word([c]),reversal(q))}
function notBad(w,g){return g? w[0][0]!==11||w.some(z=>z[0]!==0&&z[0]!==11):w.some(z=>z[0]>9)}
function emit(w,r){return w.flatMap(([x,a,b])=>Array(a*r+b).fill(x))}
function fold(n){let s=n.toString();return {q:Array.from({length:s.length>>1},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[s.length>>1]:null}}
function raw(n){let z=fold(n);return z.q.concat(z.c==null?[]:[z.c],z.q.slice().reverse())}
function oldPal(r){let m=(r-1)/2;return BigInt("877"+"27".repeat(m)+"21412"+"72".repeat(m)+"778")}
function pal4(u){return BigInt("475986527"+"0".repeat(u)+"87169396178"+"0".repeat(u)+"725689574")}
function pal1(v){return BigInt("1576237031131"+"0".repeat(v)+"1869074664709681"+"0".repeat(v)+"1311307326751")}

R=2;
const q0=join(word([4,11,12,14,17,14,11,7,9,7,0,0,0,0,7]),[[9,2,0]],word([7,0,0,0,0,8,15,8,7,15,13]));
let w=sym(q0),cal="";
const rows=[w];
for(let t=0;t<9;t++){let [v,g]=step(w);assert(notBad(w,g));cal+=g;w=v;rows.push(w)}
assert.equal(cal,"001110001");assert(notBad(w,0));

function dword(s){return word([...s].map(Number))}
function dropLast(w){let z=w.map(x=>x.slice()),u=z.at(-1);u[2]--;if(u[1]||u[2])positive(u.slice(1));else z.pop();return z}
function palRaw(half,odd){let full=join(half,reversal(odd?half:dropLast(half)),word([0]));return zip(full,reversal(full))}
// Initial raw pairs follow from adjacent sums of the displayed alternating palindrome half.
const h5=join(dword("15762370311311318"),[[9,2,-2]],dword("813118690789"));
const h9=join(dword("143327518494496004"),[[9,2,-3]],dword("4007399718109"));
assert.deepEqual(rows[5],palRaw(h5,true));assert.deepEqual(rows[9],palRaw(h9,false));
const bound=R;
function palN(half,odd){return BigInt(half+rs(odd?half:half.slice(0,-1))+"0")}
function source(w){return palN("475986527000007"+"27".repeat(w)+"00000871694",false)}
function target5(w){return palN("15762370311311318"+"9".repeat(2*w-2)+"813118690789",true)}
function target9(w){return palN("143327518494496004"+"9".repeat(2*w-3)+"4007399718109",false)}
for(let r of [2,3,4,12,30,100]){
 let n=source(r),cal2="",wid=n.toString().length;
 if(r>=bound)assert.deepEqual(raw(n),emit(rows[0],r));
 for(let t=0;t<=9;t++){assert.notEqual(n,rev(n));if(r>=bound)assert.deepEqual(raw(n),emit(rows[t],r));
 if(t===5){let m=target5(r);assert.deepEqual(raw(n),raw(m));assert.equal(n+rev(n),m+rev(m));assert.equal(n.toString().length,wid+3);assert.equal(fold(n).c,18)}
 if(t===9){let m=target9(r);assert.deepEqual(raw(n),raw(m));assert.equal(n+rev(n),m+rev(m));assert.equal(n.toString().length,wid+4);assert.equal(fold(n).c,null)}
 if(t<9){let u=n+rev(n);cal2+=u.toString().length-n.toString().length;n=u;}
 }assert.equal(cal2,cal);
}
console.log(JSON.stringify({calendar:cal,bound,cases:[2,3,4,12,30,100],widthGain:4,t5:"15762370311311318 9^(2w−2) 813118690789, center18",t9:"143327518494496004 9^(2w−3) 4007399718109, even",scope:"finite actual two-pal relay"}))
