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
// 17 original clocks from exact Pal8 alternating source to Pal4.
let w=sym(join(word([8,15,14]),[[9,1,0]],word([3,5]))),cal="";
const initial=w.map(x=>x.slice());
const B=sym(join(word([8,10,1]),[[9,1,0]],word([17,8])),2);
const target=sym(join(word([4,11,12,14,17,14,11,7,9,7]),[[0,1,-7]],word([8,15,8,7,15,12])));
for(let t=0;t<17;t++){let [v,g]=step(w);assert(notBad(w,g));cal+=g;w=v;if(t===1)assert.deepEqual(w,B)}
assert.deepEqual(w,target);
assert(notBad(w,0));assert.equal(cal,"01"+"010101010010101"); // B FGFGFGFGFFGFGFG
for(let r=11;r<=Math.max(R+2,13);r+=2){let p=oldPal(r),n=10n*p;assert.equal(p,rev(p));assert.deepEqual(raw(n),emit(initial,r));for(let j=0;j<17;j++){assert.notEqual(n,rev(n));n+=rev(n)}assert.notEqual(n,rev(n));assert.deepEqual(raw(n),raw(10n*pal4(r-6)));assert.deepEqual(raw(n),emit(target,r))}
// Exceptional smallest odd r=9, below symbolic comparison threshold.
{let r=9,p=oldPal(r),n=10n*p;assert.equal(p,rev(p));assert.deepEqual(raw(n),emit(initial,r));let cc='';for(let j=0;j<17;j++){assert.notEqual(n,rev(n));let y=n+rev(n);cc+=y.toString().length-n.toString().length;n=y}assert.equal(cc,cal);assert.notEqual(n,rev(n));assert.deepEqual(raw(n),raw(10n*pal4(r-6)));}
const pal4WidthBound=R;
// Five structurally forced clocks from Pal4 to Pal1, exact coefficient identities in X=10^u.
const rows=[
 ["475986527",0,"87169396178",0,"7256895740"],
 ["5235851797",-1,"958863357958",-1,"7982585314"],
 ["9371704694",-2,"1818616726817",-2,"15954170639"],
 ["187324192891",-3,"25372443436351",-3,"20918242378"],
 ["1060567011911",-4,"179006787709871",-4,"219209666159"],
 ["10577236041031",-5,"1968084663719581",-5,"1410317316760"]
];
const Q=["1576237031131",-5,"1869074664709681",-5,"13113073267510"];
function reverseForm([A,a,B,b,C]){return [rs(C),b,rs(B),a,rs(A)]}
function poly([A,a,B,b,C]){return [val(A)*P(a+b+B.length+C.length),val(B)*P(b+C.length),val(C)]}
function plus(A,B){return A.map((x,i)=>x+B[i])}
function value([A,a,B,b,C],u){return BigInt(A+"0".repeat(u+a)+B+"0".repeat(u+b)+C)}
for(let i=0;i<5;i++)assert.deepEqual(plus(poly(rows[i]),poly(reverseForm(rows[i]))),poly(rows[i+1]));
assert.deepEqual(plus(poly(rows[5]),poly(reverseForm(rows[5]))),plus(poly(Q),poly(reverseForm(Q))));
function literalRLE([A,a,B,b,C]){return join(word([...A].map(Number)),[[0,1,a]],word([...B].map(Number)),[[0,1,b]],word([...C].map(Number)))}
R=6;let w1=literalRLE(rows[5]),wq=literalRLE(Q);let q1=zip(w1,reversal(w1)),qq=zip(wq,reversal(wq));assert.deepEqual(q1,qq);
assert.deepEqual(q1,sym(join(word([1,6,12,13,8,5,10,7,3,4,2,4,4,1]),[[0,1,-6]],word([1,9,14,15,9,7,11,10])),12));
for(let u of [5,6,7,9,21,100]){
 let n=10n*pal4(u);let start=n.toString().length,cal2="";
 for(let t=0;t<5;t++){assert.equal(n,value(rows[t],u));assert.notEqual(n,rev(n));let y=n+rev(n);cal2+=y.toString().length-n.toString().length;n=y;}
 assert.equal(n,value(rows[5],u));assert.notEqual(n,rev(n));assert.equal(cal2,"00111");
 let m=10n*pal1(u-5);assert.equal(m,value(Q,u));assert.deepEqual(raw(n),raw(m));assert.equal(n+rev(n),m+rev(m));assert.notEqual(m,rev(m));assert.notEqual(m+rev(m),rev(m+rev(m)));assert.equal(n.toString().length,start+3);
}
console.log(JSON.stringify({pal8to4:{clocks:17,calendar:cal,allWidthThreshold:pal4WidthBound,target},pal4to1:{clocks:5,calendar:"00111",symbolicRawThreshold:R,cases:[5,6,7,9,21,100],samefold:true,widthGain:3},scope:"finite cross-role time-skew; no recurrence"}))
