// Exact center-return arithmetic; not a Lean or global existence certificate.
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(b,label){if(!b)throw Error(label)}
function cyclic(p,g){
 let l=+(p.findLast(x=>x!==9)>9),h=+(p.find(x=>x!==9)>9),L=[l],X=[],Y=[];
 for(const x of p){X.push((x+l)%10);l=Math.floor((x+l)/10);L.push(l)}
 for(const x of [...p].reverse()){Y.push((x+h)%10);h=Math.floor((x+h)/10)}
 Y.reverse();return {a:X.map((x,i)=>x+Y[(i-g+3)%3]),L}
}
function tail(p,c,w,g){
 const k=w.length,n=k+6,{a,L}=cyclic(p,g);
 const bg=i=>p[((i-n)%3+3)%3],q=Array.from({length:n},(_,i)=>bg(i));q.splice(n-k,k,...w);
 let l=L[((-n%3)+3)%3],h,D=null,X=[],Y=[];
 for(const x of q){X.push((x+l)%10);l=Math.floor((x+l)/10)}
 if(c===null)h=l;else{h=Math.floor((c+l)/10);D=(c+l)%10}
 for(const x of [...q].reverse()){Y.push((x+h)%10);h=Math.floor((x+h)/10)}
 Y.reverse();
 const v=X.slice(1).map((x,i)=>x+Y[i+1-g]),want=Array.from({length:n-1},(_,i)=>a[((i+1-n)%3+3)%3]);
 let next=a;
 if(g&&c!==null){v.push(D+Y.at(-1));want.push(a[0]);next=[a[1],a[2],a[0]]}
 check(eq(v.slice(0,2),want.slice(0,2)),"left guard");
 let j=v.findIndex((x,i)=>x!==want[i]);if(j<0)j=v.length;
 return [next,g?(c===null?2*Y.at(-1):null):(c===null?null:2*D),v.slice(j)]
}
const S=[[[9,0,18],null,[13]],[[8,10,9],8,[4]],[[18,0,9],16,[]],[[9,10,8],null,[6]]];
for(let i=0;i<4;i++)check(eq(tail(...S[i],1-i%2),S[(i+1)%4]),"center state "+i);
function fold(n){const d=String(n).split("").map(Number),m=Math.floor(d.length/2);return [d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),d.length%2?2*d[m]:null]}
function rev(n){return BigInt([...String(n)].reverse().join(""))}
function seed(q){const hi=q.map(x=>Math.max(0,x-9)),lo=q.map((x,i)=>x-hi[i]);return BigInt(hi.join("")+lo.reverse().join(""))}
let checks=0,rows=0;
for(let m=50;m<=80;m+=3){
 const q=Array.from({length:m},(_,i)=>S[0][0][((i-m)%3+3)%3]);q[0]=17;q[m-1]=13;
 let n=seed(q);
 for(let t=0;t<=16;t++){
  const [p,c,w]=S[t%4],[actual,center]=fold(n),M=actual.length;
  check(center===c&&n!==rev(n)&&M===m+Math.floor((t+1)/4),"physical state "+m+" "+t);
  const expected=Array.from({length:9},(_,i)=>p[i%3]);expected.splice(9-w.length,w.length,...w);
  check(eq(actual.slice(-9),expected),"suffix "+m+" "+t);rows++;
  if(t===16)break;
  const next=n+rev(n);check(String(next).length-String(n).length===1-t%2,"calendar "+m+" "+t);n=next;checks++
 }
}
const result={centerReturnClocks:4,physicalSeeds:11,physicalTransitions:checks,physicalNonpalRows:rows};
console.log(JSON.stringify(result));
