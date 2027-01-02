// Exact selected M=11 contact and larger-stock insertion controls.
// No rows beyond the published 45-clock chronology.
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const R=s=>[...s].reverse().join('');
const W='GFFFGFGFFFGFGFGFFGFGFGFGFFGFGFGFGFFGFFGFGFGFF';
const T=[3,3,0,0,0,1,2,2];
const seed=(L,M)=>{
  const q=[10,17,18,...Array(L).fill(0),...T,...Array(M).fill(9)];
  return BigInt(q.map(x=>Math.max(0,x-9)).join('')+'8438'+q.map(x=>Math.min(x,9)).reverse().join(''));
};
const row=n=>{
  const s=String(n),full=[...s].map((d,i)=>Number(d)+Number(s[s.length-1-i]));
  const q=full.slice(0,Math.floor(s.length/2)),A=[],C=[],l=[],h=[];
  let c=0;
  for(let i=0;i<full.length;i++){l[i]=c;A[i]=(full[i]+c)%10;c=Math.floor((full[i]+c)/10)}
  c=0;
  for(let i=full.length-1;i>=0;i--){h[i]=c;C[i]=(full[i]+c)%10;c=Math.floor((full[i]+c)/10)}
  return {s,q,A,C,l,h,center:s.length%2?s[Math.floor(s.length/2)]:null};
};
const equal=(a,b)=>a.join(',')===b.join(',');
let refs=[],n=seed(120,120);
for(let t=0;t<=45;t++){
  const r=row(n),mid=191;
  const x=r.q.findLastIndex((z,i)=>i<mid&&z!==9);
  const y=r.q.findIndex((z,i)=>i>=mid&&z!==9);
  const gap=y-x-1;
  assert(gap>=109,'short gap negative');
  assert(r.q.slice(x+1,y).every(z=>z===9),'reference run');
  assert(r.q.slice(50,75).every(z=>z===0),'outer cut');
  assert(r.q.slice(0,x).some(z=>z%2),'odd raw outside cut');
  if(t<45){
    assert((r.q[x]<9)!==(r.q[y]<9),'opposite strict tips');
    if(W[t]==='G')assert(gap>=110,'short G needs one cell');
  }
  refs.push({...r,x,y,gap});
  if(t<45){const nn=n+BigInt(R(r.s));assert((String(nn).length>r.s.length?'G':'F')===W[t],'calendar');n=nn;}
}
const patches={
  40:[14,9,3],41:[4,13],42:[10,9,6],43:[0,16],44:[2,13],45:[5,7]
};
let rows=46,steps=45;
for(const [L,M] of [[120,11],[121,12]]){
  n=seed(L,M);
  for(let t=0;t<=45;t++){
    const r=row(n),R0=refs[t],d=120-M,e=L-120;
    let exp=[...R0.q.slice(0,R0.x+1),...R0.q.slice(R0.x+1+d)];
    exp.splice(60,0,...Array(e).fill(0));
    assert(equal(r.q,exp),'raw relation '+t);
    assert(r.center===R0.center,'true center '+t);
    assert(r.s.length===R0.s.length+2*(e-d),'true width '+t);
    assert(r.s!==R(r.s),'nonpal '+t);
    assert(r.q.slice(0,R0.x+e).some(z=>z%2),'outside odd witness '+t);
    if(M===11&&t>=40){
      const x=R0.x,y=R0.y-d;
      assert(equal(r.q.slice(x,y+1),patches[t]),'contact patch '+t);
      const port={40:[1,0,1,1],41:[0,1,0,0],42:[1,0,1,1],43:[1,1,0,1],44:[0,1,0,1]};
      if(t<45)assert(equal([r.l[x],r.h[x],r.l[y],r.h[y]],port[t]),'actual ports '+t);
      if(t===41)assert(equal([r.q[x-1],r.l[x-1],r.h[x-1]],[5,0,0]),'new left tip');
    }
    if(t<45){const nn=n+BigInt(R(r.s));assert((String(nn).length>r.s.length?'G':'F')===W[t],'short calendar');n=nn;steps++;}
    rows++;
  }
}
console.log('PASS',rows,'literal rows,',steps,'original steps; selected contact and rebirth');
