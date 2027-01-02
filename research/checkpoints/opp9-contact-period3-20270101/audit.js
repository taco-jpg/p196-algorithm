// Exact arithmetic regression, not a Lean certificate or infinite proof.
function audit(){
  function check(b){if(!b)throw Error("assertion failed")}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const P=[5,2,4,18,13,4,4,9],S=[9,15,14,0,5,0,6,9],U=[15,10,9,8,3],V=[10,9,8];
  const repeat=(a,n)=>Array.from({length:n},()=>a).flat();
  function step(q,c){
    let l=0,h,C;const X=[],L=[0],Y=[],H=[];
    for(const x of q){X.push((x+l)%10);l=Math.floor((x+l)/10);L.push(l)}
    if(c===null){h=l;C=null}else{C=(c+l)%10;h=Math.floor((c+l)/10)}
    H.push(h);
    for(let i=q.length-1;i>=0;i--){Y.push((q[i]+h)%10);h=Math.floor((q[i]+h)/10);H.push(h)}
    Y.reverse();H.reverse();
    const z=X.map((x,i)=>x+(h?(i===0?1:Y[i-1]):Y[i]));
    if(h&&c!==null)z.push(C+Y.at(-1));
    return {q:z,c:h?(c===null?2*Y.at(-1):null):(C===null?null:2*C),g:h,L,H,X,Y};
  }
  function cyc(q,g){
    let l=+(q.findLast(x=>x!==9)>9),h=+(q.find(x=>x!==9)>9);
    const X=[],Y=[];
    for(const x of q){X.push((x+l)%10);l=Math.floor((x+l)/10)}
    for(const x of [...q].reverse()){Y.push((x+h)%10);h=Math.floor((x+h)/10)}
    Y.reverse();
    return X.map((x,i)=>x+Y[(i-g+q.length)%q.length]);
  }
  function seed(q){
    const hi=q.map(x=>Math.max(0,x-9)),lo=q.map((x,i)=>x-hi[i]);
    if(!hi[0]){hi[0]=1;lo[0]--}
    return BigInt(hi.join("")+lo.reverse().join(""));
  }
  function fold(n){
    const d=String(n).split("").map(Number),m=Math.floor(d.length/2);
    return [d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),d.length%2?2*d[m]:null];
  }
  function rev(n){return BigInt([...String(n)].reverse().join(""))}
  let edges=0;
  for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let x=0;x<=9;x++)
  for(let L=0;L<=1;L++)for(let H=0;H<=1;H++)for(let X=0;X<=9;X++){
    const q=x-l+10*L;
    if(q<0||q>18||q+H-10*h!==9-X)continue;
    edges++;
    const z=x-l+h,Z=X-L+H;
    check((z===-1&&Z===-1)||(z===10&&Z===10)||(z>=0&&z<=9&&Z>=0&&Z<=9&&z+Z===9))
  }
  let triple=0;
  for(let x=0;x<=18;x++)if(x!==9)for(let i=0;i<3;i++)for(let g=0;g<2;g++){
    const a=[x,9,18-x],q=a.slice(i).concat(a.slice(0,i)),z=cyc(q,g);
    check(z.filter(y=>y===9).length===1&&z.reduce((s,y)=>s+y,0)===27);triple++;
  }
  const contact=(l,r)=>[...P,...repeat([9],l),...U,...U,...repeat([9],r),...S];
  let cases=0,clocks=0,baseRow;
  for(let l=20;l<=24;l++)for(let r=20;r<=24;r++){
    let q=contact(l,r),c=null,n=seed(q),cal="";
    for(let t=0;t<=16;t++){
      check(eq(fold(n),[q,c])&&n!==rev(n));
      if(t===16)break;
      const a=step(q,c);
      if(l===20&&r===20)for(const j of [18,48])check(eq(q.slice(j-1,j+1),[9,9])&&a.L[j]+a.H[j]===1);
      q=a.q;c=a.c;cal+=a.g;n+=rev(n);clocks++;
    }
    check(cal==="0100010001000100"&&q[0]===4&&c===null&&eq(q.slice(l+9,l+21),repeat(V,4)));
    if(l===20&&r===20)baseRow=q;
    cases++;
  }
  // Direct decimal replay for the widened post-contact band, not a proof of erosion forever.
  let q=baseRow.slice(0,29).concat(repeat(V,200),baseRow.slice(41)),c=null,n=seed(q),u=V;
  let end=null;
  for(let t=0;t<=500;t++){
    check(eq(fold(n),[q,c])&&n!==rev(n));
    let start=0,best=[0,0];
    for(let i=0;i<=q.length;i++){
      if(i===q.length||q[i]!==u[((i-29)%3+3)%3]){
        if(i-start>best[1]-best[0])best=[start,i];
        start=i+1;
      }
    }
    if(t===500){end=best;break}
    const a=step(q,c);u=cyc(u,a.g);q=a.q;c=a.c;n+=rev(n);
  }
  check(eq(end,[367,492]));
  return {growthCollapseEdges:edges,tripleTransitions:triple,physicalContactSeeds:cases,physicalContactClocks:clocks,wideBandPhysicalClocks:500,initialBand:600,terminalBand:end[1]-end[0]};
}
console.log(JSON.stringify(audit(),null,2));
