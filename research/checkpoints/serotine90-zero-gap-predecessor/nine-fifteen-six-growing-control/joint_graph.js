// Source-only joint G/NG/G/NG/G/NG model. No proof execution.
// State18: sPrev,rPrev,qPrev,bPrev,rPrevLow,qPrevLow,
// sLow,sHigh,rLow,rHigh,qLow,qHigh,aLow,aHigh,bLow,bHigh,pLow,pHigh.
function sixKey(s) {
 let k=0; for(let i=0;i<4;i++)k=k*19+s[i];
 for(let i=4;i<18;i++)k=k*2+s[i]; return k;
}
function sixDecode(k) {
 const s=Array(18); for(let i=17;i>=4;i--){s[i]=k%2;k=Math.floor(k/2);}
 for(let i=3;i>=0;i--){s[i]=k%19;k=Math.floor(k/19);} return s;
}
function sixEdges(s,out,fixed={},sourceCenter=false) {
 const edges=[],ports=[],columns=[];
 function layer(k,x) {
  if(x>18||(fixed[k]!==undefined&&x!==fixed[k]))return;
  const low=s[6+2*k],high=s[7+2*k];
  for(let nh=0;nh<=1;nh++) {
   if(high!==Math.floor((x+nh)/10))continue;
   const nl=Math.floor((x+low)/10);
   if(k===0&&sourceCenter&&!(x%2===0&&nl===high&&nh===low))continue;
   const previous=k===0?s[0]:k===2?s[2]:s[3],growing=k===0||k===2||k===4;
   const y=growing?(x+low)%10+(previous+high)%10:(x+low)%10+(x+nh)%10;
   ports[2*k]=nl;ports[2*k+1]=nh;columns[k]=x;
   if(k<5){layer(k+1,y);continue;} if(y!==out)continue;
   const next=[columns[0],columns[1],columns[2],columns[4],s[8],s[10],...ports];
   edges.push({to:sixKey(next),x:columns[0],next_highs:[ports[1],ports[3],ports[5],ports[7],ports[9],ports[11]]});
  }
 }
 for(let x=0;x<=18;x++)layer(0,x); return edges;
}
function sixInitial() {
 const a=[]; for(let sh=0;sh<=1;sh++)for(let qh=0;qh<=1;qh++)for(let bh=0;bh<=1;bh++)
 a.push([16,7,15,13,0,0,1,sh,0,1,1,qh,0,1,1,bh,0,1]);
 return a.map(sixKey);
}
function sixNextFrontier(keys,out,fixed={},sourceCenter=false) {
 const found=new Map();
 for(const key of keys)for(const e of sixEdges(sixDecode(key),out,fixed,sourceCenter))
  if(!found.has(e.to))found.set(e.to,{from:key,...e});
 return {keys:[...found.keys()].sort((a,b)=>a-b),witnesses:[...found.values()]};
}
function finalFiveCenter(s) {
 const [rp,qp,bp,rlp,qlp]=[s[1],s[2],s[3],s[4],s[5]];
 const [rl,rh,ql,qh,al,ah,bl,bh,pl,ph]=s.slice(8);
 if(rl!==rh||rh!==Math.floor((rp+rlp)/10))return null;
 const R=rp,nrl=Math.floor((R+rl)/10),nrh=rlp;
 const Q=(R+rl)%10+(R+nrh)%10;
 if(Q!==qp||ql!==qh||qh!==Math.floor((Q+qlp)/10))return null;
 const nql=Math.floor((Q+ql)/10),nqh=qlp;
 const A=(Q+ql)%10+(qp+qh)%10;
 const nal=Math.floor((A+al)/10),nah=al;
 if(A%2!==0||nal!==ah||ah!==Math.floor((A+nah)/10))return null;
 const B=(A+al)%10+(A+nah)%10;
 const nbl=Math.floor((B+bl)/10),nbh=bl;
 if(B%2!==0||nbl!==bh||bh!==Math.floor((B+nbh)/10))return null;
 const P=(B+bl)%10+(bp+bh)%10,npl=Math.floor((P+pl)/10),nph=npl;
 if(ph!==Math.floor((P+nph)/10)||(P+pl)%10+(P+nph)%10!==2)return null;
 return {columns:[R,Q,A,B,P],terminal:[R,Q,B,rl,ql,nrl,nrh,nql,nqh,nal,nah,nbl,nbh,npl,nph]};
}
function computeSixClosure() {
 const prefix=[];let keys=sixInitial();prefix.push({cut:1,keys});
 for(let i=1;i<=13;i++){
  const out=i===2?10:9,fixed=i===1?{3:12,4:5,5:9}:i===2?{3:14,4:9,5:15}:i===3?{3:9,4:9,5:9}:{};
  const n=sixNextFrontier(keys,out,fixed);keys=n.keys;prefix.push({cut:i+1,out,keys,witnesses:n.witnesses});
 }
 const seen=new Set(keys),parents=new Map(keys.map(k=>[k,null])),depths=new Map(keys.map(k=>[k,0]));
 let wave=keys,layer=0;const adjacency=[],waveCounts=[];
 while(wave.length){
  const next=[];
  for(const from of wave){
   if(sixKey(sixDecode(from))!==from)throw Error("key roundtrip");
   const to=[...new Set(sixEdges(sixDecode(from),9).map(e=>e.to))].sort((a,b)=>a-b);
   adjacency.push([from,...to]);
   for(const t of to)if(!seen.has(t)){seen.add(t);parents.set(t,from);depths.set(t,layer+1);next.push(t);}
  }
  waveCounts.push({layer,processed:wave.length,new_states:next.length,total:seen.size});
  if(seen.size>250000)throw Error("state cap");
  wave=next.sort((a,b)=>a-b);layer++;
 }
 const invariant=[...seen].sort((a,b)=>a-b),tail=[];keys=invariant;
 for(let i=0;i<6;i++){
  const out=[4,17,16,5,9,13][i],n=sixNextFrontier(keys,out,{},i===5);
  tail.push({offset:i,out,source_center:i===5,keys:n.keys,witnesses:n.witnesses});keys=n.keys;
 }
 const survivors=[];
 for(const key of keys){const f=finalFiveCenter(sixDecode(key));if(f)survivors.push({key,...f});}
 return {prefix,invariant,adjacency,parents:[...parents],depths:[...depths],waveCounts,tail,survivors};
}
