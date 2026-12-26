// Reuse source20e05e29844318656ae00246f7bd3ebbae51c296 with saved graph894f29ab06614662f1e694d80b4682760dcac304.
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

// Added NG t row has the SAME odd width as s. Product key=4*sixKey+2*tLow+tHigh.
// The 39988-state nine closure is read only. Prefix/tail complete edge relations
// were not stored (only one old witness per destination), so only those finite
// layers are reconstructed from the byte-exact old sixEdges function.
function tIncomingChoices(sCoefficient,lo,hi,centre=false) {
 const found=[];
 for(let x=0;x<=18;x++)for(let nh=0;nh<=1;nh++){
  if(hi!==Math.floor((x+nh)/10))continue;
  const nl=Math.floor((x+lo)/10);
  if((x+lo)%10+(x+nh)%10!==sCoefficient)continue;
  if(centre&&(x%2!==0||nl!==hi||nh!==lo))continue;
  found.push({x,lo:nl,hi:nh});
 } return found;
}
function computeIncomingCarryProduct(g) {
 if(g.invariant.length!==39988||g.adjacency.length!==39988)throw Error("old graph size");
 const oldSet=new Set(g.invariant), adj=new Map(g.adjacency.map(r=>[r[0],r.slice(1)]));
 if(g.adjacency.reduce((n,r)=>n+r.length-1,0)!==114656)throw Error("old edge count");
 const table=Array.from({length:19},(_,x)=>Array.from({length:4},(_,b)=>
  tIncomingChoices(x,Math.floor(b/2),b%2,false)));
 const centerTable=Array.from({length:19},(_,x)=>Array.from({length:4},(_,b)=>
  tIncomingChoices(x,Math.floor(b/2),b%2,true)));
 const decodeMemo=new Map();
 function state(k){let s=decodeMemo.get(k);if(!s){s=sixDecode(k);decodeMemo.set(k,s);}return s;}
 function pk(k,l,h){return 4*k+2*l+h;}
 let boundedOldKernelCalls=0, freshCarryCandidates=0, oldClosureEdgeReads=0;
 function boundedLayer(from,out,fixed,centre,allowed) {
  const found=new Map(), oldCache=new Map();
  for(const key of from){
   const oldKey=Math.floor(key/4),bits=key%4;let es=oldCache.get(oldKey);
   if(!es){es=sixEdges(state(oldKey),out,fixed,centre);oldCache.set(oldKey,es);boundedOldKernelCalls++;}
   for(const e of es){
    if(allowed&&!allowed.has(e.to))throw Error("old bounded closure mismatch");
    const choices=(centre?centerTable:table)[e.x][bits];freshCarryCandidates+=choices.length;
    for(const tc of choices){
     const to=pk(e.to,tc.lo,tc.hi);
     if(!found.has(to))found.set(to,[key,to,tc.x,e.x]);
    }
   }
  }
  return {keys:[...found.keys()].sort((a,b)=>a-b),witnesses:[...found.values()]};
 }
 let keys=g.prefix[0].keys.map(k=>pk(k,0,0)),prefix=[{cut:1,keys}];
 for(let i=1;i<=13;i++){
  const out=i===2?10:9;
  const fixed=i===1?{3:12,4:5,5:9}:i===2?{3:14,4:9,5:15}:i===3?{3:9,4:9,5:9}:{};
  const n=boundedLayer(keys,out,fixed,false,new Set(g.prefix[i].keys));
  keys=n.keys;prefix.push({cut:i+1,out,keys,witnesses:n.witnesses});
 }
 const seen=new Set(keys), parents=new Map(keys.map(k=>[k,null])),depths=new Map(keys.map(k=>[k,0]));
 let wave=keys,layer=0;const adjacency=[],waves=[];
 while(wave.length){
  const fresh=[];
  for(const from of wave){
   const oldFrom=Math.floor(from/4),bits=from%4;
   if(!oldSet.has(oldFrom))throw Error("old-state projection");
   const row=adj.get(oldFrom);if(!row)throw Error("missing old adjacency");
   const tos=new Set();
   for(const oldTo of row){
    oldClosureEdgeReads++;
    const x=state(oldTo)[0];
    for(const tc of table[x][bits]){
     freshCarryCandidates++;const to=pk(oldTo,tc.lo,tc.hi);tos.add(to);
     if(!seen.has(to)){seen.add(to);parents.set(to,[from,tc.x,x]);depths.set(to,layer+1);fresh.push(to);}
    }
   }
   adjacency.push([from,...[...tos].sort((a,b)=>a-b)]);
  }
  waves.push({layer,processed:wave.length,new_states:fresh.length,total:seen.size});
  if(seen.size>4*g.invariant.length)throw Error("product state cap");
  wave=fresh.sort((a,b)=>a-b);layer++;
 }
 const invariant=[...seen].sort((a,b)=>a-b),tail=[];keys=invariant;
 for(let i=0;i<6;i++){
  const out=[4,17,16,5,9,13][i];
  const n=boundedLayer(keys,out,{},i===5,new Set(g.tail[i].keys));
  keys=n.keys;tail.push({offset:i,out,both_odd_centres:i===5,keys:n.keys,witnesses:n.witnesses});
 }
 const survivors=[];
 for(const key of keys){
  const oldKey=Math.floor(key/4),f=finalFiveCenter(state(oldKey));
  if(f)survivors.push({key,old_six_key:oldKey,t_cuts:[Math.floor((key%4)/2),key%2],...f});
 }
 return {
  schema:"p196-added-t-ng-carry-product-v1",status:"COMPUTATIONAL_ONLY",
  input:{states:g.invariant.length,edges:114656,max_product_states:4*g.invariant.length},
  prefix,invariant,adjacency,parents:[...parents],depths:[...depths],waves,tail,survivors,
  counts:{states:invariant.length,edges:adjacency.reduce((n,r)=>n+r.length-1,0),
   prefix:prefix.map(x=>x.keys.length),tail:tail.map(x=>x.keys.length),survivors:survivors.length,
   bounded_old_kernel_calls:boundedOldKernelCalls,old_nine_edges_read:oldClosureEdgeReads,
   fresh_carry_candidates:freshCarryCandidates},
  scope:"New t compatibility only. The saved old nine-strip graph is not regenerated. All prefix/tail edges required by the added compatibility are reconstructed from the unchanged local relation; representative old witnesses alone are never used as complete edges."
 };
}
