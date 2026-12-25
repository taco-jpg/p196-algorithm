// Fixed-target source-only search. No Lean/native/runtime/ref action.
// Target obtained from ef7a8cc93d17689a6b401b0bfd616895daa65645,
// regularSixFamilyRow false 4 5; only this one target is searched.
// Returned positive witnesses are computational evidence, not orbit196 claims.
function runNineFifteenMinimumGapControls() {
  const inverse = function(target, growth, keep=32) {
 const N=target.length-(growth?1:0), H=Math.floor(N/2), out=[];
 const add=(map,key,state,count,paths)=>{let d=map.get(key);if(!d){d={...state,count:0n,paths:[]};map.set(key,d);}d.count+=count;for(const p of paths)if(d.paths.length<keep)d.paths.push(p);};
 let states=new Map();
 if(!growth)states.set("0,0",{lo:0,hi:0,prev:-1,count:1n,paths:[[]]});
 else{
  for(let x=1;x<=18;x++)if(x%10+1===target[0])
   for(let h=0;h<=1;h++)if(Math.floor((x+h)/10)===1)
    add(states,`${Math.floor(x/10)},${h},${x}`,{lo:Math.floor(x/10),hi:h,prev:x},1n,[[x]]);
 }
 const start=growth?1:0;
 const stages=[];
 for(let i=start;i<H;i++){
  const next=new Map();
  for(const s of states.values())for(let x=i===0?1:0;x<=18;x++)for(let nh=0;nh<=1;nh++){
   if(Math.floor((x+nh)/10)!==s.hi)continue;
   const y=(x+s.lo)%10+(growth?(s.prev+s.hi)%10:(x+nh)%10);
   if(y!==target[i])continue;
   const nl=Math.floor((x+s.lo)/10),prev=growth?x:-1;
   add(next,`${nl},${nh},${prev}`,{lo:nl,hi:nh,prev},s.count,s.paths.map(p=>p.concat(x)));
  }
  states=next;stages.push({i,states:states.size,paths:[...states.values()].reduce((a,s)=>a+s.count,0n).toString()});
 }
 let count=0n;
 for(const s of states.values()){
  const middle=[];
  if(N%2===0){
   if(s.lo!==s.hi)continue;
   if(growth&&2*((s.prev+s.lo)%10)!==target[H])continue;
   middle.push(null);
  }else for(let x=0;x<=18;x+=2){
   if(Math.floor((x+s.lo)/10)!==s.hi)continue;
   if((growth?(x+s.lo)%10+(s.prev+s.hi)%10:2*((x+s.lo)%10))!==target[H])continue;
   middle.push(x);
  }
  for(const x of middle){
   count+=s.count;
   for(const path of s.paths)if(out.length<keep){
    const full=x===null?path.concat([...path].reverse()):path.concat(x,[...path].reverse());
    out.push(full);
   }
  }
 }
 return{growth,sourceWidth:N,count:count.toString(),stages,rows:out};
};
  const step = function(row){let c=0;const carries=[0],digits=[];for(const x of row){const u=x+c;digits.push(u%10);c=Math.floor(u/10);carries.push(c);}if(c)digits.push(c);const paired=digits.map((x,i)=>x+digits[digits.length-1-i]);return{carry:c,carries,digits,paired,width:digits.length};};
  const seedDigits = function seedDigits(a){const L=a.length,H=L/2;let states=new Map([[0,[]]]);for(let i=0;i<H;i++){const ns=new Map();for(const [r,path]of states)for(let d=Math.max(0,a[i]-9);d<=Math.min(9,a[i]);d++){if(i===0&&a[0]-d===0)continue;const nr=((r+(2*d-a[i])*(i%2===0?1:-1))%11+11)%11;if(!ns.has(nr))ns.set(nr,path.concat(d));}states=ns;}if(!states.has(0))throw Error("No mod11 seed");const low=states.get(0);return low.concat(low.map((d,i)=>a[i]-d).reverse());};
  const q = [18,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,14,3,13,1,17,5,6,5,17,1,13,3,14,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0,18];
  const target = step(q).paired;
  const ps = inverse(target, false, 32768);
  const selected = [], visits = [];
  for (let pi = 0; pi < ps.rows.length; pi++) {
    const rowP = ps.rows[pi];
    if (rowP[1] !== 9 || selected.some(x => x.p[3] === rowP[3])) continue;
    const attempts = []; let found = false;
    for (const gb of [false, true]) {
      const br = inverse(rowP, gb, 4096); let examined = 0;
      for (let bi = 0; bi < br.rows.length; bi++) {
        const rowB = br.rows[bi]; examined++;
        for (const ga of [false, true]) {
          const ar = inverse(rowB, ga, 4096);
          if (ar.rows.length) {
            const rowA = ar.rows[0];
            const exact = JSON.stringify(step(rowA).paired) === JSON.stringify(rowB)
              && JSON.stringify(step(rowB).paired) === JSON.stringify(rowP)
              && JSON.stringify(step(rowP).paired) === JSON.stringify(target);
            if (!exact) throw Error("Direct inverse mismatch");
            selected.push({pIndex:pi,bIndex:bi,p:rowP,b:rowB,a:rowA,
              bGrowth:gb,aGrowth:ga,aCount:ar.count,bCount:br.count,directJoins:true});
            found = true; break;
          }
        }
        if (found) break;
      }
      attempts.push({bGrowth:gb,bCount:br.count,bStored:br.rows.length,bExamined:examined});
      if (found) break;
    }
    visits.push({pIndex:pi,pFourth:rowP[3],found,attempts});
    if (selected.length === 2) break;
  }
  function numeral(ds) {
    let n = 0n;
    for (let i = ds.length-1; i >= 0; i--) n = 10n*n + BigInt(ds[i]);
    return n;
  }
  const controls = selected.map(x => {
    const digits = seedDigits(x.a), seed = numeral(digits);
    const initial = [x.a,x.b,x.p,target], chain = [];
    let n = seed;
    for (let i = 0; i < 9; i++) {
      const s = n.toString(), ds = [...s].reverse().map(Number);
      const row = ds.map((a,j) => a + ds[ds.length-1-j]), z = step(row);
      chain.push({index:i,n:n.toString(),width:ds.length,mod9:Number(n%9n),
        mod11:Number(n%11n),digits:ds,row,carries:z.carries,clock:z.carry,nextWidth:z.width});
      if (i < 4 && JSON.stringify(row) !== JSON.stringify(initial[i]))
        throw Error("Initial canonical row mismatch");
      n += BigInt([...s].reverse().join(""));
    }
    const e=chain[5],h=chain[6],k=chain[7],m=chain[8];
    const finalText=n.toString();
    return {...x,seed:seed.toString(),seedDigits:digits,chain,checks:{
      allInitialRows:true,
      allNewJoins:JSON.stringify(step(x.a).paired)===JSON.stringify(x.b)
        && JSON.stringify(step(x.b).paired)===JSON.stringify(x.p)
        && JSON.stringify(step(x.p).paired)===JSON.stringify(target),
      allCanonicalMod11:chain.every(z=>z.mod11===0),
      nondiv3:chain.every(z=>z.mod9%3!==0),
      widths:chain.map(z=>z.width),clocks:chain.map(z=>z.clock),
      entry:x.p[0]===4&&x.p[1]===9&&x.p[2]===15,
      fullPrefix:target.slice(0,3).join(",")==="9,9,10"
        && target.slice(3,17).every(z=>z===9)&&target[17]===4,
      F8:e.row[18]===8,nine:e.row[19]===9,
      fullNineCollar:e.row.slice(19,24).every(z=>z===9),exit10:e.row[24]===10,
      threeNG:[e,h,k].every(z=>z.clock===0),
      finalSmall:m.row.every(z=>z<=9),
      centre:[e.row[24],h.row[24],k.row[24],m.row[24]],
      currentFourth:[x.p[3],chain[2].carries[4]],
      geometry:{j:17,v:24,L:48,jAtLeast17:true,gap7:true,evenCentre:true,widthAtLeast47:true},
      finalNextPalindrome:finalText===[...finalText].reverse().join("")
    },finalNext:finalText};
  });
  return {target,preimages:ps.count,nineFifteenPreimages:ps.rows.filter(x=>x[1]===9).length,
    visits,controls};
}
