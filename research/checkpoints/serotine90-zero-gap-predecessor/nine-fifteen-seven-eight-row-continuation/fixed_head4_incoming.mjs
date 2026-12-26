
// Fixed odd-width target rows only. Their positive head1..9 determines the growing incoming head as targetHead+9.
// Each target is fixed, odd-width, symmetric. No new joint-state closure.
function checkFixedSmallOuterTargets(controls) {
 const val=d=>d.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
 const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function normalize(q){let c=0;const ds=[],cs=[0];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);cs.push(c);}if(c)ds.push(c);return {digits:ds,number:val(ds),carry:cs,clock:c,row:pair(ds)};}
 function realize(q){
  let states=new Map([[0,[]]]);
  for(let i=0;i<Math.floor(q.length/2);i++){
   const j=q.length-1-i,next=new Map();
   for(const [r,choices] of states)for(let lo=Math.max(0,q[i]-9);lo<=Math.min(9,q[i]);lo++){
    const hi=q[i]-lo;if(i===0&&hi===0)continue;
    const n=((r+(i%2?-1:1)*lo+(j%2?-1:1)*hi)%11+11)%11;
    if(!next.has(n))next.set(n,choices.concat([[lo,hi]]));
   }states=next;
  }
  const mid=q.length%2?q[Math.floor(q.length/2)]/2:null;
  let chosen=null;
  for(const [r,z] of states){if(mid!==null&&!Number.isInteger(mid))throw Error("odd centre");
   const total=((r+(mid===null?0:(Math.floor(q.length/2)%2?-1:1)*mid))%11+11)%11;
   if(total===0){chosen=z;break;}if(chosen===null)chosen=z;
  }
  if(chosen===null)throw Error("no canonical split");
  const d=Array(q.length).fill(0);chosen.forEach((z,i)=>{d[i]=z[0];d[q.length-1-i]=z[1];});
  if(mid!==null)d[Math.floor(q.length/2)]=mid;
  return d;
 }
 function finish(z,clock,target,c){
  const U=target.length-clock;
  const row=z.half.concat(z.half.slice(0,U%2?-1:undefined).reverse());
  const d=realize(row),n=val(d),nr=normalize(row);
  if(row.length!==U||nr.clock!==clock||!same(nr.row,target)||n+reverse(n)!==nr.number)throw Error("fixed incoming reconstruction");
  if(nr.number+reverse(nr.number)!==BigInt(c.numbers[1]))throw Error("same downstream");
  const nums=[n,nr.number,...c.numbers.slice(1).map(BigInt)];
  return {source_row:row,source_digits:d,source_number:String(n),reached_number:String(nr.number),
   source_width:U,clock,source_head:row[0],numbers:nums.map(String),
   mod11:nums.map(x=>Number(x%11n)),mod9:nums.map(x=>Number(x%9n)),
   same_full_target_row:true,same_later_numbers:true,
   numeric_edges:nums.slice(0,-1).every((x,i)=>x+reverse(x)===nums[i+1])};
 }
 function ng(target,c){
  const L=target.length,m=Math.floor(L/2);
  let cur=new Map([["0/0",{lo:0,hi:0,half:[]}]]),counts=[1],frontiers=[];
  for(let i=0;i<=m;i++){
   const next=new Map(),edges=[];
   for(const [key,z] of cur)for(let x=0;x<=18;x++)for(let nh=0;nh<2;nh++){
    const nl=Math.floor((x+z.lo)/10);
    if(z.hi!==Math.floor((x+nh)/10)||(x+z.lo)%10+(x+nh)%10!==target[i]||(i===0&&x===0))continue;
    const centre=i===m,allowed=!centre||(x%2===0&&nl===z.hi&&nh===z.lo);
    edges.push([key,x,nl,nh,allowed]);
    if(allowed){const to=nl+"/"+nh;if(!next.has(to))next.set(to,{lo:nl,hi:nh,half:z.half.concat(x)});}
   }
   frontiers.push({i,target:target[i],from:[...cur.keys()],edges,to:[...next.keys()]});cur=next;counts.push(cur.size);
  }
  return {clock:0,exists:cur.size>0,counts,frontiers,controls:[...cur.values()].map(z=>finish(z,0,target,c))};
 }
 function growing(target,c){
  const U=target.length-1,m=U/2;
  if(!Number.isInteger(m)||m<1||target[0]<1||target[0]>9)throw Error("growing target shape");
  const head=target[0]+9;
  let cur=new Map([[head+"/1/0",{prev:head,lo:1,hi:0,half:[head]}],[head+"/1/1",{prev:head,lo:1,hi:1,half:[head]}]]),counts=[2],frontiers=[];
  for(let i=1;i<m;i++){
   const next=new Map(),edges=[];
   for(const [key,z] of cur)for(let x=0;x<=18;x++)for(let nh=0;nh<2;nh++){
    if(z.hi!==Math.floor((x+nh)/10))continue;
    const nl=Math.floor((x+z.lo)/10);
    if((x+z.lo)%10+(z.prev+z.hi)%10!==target[i])continue;
    const to=x+"/"+nl+"/"+nh;edges.push([key,x,nl,nh,to]);
    if(!next.has(to))next.set(to,{prev:x,lo:nl,hi:nh,half:z.half.concat(x)});
   }
   frontiers.push({i,target:target[i],from:[...cur.keys()],edges,to:[...next.keys()]});cur=next;counts.push(cur.size);
  }
  const final=[...cur.values()].filter(z=>z.lo===z.hi&&2*((z.prev+z.lo)%10)===target[m]);
  return {clock:1,exists:final.length>0,counts,frontiers,even_source_meeting:{i:m,target:target[m],before:[...cur.values()].map(z=>[z.prev,z.lo,z.hi]),accepted:final.map(z=>[z.prev,z.lo,z.hi])},controls:final.map(z=>finish(z,1,target,c))};
 }
 return {schema:"p196-fixed-small-outer-older-tests-v1",status:"COMPUTATIONAL_ONLY",
  targets:controls.map(c=>({product_key:c.key,j:c.j,target_width:c.rows[0].length,target_row:c.rows[0],nongrowing:ng(c.rows[0],c),growing:growing(c.rows[0],c)})),
  scope:"Complete incoming existence for these fixed paired rows only. Canonical digit splits may change the first reached number while all subsequent original numbers stay exact. No actual196 occurrence or uniform exclusion."};
}
