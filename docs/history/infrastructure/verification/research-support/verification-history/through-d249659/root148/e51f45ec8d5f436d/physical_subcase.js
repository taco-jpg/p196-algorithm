
function residualInverseToolkit(){
 const d=x=>x%10,c=x=>Math.floor(x/10),fm=new Map(),gm=new Map(),rm=new Map();
 function flat(a,b,rs){const key=JSON.stringify([a,b,rs]);if(fm.has(key))return fm.get(key);if(!rs.length)return[[]];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(q+bp)===b&&d(q+a)+d(q+bp)===r)
   for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
  fm.set(key,out);return out;
 }
 function grow(p,a,b,rs){const key=JSON.stringify([p,a,b,rs]);if(gm.has(key))return gm.get(key);if(!rs.length)return[0,1].some(z=>c(p+z)===b)?[[]]:[];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(p+bp)===b&&d(q+a)+d(p+bp)===r)
   for(const suffix of grow(q,ap,bp,tail))out.push([q,...suffix]);
  gm.set(key,out);return out;
 }
 function roots(p){const key=JSON.stringify(p);if(rm.has(key))return rm.get(key);if(!p.length)return[[]];const out=flat(0,0,p).map(q=>q.slice());
  for(let q=0;q<=18;q++)if(d(q)+1===p[0])for(const suffix of grow(q,c(q),1,p.slice(1)))out.push([q,...suffix]);
  const positive=out.filter(q=>q[0]>0);rm.set(key,positive);return positive;
 }
 function layer(ps,cap){const out=[],seen=new Set();for(let i=ps.length-1;i>=0;i--){const r=roots(ps[i]);for(let j=r.length-1;j>=0;j--){const k=JSON.stringify(r[j]);if(!seen.has(k)){seen.add(k);out.push(r[j]);if(out.length>cap)return{status:"STATE_CAP",cap,partial_count:out.length};}}}return{status:"COMPLETE",values:out.reverse()};}
 return {roots,flat,grow,layer};
}

function checkLowOnePhysicalSubcase(){
 const rows=[], weakRows=[];
 for(let k=0;k<=1;k++)for(let x=0;x<=18;x++)for(let wc=0;wc<=1;wc++)
 for(let zc=0;zc<=1;zc++){
  const z=x%10+3+k;
  if(Math.floor((x+wc)/10)!==k || Math.floor((z+zc)/10)!==1)continue;
  weakRows.push({k,x,wc,zc,z});
  for(let yc=0;yc<=1;yc++){
   const y=(z+1)%10+(z+zc)%10,d=y%10+(y+yc)%10;
   if(z>18||y>18||d>18||Math.floor((y+yc)/10)!==0)continue;
   rows.push({a:0,u:1,k,x,wc,zc,yc,z,y,d,head:[12,3,13,9,3,x]});
  }
 }
 const values=[...new Set(rows.map(r=>r.x))].sort((a,b)=>a-b);
 const weakValues=[...new Set(weakRows.map(r=>r.x))].sort((a,b)=>a-b);
 const initial=values.map(x=>[12,3,13,9,3,x]),layers=[initial],kit=residualInverseToolkit();
 for(let depth=1;depth<=4;depth++){
  const next=kit.layer(layers[layers.length-1],4000);
  if(next.status!=="COMPLETE")throw Error("unexpected bound");
  layers.push(next.values);
 }
 return {schema:"p196.case100.low-one.sixth-physical-check.v1",
 status:layers[4].length===0?"FINITE_LOCAL_EMPTY_AT_DEPTH4":"NOT_EMPTY",
 fixed_bits:{a:0,u:1},records:rows,record_count:rows.length,
 weak_scalar_records:weakRows,weak_record_count:weakRows.length,
 values,weak_values:weakValues,counts:layers.map(x=>x.length),layers,
 inverse_method:"Independent direct original coefficient equations, q=0..18 and both carry bits. Growing terminal requires an actual possible next carry. Root inverse implementation is not called.",
 order:"Lean-compatible flat then growing enumeration and last-occurrence deduplication.",
 scope:"Four new six-column layers only. No old accepted certificate, Fwd table, unrelated bit group, or whole graph is recomputed.",
 native_actions:0,accepted_provider_replays:0,accepted_certificate_executions:0,
 qualification:"Local arithmetic overapproximation and source validation, not an actual-occurrence assertion or Lean acceptance."};
}
