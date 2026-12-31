function inversePrefixToolkit() {
  const natSub=(a,b)=>Math.max(0,a-b);
  function flat(a,b,rs) {
    if(rs.length===0)return [[]];
    const r=rs[0],tail=rs.slice(1),out=[];
    for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++){
      const q=Math.floor(natSub(natSub(r+10*(ap+b),a),bp)/2);
      if(q<=18&&Math.floor((q+a)/10)===ap&&Math.floor((q+bp)/10)===b&&(q+a)%10+(q+bp)%10===r)
        for(const t of flat(ap,bp,tail))out.push([q,...t]);
    }return out;
  }
  function grow(p,a,b,rs) {
    if(rs.length===0)return [0,1].some(z=>Math.floor((p+z)/10)===b) ? [[]] : [];
    const r=rs[0],tail=rs.slice(1),out=[];
    for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++){
      const q=natSub(natSub(r+10*ap,(p+bp)%10),a);
      if(q<=18&&Math.floor((q+a)/10)===ap&&Math.floor((p+bp)/10)===b&&(q+a)%10+(p+bp)%10===r)
        for(const t of grow(q,ap,bp,tail))out.push([q,...t]);
    }return out;
  }
  function roots(p) {
    if(!p.length)return [[]];
    const a=flat(0,0,p);
    for(let q=0;q<=18;q++)if(q%10+1===p[0])
      for(const t of grow(q,Math.floor(q/10),1,p.slice(1)))a.push([q,...t]);
    return a.filter(q=>q[0]>0);
  }
  function layer(ps,limit=5000) {
    const map=new Map();
    for(const p of ps)for(const q of roots(p)){
      map.set(q.join(","),q);if(map.size>limit)throw Error("STATE_CAP");
    }
    return [...map.values()].sort((a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;});
  }
  return {flat,grow,roots,layer};
}
function existingTreeLookup(D) {
 const defs={};
 for(const v of Object.values(D))for(const m of v.complete_source.matchAll(/^def (fset|leaf\d+) : CodeTree := (.*)$/gm))defs[m[1]]=m[2];
 function parse(s){
  const ts=s.match(/\(|\)|\.node|\.empty|leaf\d+|\d+/g)||[];let i=0;
  function p(){const t=ts[i++];if(t===".empty")return null;if(/^leaf\d+$/.test(t||""))return{ref:t};
   if(t!=="("||ts[i++]!==".node")throw Error("SYNTAX");
   const key=Number(ts[i++]),rank=Number(ts[i++]),left=p(),right=p();if(ts[i++]!==")")throw Error("PAREN");return{key,rank,left,right};}
  const out=p();if(i!==ts.length)throw Error("TRAILING");return out;
 }
 const trees=Object.fromEntries(Object.entries(defs).map(([k,v])=>[k,parse(v)]));
 return function contains(head){
  const key=19**3+head[0]*19**2+head[1]*19+head[2],path=[];let n=trees.fset;
  while(n){if(n.ref){path.push(n.ref);n=trees[n.ref];if(n===undefined)throw Error("UNRESOLVED");continue;}
   path.push(n.key);if(key===n.key)return{head,key,present:true,path};n=key<n.key?n.left:n.right;
  }return{head,key,present:false,path};
 };
}
function filteredInverseSearch(D,targets,depth=32,limit=5000) {
 const kit=inversePrefixToolkit(),member=existingTreeLookup(D),queries=new Map();
 function allowed(p){const h=p.slice(0,3),k=h.join(",");if(!queries.has(k))queries.set(k,member(h));return queries.get(k).present;}
 const results=[];
 for(const target of targets){
  let cur=[target],layers=[cur],excluded=[],counts=[1],seen=new Map([[JSON.stringify(cur),0]]),status="DEPTH_LIMIT",at=0,first=null;
  for(let i=1;i<=depth;i++){
   at=i;let raw;
   try{raw=kit.layer(cur,limit)}catch(e){status=String(e).includes("STATE_CAP")?"STATE_CAP":"ERROR";break;}
   excluded.push(raw.filter(p=>!allowed(p)));
   cur=raw.filter(allowed);layers.push(cur);counts.push(cur.length);
   if(!cur.length){status="EMPTY";break;}
   const k=JSON.stringify(cur);
   if(seen.has(k)){status="REPEATED_ABSTRACT_LAYER";first=seen.get(k);break;}
   seen.set(k,i);
  }
  results.push({target,status,depth:at,first,counts,layers,excluded});
 }
 return{schema:"p196.direct196.filtered-inverse-prefix.exploration.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",generic_source:"NEW_TERMINAL_CLOSED_VERSION_SOURCE_ONLY",forward_snapshot:"5ad14b48897361f9e39402e34f7c69836560e5cb",results,queries:[...queries.values()],qualification:"Every future actual-row theorem needs its OWN orbit index at least100. Membership is not actual occurrence. No accepted forward graph is recomputed."};
}

function cutsetSearch(D,cuts,targets,depth=40,limit=5000) {
 const kit=inversePrefixToolkit(),member=existingTreeLookup(D),queries=new Map();
 function cause(p){
  const h=p.slice(0,3),k=h.join(",");
  if(!queries.has(k))queries.set(k,member(h));
  if(!queries.get(k).present)return{kind:"existing_forward_absence",head:h};
  const c=cuts.find(c=>c.prefix.every((v,i)=>p[i]===v));
  return c?{kind:"existing_dead_cylinder",prefix:c.prefix,source:c.source,definition:c.definition}:null;
 }
 const results=[];
 for(const target of targets){
  let cur=[target],layers=[cur],excluded=[],counts=[1],status="DEPTH_LIMIT",at=0;
  for(let i=1;i<=depth;i++){
   at=i;let raw;try{raw=kit.layer(cur,limit)}catch(e){status="STATE_CAP";break;}
   const keep=[],bad=[];
   for(const p of raw){const why=cause(p);if(why)bad.push({prefix:p,cause:why});else keep.push(p);}
   excluded.push(bad);cur=keep;layers.push(cur);counts.push(cur.length);
   if(!cur.length){status="EMPTY";break;}
  }
  results.push({target,status,depth:at,counts,layers,excluded});
 }
 return{schema:"p196.direct196.terminal-closed.checked-cuts.inverse-exploration.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",results,cuts,queries:[...queries.values()],qualification:"Existing checked generic APIs support potential tail-chain lemmas; those new applications are not yet compiled. Every selected inverse row must satisfy its own time guard; conservative own time>=100 suffices for the listed existing cuts. No actual occurrence follows from surviving prefixes."};
}
