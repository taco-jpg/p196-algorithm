export default function(specText,terminalText,lateText){
  const rowsPart=specText.split("def leftRows : List (List Nat) := ")[1].split("\n\ndef leftRow")[0];
  const leftRows=JSON.parse(rowsPart);
  const terminal={};for(const m of terminalText.matchAll(/\| (\d+) => (\[\[.*\]\])/g))terminal[+m[1]]=JSON.parse(m[2]);
  const segment=lateText.split("def tree36 : PrefixTree :=")[1].split("\ndef at36")[0];
  const saved=[...segment.matchAll(/\[(\d+(?:,\d+)*)\]/g)].map(m=>m[1].split(",").map(Number));
  const seeds=saved.filter(q=>q[5]===15&&q[6]===0).sort((a,b)=>a[7]-b[7]);
  if(JSON.stringify(seeds.map(x=>x[7]))!==JSON.stringify([7,8,9,10,17,18]))throw Error("seed mismatch");
  const norm=(q,c)=>{const d=[];for(const x of q){const z=x+c;d.push(z%10);c=Math.floor(z/10)}return [d,c]};
  const row=t=>leftRows[t%8],cut=t=>Math.floor((t+3)/4),advance=t=>t%4===0?1:0;
  const low=(t,j)=>{const r=row(t),c=norm([...r,...r],0)[1];return norm(r.slice(0,j%20),c)[1]};
  const high=(t,j)=>{const r=row(t),rr=[...r].reverse(),c=norm([...rr,...rr],0)[1];return norm(r.slice(j%20).reverse(),c)[1]};
  const highDigit=(t,j)=>(row(t)[j%20]+high(t,j+1))%10;
  const raw=(t,q,c)=>{const lo=norm(q,low(t,cut(t)))[0],hi=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?highDigit(t,cut(t)+19):hi[i-1]))};
  const head=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[row(t)[cut(t)%20]];
  const edge=(t,q,z,c)=>t<240&&q.length>0&&q.every(x=>x<=18)&&z.every(x=>x<=18)&&c<=1&&norm([...q].reverse(),c)[1]===high(t,cut(t))&&(advance(t)!==1||raw(t,q,c)[0]===row((t+1)%240)[cut(t)%20]);
  const guard=(s,z)=>head(s).includes(z[0])&&(s<45||terminal[s].some(q=>q.every((v,i)=>v===z[i])))&&(s!==45||JSON.stringify(z.slice(0,4))===JSON.stringify([4,5,12,14]))&&(s!==53||z[2]!==6);
  const records=[],edges=[];
  for(const initial of seeds){const U=initial[7];let current=[initial];records.push({U,phase:36,width:8,rows:current});for(let s=36;s<53;s++){const next=new Map();for(const q of current)for(let c=0;c<=1;c++){const z=raw(s,q,c).slice(advance(s));if(edge(s,q,z,c)&&guard(s+1,z)){next.set(z.join(","),z);edges.push({U,phase:s,source:q,inward:c,target:z});}}
      current=[...next.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});records.push({U,phase:s+1,width:8-Math.floor((s+1+3)/4)+Math.floor((36+3)/4),rows:current});
    }}
  return {schema:"p196.494839.new-u36-depth8-labeled-to53.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY_NO_LEAN_INVOCATION",source_pins:{Spec:"de7351243e4138128234e625253cd72c0a45e6e8",ExceptionalPrefix:"964b3449b2540a42500384fc6acd7d3fcd5ecbaf",HeadDomains:"4ff24bf0716b9f395b5ba8ef16223f320932193e",Terminal53Finite:"cced9c2780e2b44f87c0d7d677ed5cacf8726c32",saved_LateTrees:"b585fa4e9b0a300eeefbb9f2eb1116b68c74519d"},guard:"Actual headDomain; actual terminalDomain45..53 at its own depth; actual Q45 prefix[4,5,12,14]; actual Q53[2]!=6.",seed_filter_only:true,old_census_runs:0,records,edges};
}
