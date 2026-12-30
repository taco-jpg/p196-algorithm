export default function computeFifth45(specText,terminalText) {
 const leftRows=JSON.parse(specText.split("def leftRows : List (List Nat) := ")[1].split("\n\ndef leftRow")[0]);
 const terminal={};for(const m of terminalText.matchAll(/\| (\d+) => (\[\[.*\]\])/g))terminal[+m[1]]=JSON.parse(m[2]);
 const norm=(q,c)=>{const d=[];for(const x of q){const z=x+c;d.push(z%10);c=Math.floor(z/10)}return[d,c]};
 const row=t=>leftRows[t%8],cut=t=>Math.floor((t+3)/4),advance=t=>t%4===0?1:0;
 const low=(t,j)=>{const r=row(t),c=norm([...r,...r],0)[1];return norm(r.slice(0,j%20),c)[1]};
 const high=(t,j)=>{const r=row(t),rr=[...r].reverse(),c=norm([...rr,...rr],0)[1];return norm(r.slice(j%20).reverse(),c)[1]};
 const highDigit=(t,j)=>(row(t)[j%20]+high(t,j+1))%10;
 const raw=(t,q,c)=>{const lo=norm(q,low(t,cut(t)))[0],hi=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?highDigit(t,cut(t)+19):hi[i-1]))};
 const head=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[row(t)[cut(t)%20]];
 const edge=(t,q,z,c)=>t<240&&q.length>0&&q.every(x=>x<=18)&&z.every(x=>x<=18)&&c<=1&&norm([...q].reverse(),c)[1]===high(t,cut(t))&&(advance(t)!==1||raw(t,q,c)[0]===row((t+1)%240)[cut(t)%20]);
 const pairDomain=[[10,2],[10,4],[10,5],[10,6],[10,7],[14,10],[14,11],[14,12],[14,14],[14,15]];
 const guard=(s,z)=>head(s).includes(z[0])&&terminal[s].some(q=>q.every((v,i)=>v===z[i]))&&(s!==53||z[2]!==6&&pairDomain.some(([a,b])=>a===z[1]&&b===z[2]));
 const records=[],edges=[];
 for(let X=0;X<19;X++){
   let current=[[4,5,12,14,X]];records.push({X,phase:45,width:5,rows:current});
   for(let s=45;s<53;s++){
     const next=new Map();
     for(const q of current)for(let c=0;c<=1;c++){
       const z=raw(s,q,c).slice(advance(s));
       if(edge(s,q,z,c)&&guard(s+1,z)){next.set(z.join(","),z);edges.push({X,phase:s,source:q,inward:c,target:z});}
     }
     current=[...next.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
     records.push({X,phase:s+1,width:5-Math.floor((s+4)/4)+Math.floor(48/4),rows:current});
   }
 }
 return {schema:"p196.494839.new-q45-fifth-labeled-to53.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",source_pins:{Spec:"de7351243e4138128234e625253cd72c0a45e6e8",ExceptionalPrefix:"964b3449b2540a42500384fc6acd7d3fcd5ecbaf",HeadDomains:"4ff24bf0716b9f395b5ba8ef16223f320932193e",Terminal53Finite:"cced9c2780e2b44f87c0d7d677ed5cacf8726c32",Terminal53CarryDomain:"4ccc4d96aa19b7f2a6830675cf6ce48643ddd8c2"},guard:"Actual head/terminal domains at46..53; accepted pairDomain and phase53-third!=6 at53; original Q45.take4 fixed, all19 fifth values individually labeled.",new_diagnostic_runs:1,old_census_runs:0,pairDomain,records,edges};
};
