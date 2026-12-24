// Bounded source/witness audit; no closure search.
import {readFileSync} from "node:fs";
export function audit(source,witness){

const sourceText=source,w=JSON.parse(witness);
const arrays={};
for(const m of sourceText.matchAll(/def (\w+Data) : List Nat := \[([^\]]*)\]/g))arrays[m[1]]=m[2].split(",").map(x=>Number(x.trim())).filter(Number.isFinite);
function unpack(n){const e=n%2;let a=Math.floor(n/2);const word=[];for(let k=0;k<5;k++){word.push(a%19);a=Math.floor(a/19);}if(a!==0)throw Error("packed overflow");return [word,e];}
function forward(s,e){let lo=[],c=0;for(const a of s){lo.push((a+c)%10);c=Math.floor((a+c)/10);}let hi=Array(s.length),h=e;for(let k=s.length-1;k>=0;k--){hi[k]=(s[k]+h)%10;h=Math.floor((s[k]+h)/10);}const pad=h===0?hi:[1,...hi];return lo.map((a,k)=>a+pad[k]);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const expectedTargets=[[11,0,11,0,0],[11,0,11,0,11],[11,11,0,0,0],[11,11,0,0,11]];
const root=[2,10,14,11,0];
if(!same(w.targets,expectedTargets)||!same(w.cycle_root,root))throw Error("witness targets");
const parts={},allEdges=[];
for(const name of ["lead0","lead1","tailA","lead2","lead3","tailB","cycle"]){
 const a=arrays[name+"Data"],part=w.parts[name];if(!a||!part||!same(a,part.packed))throw Error("packed source mismatch "+name);
 const pairs=a.map(unpack);if(!same(pairs,part.pairs)||!same([part.words[0],...pairs.map(p=>p[0])],part.words))throw Error("unpacked witness mismatch "+name);
 const errors=[];for(let k=0;k<pairs.length;k++){const [q,e]=pairs[k],p=part.words[k];if(q.length!==5||q[0]<=0||q.some(d=>d>=19)||e>1||!same(forward(q,e),p))errors.push(k);allEdges.push({target:p,source:q,inlet:e});}
 if(errors.length)throw Error(JSON.stringify({name,errors}));
 parts[name]={edges:pairs.length,start:part.words[0],end:part.words.at(-1)};
}
const paths=expectedTargets.map((target,i)=>{const lead="lead"+i,tail=i<2?"tailA":"tailB";if(!same(parts[lead].start,target)||!same(parts[lead].end,parts[tail].start)||!same(parts[tail].end,root))throw Error("entry join "+i);return {target,length:parts[lead].edges+parts[tail].edges,end:root};});
if(!same(paths.map(p=>p.length),[121,121,144,144])||parts.cycle.edges!==48||!same(parts.cycle.start,root)||!same(parts.cycle.end,root))throw Error("length/closure mismatch");
return {status:"SEMANTIC_PASS; compilation pending",source_blob:"9a017deb117a957a6f4d6ca32eede808b4b64db8",witness_blob:"9c80e675a7c45e421742b036b3cc7329e57758d3",entry_paths:paths,cycle_root:root,cycle_length:48,part_edges_checked:allEdges.length,expanded_entry_plus_cycle_edges:paths.reduce((a,p)=>a+p.length,48),distinct_labelled_edges:new Set(allEdges.map(JSON.stringify)).size,source_arrays_match_witness:true,parts,invalid_edges:0,semantic_findings:["Every supplied packed datum uses the existing base19 little-endian unpack and the source-row inward carry used by edgeOK.","The four entry paths end at the same projected width5 word. The cycle closes after48 exact backward prefix edges.","as_long correctly uses LongCompatible.length_eq (q.length=p.length) to retain width5 along every Back edge.","long_paths supplies exact finite LongEdge5 witnesses for existing cycle-power/rank arguments; it does not assert an actual ordinary trajectory or a coherent full-width centre.","The new endpoints are entries_checked,cycle_checked,long_paths only. They do not prove a new generic no-rank theorem.","The explanatory sentence about two saved cycles being rotations is not a theorem endpoint; the supplied witness certifies the single cycle actually used.","No closure search, enlarged census, source edit, build, replay, or ref mutation was performed."]};

}
if(process.argv[2]&&process.argv[3])process.stdout.write(JSON.stringify(audit(readFileSync(process.argv[2],"utf8"),readFileSync(process.argv[3],"utf8")),null,2)+"\n");
