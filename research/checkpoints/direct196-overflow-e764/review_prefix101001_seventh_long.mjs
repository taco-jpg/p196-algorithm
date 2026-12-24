// Audit only supplied seventh-column rows; never discover or insert a new row.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const carry=(a,x)=>Math.floor((a+x)/10);
const digit=(a,x)=>(a+x)%10;
function noPred(p,x,y){
 if(p.length===0)return [[]];
 const [v,...tail]=p,out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(carry(a,z)===y&&v===digit(a,x)+digit(a,z))
   for(const s of noPred(tail,carry(a,x),z))out.push([a,...s]);
 }
 return out;
}
function ovTail(p,prev,x,y){
 if(p.length===0)return [0,1].some(z=>carry(prev,z)===y)?[[]]:[];
 const [v,...tail]=p,out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(carry(prev,z)===y&&v===digit(a,x)+digit(prev,z))
   for(const s of ovTail(tail,a,carry(a,x),z))out.push([a,...s]);
 }
 return out;
}
function predecessors(p){
 const non=noPred(p,0,0).filter(s=>s.length&&s[0]>0);
 if(!p.length||p[0]===0||p[0]>10)return non;
 const a=p[0]<=9?p[0]+9:9;
 return non.concat(ovTail(p.slice(1),a,carry(a,0),1).map(s=>[a,...s]));
}
function nextWord(q){
 let c=0;const d=[];
 for(const a of q){d.push((a+c)%10);c=Math.floor((a+c)/10);}
 if(c!==0)d.push(c);
 return d.map((a,i)=>a+d[d.length-1-i]);
}
function shortWords(){
 const out=[];
 for(let a=2;a<=18;a+=2)out.push([a]);
 for(let a=1;a<=18;a++)out.push([a,a]);
 for(let a=1;a<=18;a++)for(let b=0;b<=18;b+=2)out.push([a,b,a]);
 return out;
}
const sha=b=>createHash("sha256").update(b).digest("hex");
const key=w=>w.join(",");
const canon=ws=>[...new Set(ws.map(key))].sort().join(";");
const inputPath=process.argv[2];
const outputPath=process.argv[3];
const raw=readFileSync(inputPath),data=JSON.parse(raw);
const targets=[[11,0,11,0,0,0,11],[11,0,11,0,0,11,0],[11,0,11,0,0,11,11]];
const cache=new Map();
function inverse(w){const k=key(w);if(!cache.has(k))cache.set(k,predecessors(w));return cache.get(k);}
const union=new Map();
const reviewed=targets.map(target=>{
 const probe=data.probes.find(x=>key(x.root)===key(target));
 if(!probe||probe.status!=="COMPUTED_ACYCLIC"||probe.capped||probe.rank!==27)throw Error("root status");
 const rows=new Map(probe.rows.map(x=>[key(x.word),x]));
 if(rows.size!==probe.rows.length)throw Error("duplicate supplied row");
 let edges=0,leaves=0,maxRank=0;const errors=[];
 for(const row of rows.values()){
  if(row.word.length!==7||row.word[0]<=0||row.word.some(x=>x<0||x>18)||!Number.isInteger(row.rank)||row.rank<0)throw Error("invalid source row");
  const pred=inverse(row.word);
  if(canon(pred)!==canon(row.predecessors))errors.push({word:row.word,kind:"inverse",expected:pred,supplied:row.predecessors});
  for(const q of pred){const prior=rows.get(key(q));if(!prior||prior.rank>=row.rank)errors.push({word:row.word,kind:"rank",predecessor:q,priorRank:prior?.rank,rank:row.rank});}
  const expectedRank=pred.length?1+Math.max(...pred.map(q=>rows.get(key(q))?.rank??-1)):0;
  if(row.rank!==expectedRank)errors.push({word:row.word,kind:"nonminimal_saved_rank",expectedRank,rank:row.rank});
  const old=union.get(key(row.word));if(old&&(old.rank!==row.rank||canon(old.predecessors)!==canon(row.predecessors)))throw Error("union mismatch");
  union.set(key(row.word),row);
  edges+=new Set(pred.map(key)).size;leaves+=pred.length===0?1:0;maxRank=Math.max(maxRank,row.rank);
 }
 if(errors.length)throw Error(JSON.stringify(errors.slice(0,20)));
 return {target,status:probe.status,supplied_rows:rows.size,complete_inverse_edges:edges,empty_inverse_rows:leaves,target_rank:rows.get(key(target)).rank,max_rank:maxRank,invalid_rows:errors.length};
});
const report={schema:"direct196-supplied-seventh-row-review-v1",status:"SEMANTIC_PASS_LONG_ROWS_ONLY; short closure and Lean source pending",input_path:inputPath,input_sha256:sha(raw),input_bytes:raw.length,reviewed_roots:reviewed,distinct_supplied_long_rows:union.size,distinct_inverse_evaluations:cache.size,union_edges:[...union.values()].reduce((n,r)=>n+new Set(inverse(r.word).map(key)).size,0),scope:["Only the three supplied acyclic roots were reviewed; the remaining cyclic probe was not evaluated.","Each supplied predecessor set was compared with the complete existing two-carry inverse relation.","All supplied descendants stay inside their own saved set and strictly lower the saved rank; ranks are exactly the longest-path heights of these finite saved sets.","Shared rows were reused by memoized validation; no search, closure enlargement, new trajectory, Lean build, or ref mutation occurred."],inverse_reference:"P196.Agent104P620Witness.PrefixInverse / Agent117.forwardPrefix_mem_prefixPredecessors; fixed existing arithmetic transducer"};
writeFileSync(outputPath,JSON.stringify(report,null,2)+"\n");
process.stdout.write(JSON.stringify(report,null,2)+"\n");

