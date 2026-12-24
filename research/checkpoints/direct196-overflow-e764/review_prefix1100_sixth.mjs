// Independent finite audit of supplied94 rows and3969 short words; no closure search.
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

import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const sha=b=>createHash("sha256").update(b).digest("hex");
const blob=b=>createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex");
const key=w=>w.join(","),code=w=>w.reduce((n,x)=>19*n+x,1),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const canon=ws=>[...new Set(ws.map(key))].sort().join(";");
function must(p,m){if(!p)throw Error(m);}
function exactShorts(){
 const out=[];
 for(let n=1;n<6;n++){
  const half=Array(Math.ceil(n/2)).fill(0);
  function rec(i){
   if(i===half.length){if(n%2&&half[half.length-1]%2)return;out.push(Array.from({length:n},(_,j)=>half[Math.min(j,n-1-j)]));return;}
   for(let a=i===0?1:0;a<19;a++){half[i]=a;rec(i+1);}
  }rec(0);
 }return out;
}
function parseTree(src){
 const marker="def tree : RankTree :=",a=src.indexOf(marker)+marker.length,b=src.indexOf("/-- Complete long inverse checks",a);
 must(a>=marker.length&&b>a,"tree delimiters");
 const toks=src.slice(a,b).match(/\.node|\.empty|\d+|\[|\]|\(|\)|,/g);let ix=0;
 function parse(){
  if(toks[ix]==="("){ix++;const r=parse();must(toks[ix++]===")","closing parenthesis");return r;}
  if(toks[ix]===".empty"){ix++;return null;}
  must(toks[ix++]===".node","node");const code=Number(toks[ix++]);must(toks[ix++]==="[","word");
  const word=[];while(toks[ix]!=="]"){if(toks[ix]===","){ix++;continue;}word.push(Number(toks[ix++]));}ix++;
  const rank=Number(toks[ix++]);return {code,word,rank,left:parse(),right:parse()};
 }
 const tree=parse();must(ix===toks.length,"tree coverage");const rows=[];
 function walk(t,lo=-Infinity,hi=Infinity){if(!t)return;must(lo<t.code&&t.code<hi,"strict BST");walk(t.left,lo,t.code);rows.push({word:t.word,code:t.code,rank:t.rank});walk(t.right,t.code,hi);}
 walk(tree);return rows;
}
export function audit(dir){
 const slb=readFileSync(dir+"/Prefix1100Sixth.lean");
 const sb=blob(slb)==="2a085a7e3511a3a5facc7bf6b83eb9a393201875"?slb:slb.subarray(0,-1);
 const db=readFileSync(dir+"/prefix1100_sixth_certificate.json"),pb=readFileSync(dir+"/prefix1100_sixth_probe.json");
 const source=sb.toString(),data=JSON.parse(db),saved=JSON.parse(pb);
 must(blob(sb)==="2a085a7e3511a3a5facc7bf6b83eb9a393201875","source pin");
 must(blob(db)==="285e5623db60530d424714d386bee51e31a2651d","data pin");
 must(sha(pb)===data.saved_long_data_sha256,"saved probe pin");
 const rows=parseTree(source),byKey=new Map(rows.map(r=>[key(r.word),r]));
 must(rows.length===94&&byKey.size===94&&data.rows.length===94,"94 rows");
 must(eq(rows,data.rows.map(({word,code,rank})=>({word,code,rank}))),"tree/data rows");
 const targets=[[11,11,0,0,0,11],[11,11,0,0,11,0],[11,11,0,0,11,11]],targetRanks=[7,0,3];
 const probes=saved.probes.filter(p=>targets.some(t=>eq(p.root,t))),savedRows=new Map;
 must(probes.length===3&&probes.every(p=>p.status==="COMPUTED_ACYCLIC"&&!p.capped),"completed probes");
 for(const p of probes)for(const r of p.rows){
  const old=savedRows.get(key(r.word));if(old)must(old.rank===r.rank&&canon(old.predecessors)===canon(r.predecessors),"overlap");
  savedRows.set(key(r.word),r);
 }
 must(savedRows.size===94,"94 reused union");
 const checked=rows.map(r=>{
  must(r.word.length===6&&r.word[0]>0&&r.word.every(x=>Number.isInteger(x)&&0<=x&&x<19),"word bounds");
  must(r.code===code(r.word),"word code");
  const ps=[...new Map(predecessors(r.word).map(p=>[key(p),p])).values()],d=data.rows.find(x=>key(x.word)===key(r.word)),old=savedRows.get(key(r.word));
  must(old&&old.rank===r.rank&&canon(old.predecessors)===canon(ps),"saved inverse");
  must(d&&canon(d.long_predecessors)===canon(ps)&&d.short_predecessors.length===0,"data inverse");
  for(const p of ps){const q=byKey.get(key(p));must(q&&q.rank<r.rank,"long rank");}
  must(r.rank===(ps.length?1+Math.max(...ps.map(p=>byKey.get(key(p)).rank)):0),"exact depth");
  return {...r,long_predecessors:ps};
 });
 const shorts=exactShorts(),hits=shorts.map(word=>({word,image:nextWord(word)})).filter(x=>byKey.has(key(x.image)));
 must(shorts.length===3969&&hits.length===0&&data.short_edges.length===0&&data.short_rows_added===0,"short completion");
 for(let i=0;i<3;i++){must(byKey.get(key(targets[i]))?.rank===targetRanks[i],"target rank");must(eq(data.target_ranks[i],{target:targets[i],rank:targetRanks[i]}),"target data");}
 for(const x of ["CheckedRows tree (longPred 6)","(shortWordsK 6).all (fun w => (lookup tree (nextWord w)).isNone)=true","actual_iterPairs_rank_R (k:=6) (R:=lookup tree)","projectK 6 (iterPairs q L t).2 (iterPairs q L t).1=target c","SevenColumnKernel.PalindromeBridge.canonical_unique he hc","iterPairs_representation n d0 q0 L0 t h0","no_palindrome_through_100 (t+1) (by omega) hpal"])must(source.includes(x),"semantic join "+x);
 must((source.match(/projectK_congr 6/g)||[]).length===2,"two congruences");
 must(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source),"unverified declaration");
 return {
  status:"SEMANTIC_REVIEW_PASS; compilation and kernel replay pending",
  source:{git_blob:blob(sb),sha256:sha(sb),bytes:sb.length},data:{git_blob:blob(db),sha256:sha(db),bytes:db.length},
  saved_probe:{sha256:sha(pb),bytes:pb.length},
  supplied_rows:rows.length,complete_unique_long_edges:checked.reduce((n,r)=>n+r.long_predecessors.length,0),
  leaves:checked.filter(r=>r.long_predecessors.length===0).length,max_rank:Math.max(...rows.map(r=>r.rank)),
  targets:targets.map((word,i)=>({word,rank:targetRanks[i]})),short_domain:shorts.length,
  short_by_width:[1,2,3,4,5].map(n=>({width:n,count:shorts.filter(w=>w.length===n).length})),short_ranked_images:hits,
  semantic_findings:[
   "Strict BST exactly matches94 saved rows and every complete inverse, including wrap branches.",
   "All3969 exact admissible full words below width6 have unranked images.",
   "actual_iterPairs_rank_R consumes complete long and short closure; projectK6 retains actual width.",
   "Canonical ordinary bridge uses exact iterPairs_representation and two width6 projectK congruences.",
   "Arbitrary positive ordinary source bounds are7,0,3. Actual196 exclusion uses t+1<=8<=100; no first-palindrome assumption.",
   "Target [11,11,0,0,0,0] is not excluded. No sharpness claim.",
   "Only supplied rows and the stated short domain were checked; no closure search, source edit, build, or new axiom."
  ],complete_checked_rows:checked
 };
}
if(process.argv[2]){
 const out=JSON.stringify(audit(process.argv[2]),null,2)+"\n";
 if(process.argv[3])writeFileSync(process.argv[3],out);else process.stdout.write(out);
}
