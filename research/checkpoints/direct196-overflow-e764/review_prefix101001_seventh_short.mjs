// Validate the supplied short completion; reuse already audited long-row data.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const sha=b=>createHash("sha256").update(b).digest("hex");
const key=w=>w.join(",");
const canon=ws=>[...new Set(ws.map(key))].sort().join(";");
function nextWord(q){let c=0;const d=[];for(const a of q){d.push((a+c)%10);c=Math.floor((a+c)/10);}if(c!==0)d.push(c);return d.map((a,i)=>a+d[d.length-1-i]);}
const [longPath,certificatePath,longReviewPath,outputPath]=process.argv.slice(2);
const originalRaw=readFileSync(longPath),original=JSON.parse(originalRaw);
const longReview=JSON.parse(readFileSync(longReviewPath));
if(longReview.input_sha256!==sha(originalRaw)||longReview.status!=="SEMANTIC_PASS_LONG_ROWS_ONLY; short closure and Lean source pending")throw Error("long review binding");
const raw=readFileSync(certificatePath),certificate=JSON.parse(raw);
if(certificate.saved_long_data_sha256!==sha(originalRaw))throw Error("long source binding");
const targets=[[11,0,11,0,0,0,11],[11,0,11,0,0,11,0],[11,0,11,0,0,11,11]];
const originalLong=new Map();
for(const target of targets){
 const p=original.probes.find(x=>key(x.root)===key(target));if(!p)throw Error("missing original root");
 for(const row of p.rows){const old=originalLong.get(key(row.word));if(old&&canon(old.predecessors)!==canon(row.predecessors))throw Error("shared long disagreement");originalLong.set(key(row.word),row);}
}
const rows=certificate.rows,byWord=new Map(rows.map(r=>[key(r.word),r]));
if(rows.length!==byWord.size)throw Error("duplicate completed row");
const code=w=>w.reduce((a,d)=>19*a+d,1);
for(let i=0;i<rows.length;i++){
 const r=rows[i];if(r.code!==code(r.word)||r.word.some(x=>x<0||x>18)||r.word[0]<=0||!Number.isInteger(r.rank)||r.rank<0)throw Error("row/code domain");
 if(i&&rows[i-1].code>=r.code)throw Error("code order");
 const old=originalLong.get(key(r.word));
 if(r.word.length===7){if(!old||canon(r.long_predecessors)!==canon(old.predecessors))throw Error("altered long row");}
 else if(r.long_predecessors.length||r.word.length!==6)throw Error("short row longPred7");
}
for(const k of originalLong.keys())if(!byWord.has(k))throw Error("lost long row");
const shorts=[];
function product(n,p=[]){if(n===0)return [p];const a=[];for(let d=0;d<19;d++)a.push(...product(n-1,[...p,d]));return a;}
for(let n=1;n<7;n++)for(const half of product(Math.ceil(n/2))){
 if(half[0]===0)continue;
 const word=Array.from({length:n},(_,i)=>half[Math.min(i,n-1-i)]);
 if(n%2&&word[Math.floor(n/2)]%2)continue;
 shorts.push(word);
}
if(shorts.length!==10467||new Set(shorts.map(key)).size!==10467)throw Error("short domain");
const hit=shorts.map(source=>({source,target:nextWord(source)})).filter(e=>byWord.has(key(e.target))).map(e=>({...e,source_rank:byWord.get(key(e.source))?.rank,target_rank:byWord.get(key(e.target)).rank}));
for(const h of hit)if(h.source_rank===undefined||h.source_rank>=h.target_rank)throw Error("short descent");
const hitKey=e=>key(e.source)+"->"+key(e.target)+":"+e.source_rank+":"+e.target_rank;
if(certificate.short_edges.map(hitKey).sort().join(";")!==hit.map(hitKey).sort().join(";"))throw Error("short edge metadata");
let edgeCount=0;
for(const r of rows){
 const shortPred=hit.filter(e=>key(e.target)===key(r.word)).map(e=>e.source);
 if(canon(shortPred)!==canon(r.short_predecessors))throw Error("short predecessor omission");
 const ps=[...r.long_predecessors,...shortPred];
 if(ps.some(p=>!byWord.has(key(p))||byWord.get(key(p)).rank>=r.rank))throw Error("combined descent");
 const minimal=ps.length?1+Math.max(...ps.map(p=>byWord.get(key(p)).rank)):0;
 if(minimal!==r.rank)throw Error("combined rank height");
 edgeCount+=r.long_predecessors.length;
}
for(const target of targets)if(byWord.get(key(target))?.rank!==27)throw Error("target rank");
if(originalLong.size!==5528||rows.length!==5536||rows.length-originalLong.size!==8||edgeCount!==6378||hit.length!==8)throw Error("unexpected counts");
for(const [field,want] of [["long_rows_reused",5528],["long_edges",6378],["short_domain_size",10467],["short_rows_added",8]])if(certificate[field]!==want)throw Error("metadata "+field);
const report={schema:"direct196-seventh-complete-data-review-v1",status:"SEMANTIC_PASS_COMPLETE_FINITE_DATA; Lean source pending",long_source_sha256:sha(originalRaw),long_review_sha256:sha(readFileSync(longReviewPath)),certificate_sha256:sha(raw),certificate_bytes:raw.length,total_rows:rows.length,long_rows:originalLong.size,long_edges:edgeCount,short_rows:8,short_domain_size:shorts.length,short_domain_by_width:[1,2,3,4,5,6].map(n=>({width:n,count:shorts.filter(w=>w.length===n).length})),short_edges:hit,target_ranks:targets.map(target=>({target,rank:byWord.get(key(target)).rank})),maximum_rank:Math.max(...rows.map(r=>r.rank)),invalid_rows:0,scope:["Complete long inverse sets were reused from the separately source-bound independent audit; no long inverse or closure was re-enumerated here.","Every admissible exact symmetric word of widths1..6 was checked, including the even-centre constraint for odd widths.","The eight relevant short edges are exactly the saved metadata; every completed row has all long and short predecessors at strictly lower rank.","No sharpness example, compiled theorem, official replay, actual196 exclusion, new graph, or ref mutation is asserted by this finite-data review."]};
writeFileSync(outputPath,JSON.stringify(report,null,2)+"\n");
process.stdout.write(JSON.stringify(report,null,2)+"\n");

