// Independent bounded review of the supplied 128 rows and 549 exact short inputs.
// No search or closure enlargement.
import {readFileSync} from "node:fs";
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
export function audit(source,dataText){

const src=source, data=JSON.parse(dataText);
const keyDef="def tree : RankTree :=";
const start=src.indexOf(keyDef)+keyDef.length;
const end=src.indexOf("/-- Complete long rows",start);
if(start<keyDef.length||end<start)throw Error("missing tree");
const toks=src.slice(start,end).match(/\.node|\.empty|\d+|\[|\]|\(|\)|,/g);
let ix=0;
function parse(){
 if(toks[ix]==="("){ix++;const r=parse();if(toks[ix++]!==")")throw Error("closing parenthesis");return r;}
 if(toks[ix]===".empty"){ix++;return null;}
 if(toks[ix++]!==".node")throw Error("node");
 const key=Number(toks[ix++]);if(toks[ix++]!=="[")throw Error("list");
 const word=[];while(toks[ix]!=="]"){if(toks[ix]===","){ix++;continue;}word.push(Number(toks[ix++]));}ix++;
 const rank=Number(toks[ix++]);return {key,word,rank,left:parse(),right:parse()};
}
const tree=parse();if(ix!==toks.length)throw Error("extra tree tokens");
const rows=[];
function walk(n,lo=-Infinity,hi=Infinity){if(!n)return;if(!(lo<n.key&&n.key<hi))throw Error("BST order");rows.push({code:n.key,word:n.word,rank:n.rank});walk(n.left,lo,n.key);walk(n.right,n.key,hi);}
walk(tree);
const code=w=>w.reduce((a,d)=>19*a+d,1), key=w=>w.join(",");
if(rows.some(r=>r.code!==code(r.word)))throw Error("bad word key");
if(rows.some(r=>![4,5].includes(r.word.length)||r.word[0]<=0||r.word.some(x=>x<0||x>=19)))throw Error("invalid bounded word");
const byword=new Map(rows.map(r=>[key(r.word),r]));
const ranks=new Map(rows.map(r=>[key(r.word),r.rank]));
const canon=ws=>ws.map(key).sort().join(";");
const checks=rows.map(r=>({...r,long_predecessors:r.word.length===5?predecessors(r.word):[]}));
const invalid=checks.flatMap(r=>r.long_predecessors.filter(p=>!ranks.has(key(p))||ranks.get(key(p))>=r.rank).map(p=>({target:r.word,predecessor:p})));
const shorts=shortWords();
for(let a=1;a<=18;a++)for(let b=0;b<=18;b++)shorts.push([a,b,b,a]);
const hits=shorts.map(word=>({source:word,target:nextWord(word)})).filter(r=>ranks.has(key(r.target))).map(r=>({...r,source_rank:ranks.get(key(r.source)),target_rank:ranks.get(key(r.target))}));
if(hits.some(r=>r.source_rank===undefined||r.source_rank>=r.target_rank))throw Error("short rank failure");
const mismatches=[];
for(const r of checks){
 const d=data.rows.find(x=>key(x.word)===key(r.word));
 if(!d||d.code!==r.code||d.rank!==r.rank||canon(d.long_predecessors)!==canon(r.long_predecessors))mismatches.push({word:r.word,kind:"row"});
 const ps=hits.filter(h=>key(h.target)===key(r.word)).map(h=>h.source);
 if(!d||canon(d.short_predecessors)!==canon(ps))mismatches.push({word:r.word,kind:"short"});
}
if(rows.length!==128||byword.size!==128||data.rows.length!==128||rows.filter(r=>r.word.length===5).length!==122||rows.filter(r=>r.word.length===4).length!==6||shorts.length!==549||ranks.get("11,0,11,11,0")!==8||ranks.get("11,0,11,11,11")!==8||invalid.length||mismatches.length||hits.length!==6)throw Error(JSON.stringify({invalid,mismatches,rows:rows.length,shorts:shorts.length,hits}));
let n=1000n;const trajectory=[n.toString()];
for(let t=0;t<8;t++){n+=BigInt(n.toString().split("").reverse().join(""));trajectory.push(n.toString());}
const digitWord=n.toString().split("").reverse().map(Number);
const pairs=digitWord.map((a,i)=>a+digitWord[digitWord.length-1-i]);
if(n!==605605n||key(pairs.slice(0,5))!=="11,0,11,11,0")throw Error("sharpness");
return {status:"SEMANTIC_REVIEW_PASS; Lean compilation pending",supplied_tree_rows:rows.length,width5_rows:rows.filter(r=>r.word.length===5).length,width4_rows:rows.filter(r=>r.word.length===4).length,complete_long_edges:checks.reduce((n,r)=>n+r.long_predecessors.length,0),max_rank:Math.max(...rows.map(r=>r.rank)),target_ranks:data.target_ranks,short_domain_size:shorts.length,short_domain_by_width:[1,2,3,4].map(w=>({width:w,count:shorts.filter(s=>s.length===w).length})),short_ranked_transitions:hits,exact_data_mismatches:mismatches,invalid_edges:invalid,sharpness:{ordinary_source:1000,time:8,target:605605,trajectory,pair_word:pairs,projectK5:pairs.slice(0,5),earlier_palindromes_allowed:true},scope:["Only supplied rows were checked; no closure enlargement or search.","Long rows use the complete two-carry inverse; short rows use every admissible exact complete word below width5.","Ordinary ancestry retains Canonical and projectK; actual196 exclusion uses the existing finite100 theorem."],complete_inverse_rows:checks};

}
if(process.argv[2]&&process.argv[3])process.stdout.write(JSON.stringify(audit(readFileSync(process.argv[2],"utf8"),readFileSync(process.argv[3],"utf8")),null,2)+"\n");
