// Independent bounded review of Direct196Overflow.Prefix11011.
// Reads the supplied Lean tree only; it does not search for or enlarge a closure.
import { readFileSync } from "node:fs";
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
export function audit(source) {
 const start=source.indexOf("def tree : RankTree :=")+"def tree : RankTree :=".length;
 const end=source.indexOf("/-- The first check",start);
 if(start<"def tree : RankTree :=".length||end<start)throw Error("missing tree");
 const toks=source.slice(start,end).match(/\.node|\.empty|\d+|\[|\]|\(|\)|,/g);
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
 function walk(n,lo=-Infinity,hi=Infinity){if(!n)return;if(!(lo<n.key&&n.key<hi))throw Error("BST order");rows.push({key:n.key,word:n.word,rank:n.rank});walk(n.left,lo,n.key);walk(n.right,n.key,hi);}
 walk(tree);
 const code=w=>w.reduce((a,d)=>19*a+d,1);
 if(rows.some(r=>r.key!==code(r.word)))throw Error("bad word key");
 if(rows.some(r=>r.word.length!==4||r.word[0]<=0||r.word.some(x=>x<0||x>=19)))throw Error("invalid bounded word");
 const ranks=new Map(rows.map(r=>[r.word.join(","),r.rank]));
 const checks=rows.map(r=>({...r,predecessors:predecessors(r.word)}));
 const invalid=checks.flatMap(r=>r.predecessors.filter(p=>!ranks.has(p.join(","))||ranks.get(p.join(","))>=r.rank).map(p=>({target:r.word,predecessor:p})));
 const shorts=shortWords(),hits=shorts.map(word=>({word,next:nextWord(word)})).filter(r=>ranks.has(r.next.join(",")));
 if(rows.length!==16||ranks.size!==16||ranks.get("11,11,0,11")!==7||invalid.length||hits.length)throw Error("certificate review failed");
 return {rows:rows.length,target_rank:ranks.get("11,11,0,11"),max_rank:Math.max(...rows.map(r=>r.rank)),complete_inverse_rows:checks,empty_inverse_rows:checks.filter(r=>!r.predecessors.length).map(r=>r.word),short_source_count:shorts.length,short_ranked_images:hits,invalid_edges:invalid,ranked_words_all_nonsymmetric:rows.every(r=>r.word.join(",")!==r.word.slice().reverse().join(","))};
}
if(process.argv[2])process.stdout.write(JSON.stringify(audit(readFileSync(process.argv[2],"utf8")),null,2)+"\n");
