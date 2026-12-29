function literalRankTree436(source) {
 const marker="def rankTree : RankTree :=";
 const i=source.indexOf(marker);if(i<0)throw Error("rankTree declaration absent");
 const next=source.indexOf("\ndef ",i+marker.length);if(next<0)throw Error("rankTree end marker absent");
 const expr=source.slice(i+marker.length,next).trim();
 const tokens=[];const re=/\s+|RankTree\.(?:node|empty)|\d+|[\[\](),]/gy;
 let at=0;
 while(at<expr.length){re.lastIndex=at;const m=re.exec(expr);if(!m)throw Error("Unexpected tree token at "+at+": "+expr.slice(at,at+40));at=re.lastIndex;if(!/^\s+$/.test(m[0]))tokens.push(m[0]);}
 let t=0;const nodes=[];
 const take=x=>{if(tokens[t]!==x)throw Error("Expected "+x+" at token"+t+", got "+tokens[t]);t++;};
 const nat=()=>{const x=tokens[t++];if(!/^\d+$/.test(x||""))throw Error("Nat token");return Number(x);};
 function tree(){
  if(tokens[t]==="("){t++;const a=tree();take(")");return a;}
  if(tokens[t]==="RankTree.empty"){t++;return null;}
  take("RankTree.node");const pivot=nat();take("[");const word=[];
  if(tokens[t]!=="]"){word.push(nat());while(tokens[t]===","){t++;word.push(nat());}}
  take("]");const rank=nat(),left=tree(),right=tree();
  const node={pivot,word,rank,left,right};nodes.push({pivot,word,rank});return node;
 }
 const root=tree();if(t!==tokens.length)throw Error("Trailing tree tokens "+tokens.slice(t,t+10).join(" "));
 return {expression:expr,root,nodes};
}
function literalLookup436(root,word){
 const key=word.reduce((a,d)=>19*a+d,1),trace=[];let p=root;
 while(p){trace.push({pivot:p.pivot,word:p.word,rank:p.rank});
  if(key<p.pivot)p=p.left;else if(p.pivot<key)p=p.right;
  else return {word,key,rank:JSON.stringify(word)===JSON.stringify(p.word)?p.rank:null,trace};
 }
 return {word,key,rank:null,trace};
}