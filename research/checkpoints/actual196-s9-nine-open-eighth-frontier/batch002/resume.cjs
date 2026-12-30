"use strict";
const inverse = (function(target){
 const ngMemo=new Map(),gMemo=new Map(),cy=(a,x)=>Math.floor((a+x)/10),ld=(a,x)=>(a+x)%10;
 function ng(i,x,y){const key=i+":"+x+":"+y;if(ngMemo.has(key))return ngMemo.get(key);if(i===target.length)return[[]];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(cy(a,z)===y&&target[i]===ld(a,x)+ld(a,z))for(const t of ng(i+1,cy(a,x),z))out.push([a,...t]);ngMemo.set(key,out);return out;}
 function gt(i,prev,x,y){const key=i+":"+prev+":"+x+":"+y;if(gMemo.has(key))return gMemo.get(key);if(i===target.length)return[0,1].some(z=>cy(prev,z)===y)?[[]]:[];const out=[];for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(cy(prev,z)===y&&target[i]===ld(a,x)+ld(prev,z))for(const t of gt(i+1,a,cy(a,x),z))out.push([a,...t]);gMemo.set(key,out);return out;}
 const no=ng(0,0,0).filter(w=>w[0]>0);let yes=[];if(target.length&&target[0]>0&&target[0]<=10){const a=target[0]<=9?target[0]+9:9;yes=gt(1,a,cy(a,0),1).map(t=>[a,...t]);}
 return{ng:no,g:yes,preds:[...no,...yes]};
});
function wordCode(w){return w.reduce((n,a)=>19*n+a,1);}
function decodeWord(n){const w=[];while(n>1){w.push(n%19);n=Math.floor(n/19);}return w.reverse();}
function terminal(w){
 const j=w[1],k=w[2];
 return (w[0]===1 && !(j<=10 && k<=18 && (j!==0||k>=9) && (j===0||(j<=k+2&&k<=j+9)))) ||
   (w[0]===3 && j>=13);
}
function step(snapshot,sevenRows,budget=2000){
 const s=JSON.parse(JSON.stringify(snapshot)),types=s.types,prior8=new Set(s.prior8_codes);
 const index=new Map(s.nodes.map((n,i)=>[n[0],i])),index7=new Map(sevenRows.map((r,i)=>[r[0],i]));
 if(!types.includes("accepted_short_terminal"))types.push("accepted_short_terminal");
 const pending=types.indexOf("pending_original8"),expanded=types.indexOf("expanded_original8"),term=types.indexOf("accepted_short_terminal"),boundary=types.indexOf("boundary8");
 if(!s.terminal_classifications)s.terminal_classifications=[];
 s.nodes.forEach((n,i)=>{if((n[2]===pending||n[2]===boundary)&&terminal(decodeWord(n[0]))){s.terminal_classifications.push([i,n[2]]);n[2]=term;}});
 s.terminal_policy="outer-one-allowed-tail-failure-or-three-second-at-least13-v1";
 function add(w){const code=wordCode(w);if(index.has(code))return index.get(code);
  const i7=index7.get(wordCode(w.slice(0,7))),type=terminal(w)?"accepted_short_terminal":prior8.has(code)?"prior8":i7!==undefined&&sevenRows[i7][1]>=3?"prior7":w.every((a,i)=>a===w[7-i])?"boundary8":"pending_original8";
  const i=s.nodes.length;s.nodes.push([code,i7===undefined?null:i7,types.indexOf(type),[]]);index.set(code,i);if(type==="pending_original8")s.queue.push(i);return i;
 }
 const start=s.cursor,firstRow=s.new_rows.length;let count=0,entries=0;
 while(s.cursor<s.queue.length&&count<budget){const i=s.queue[s.cursor++],n=s.nodes[i];if(n[2]!==pending)continue;
  const word=decodeWord(n[0]);if(word.length!==8)throw Error("not an eight-word");
  const got=inverse(word),ng=got.ng.map(add),g=got.g.map(add);n[2]=expanded;n[3]=[...new Set([...ng,...g])];s.new_rows.push([i,ng,g]);entries+=ng.length+g.length;count++;
 }
 s.batches.push({index:s.batches.length,start,end:s.cursor,first_row:firstRow,new_rows:count,entries,nodes:s.nodes.length,pending:s.nodes.filter(n=>n[2]===pending).length,queued_remaining:s.queue.length-s.cursor});
 return s;
}
module.exports={decodeWord,wordCode,inverse,terminal,step};
