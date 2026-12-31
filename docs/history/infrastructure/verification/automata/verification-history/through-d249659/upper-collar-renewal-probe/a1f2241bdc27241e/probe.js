function upperSource(a,h,k){
 const xs=[a+9];for(let i=0;i<k;i++)xs.push(9-a,a);xs.push(9-a,h);
 return {pairs:xs,center:null};
}
function full(w){return [...w.pairs,...(w.center===null?[]:[w.center]),...w.pairs.slice().reverse()];}
function originalStep(w){
 const q=full(w),d=[];let carry=0;
 for(const x of q){const t=x+carry;d.push(t%10);carry=Math.floor(t/10);}
 if(carry)d.push(carry);
 const r=d.map((x,i)=>x+d[d.length-1-i]),half=Math.floor(r.length/2);
 return {pairs:r.slice(0,half),center:r.length%2?r[half]:null};
}
function ready(w){
 const q=full(w),L=q.length;
 return L>0&&q[0]>0&&q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&q.every((x,i)=>x===q[L-1-i])&&(L%2===0||q[Math.floor(L/2)]%2===0)&&JSON.stringify({pairs:q.slice(0,Math.floor(L/2)),center:L%2?q[Math.floor(L/2)]:null})===JSON.stringify(w);
}
function finiteBad(w){
 const q=full(w);return q.every(x=>x<=9)||(q[0]===11&&q.every(x=>x===0||x===11));
}
function rle(xs){const out=[];for(const x of xs){if(out.length&&out[out.length-1][0]===x)out[out.length-1][1]++;else out.push([x,1]);}return out;}
function analyze(a,h,k,bound){
 let w=upperSource(a,h,k),firstBad=null,firstRepeat=null,allReady=true;const seen=new Map(),history=[];
 for(let t=0;t<=bound;t++){allReady=allReady&&ready(w);const key=JSON.stringify(w);if(seen.has(key)&&firstRepeat===null)firstRepeat={first:seen.get(key),next:t};else seen.set(key,t);
  if(finiteBad(w)&&firstBad===null)firstBad=t;
  history.push({t,width:full(w).length,pairs:rle(w.pairs),center:w.center,bad:finiteBad(w)});
  if(firstBad!==null)break;w=originalStep(w);}
 return {a,h,k,bound,allReady,firstBad,firstRepeat,history};
}
function run(){
 const rows=[];for(const h of [5,7,8])for(let a=h+1;a<=9;a++)for(const k of [0,1,2,3,4,5,8,16])rows.push(analyze(a,h,k,60));return rows;
}

