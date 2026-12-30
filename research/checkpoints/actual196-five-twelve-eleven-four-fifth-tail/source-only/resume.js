"use strict";
module.exports = function resumeFive(s,rows,inv,maxNew,maxStates){
 const dec=n=>{const a=[0,0,0,0,0];for(let i=4;i>=0;i--){a[i]=n%19;n=Math.floor(n/19);}return a;},enc=a=>a.reduce((n,x)=>19*n+x,0);
 const wanted=[[7,8,6],[16,10,14],[8,5,7],[4,2,13],[2,1,6],[1,0,13],[10,9,3]],by=new Map(rows.map(r=>[r[0],r])),seen=new Set(s.queue.map(a=>a.join(":")));
 let added=0,processed=0;while(s.cursor<s.queue.length&&added<maxNew&&processed<maxStates){const i=s.cursor++,[c,k,a]=s.queue[i];processed++;if(k===7){s.ends[c].push(a);continue;}let row=by.get(a);if(!row){const r=inv(dec(a));row=[a,r.ng.map(enc),r.g.map(enc)];rows.push(row);by.set(a,row);added++;}
 for(const b of [...row[1],...row[2]]){const q=dec(b);if(!q.slice(0,3).every((x,j)=>x===wanted[k][j]))continue;const v=[c,k+1,b],key=v.join(":");if(!seen.has(key)){seen.add(key);s.queue.push(v);s.parents.push(i);}}}
 s.new_calls+=added;s.last_batch={new_rows:added,processed};s.row_count=rows.length;s.complete=s.cursor===s.queue.length;return s;
};
