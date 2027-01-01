// Exact joint two-flat-step extension, using four fixed 9 self-loops.
function extendFlat(w,T){
 const target=w.rows[0],cuts=new Set(w.loops.map(x=>x.i));const mul=Array.from({length:T},(_,i)=>4**i),decode=s=>mul.map(v=>Math.floor(s/v)%4);const inv=Array.from({length:4},()=>Array.from({length:19},()=>[]));
 for(let s=0;s<4;s++){let l=s>>1,h=s%2;for(let q=0;q<19;q++)for(let j=0;j<2;j++){if(Math.floor((q+j)/10)!==h)continue;let a=(q+l)%10,b=(q+j)%10;inv[s][a+b].push([2*Math.floor((q+l)/10)+j,q]);}}
 function edges(s,y,head=false){let ss=decode(s),out=[];function go(i,q,t,qs){if(i<0){out.push({t,qs:[q,...qs]});return;}for(let [v,x] of inv[ss[i]][q])if(!head||x>0)go(i-1,x,t+v*mul[i],[q,...qs]);}go(T-1,y,0,[]);return out;}
 function terminal(s){let ss=decode(s);if(target.center===null)return ss.every(x=>x===0||x===3)?Array(T+1).fill(null):null;for(let c=0;c<=9;c++){let cs=[c],q=c,ok=true;for(let x of ss){let a=2*q+(x>>1);if(Math.floor(a/10)!==x%2){ok=false;break;}q=a%10;cs.push(q);}if(ok&&q===target.center)return cs;}return null;}
 let failed=new Set(),cols=[],ports=[0],loops=new Map(),visits=0,cs=null;
 function dfs(i,s){visits++;const key=i*4**T+s;if(failed.has(key))return false;if(cuts.has(i)){let a=edges(s,9).find(e=>e.t===s&&e.qs.every(q=>q===9));if(!a){failed.add(key);return false;}loops.set(i,{values:a.qs,ports:decode(s)});}
 if(i===target.q.length){cs=terminal(s);if(cs)return true;failed.add(key);return false;}
 for(let a of edges(s,target.q[i],i===0)){cols.push(a.qs);ports.push(a.t);if(dfs(i+1,a.t))return true;cols.pop();ports.pop();}failed.add(key);return false;}
 if(!dfs(0,0))return {success:false,visits};
 const newRows=Array.from({length:T},(_,j)=>({q:cols.map(a=>a[j]),center:cs[j]}));const out={calendar:"0".repeat(T)+w.calendar,rows:[...newRows,...w.rows],loops:w.loops.map(x=>({...x,values:[...loops.get(x.i).values.slice(0,T),...x.values],ports:[...loops.get(x.i).ports,...x.ports]})),params:w.params,visits};
 const fold=n=>{const d=String(n).split("").map(Number),m=d.length>>1;return {q:d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),center:d.length%2?d[m]:null};};
 const realize=({q,center})=>BigInt(q.map(x=>Math.min(x,9)).join("")+(center===null?"":center)+q.map(x=>x-Math.min(x,9)).reverse().join(""));
 let controls=0;for(const ext of [[0,0,0,0],[1,0,0,0],[0,2,0,0],[0,0,3,0],[0,0,0,4],[2,3,4,5]]){let rr=out.rows.map((r,j)=>{const q=r.q.slice();for(let k=3;k>=0;k--)q.splice(out.loops[k].i,0,...Array(ext[k]).fill(out.loops[k].values[j]));return {q,center:r.center}});let n=realize(rr[0]);for(let j=0;j<rr.length;j++){if(JSON.stringify(fold(n))!==JSON.stringify(rr[j])||!rr[j].q.some(q=>q%2)||String(n)===String(n).split("").reverse().join(""))throw Error("integer control failed "+j);controls++;if(j+1<rr.length)n+=BigInt(String(n).split("").reverse().join(""));}}
 return {...out,controls,success:true};
}
if(require.main===module){const w=require("./twelve_clock_joint_witness.json");console.log(JSON.stringify(extendFlat(w,2),null,2));}
module.exports={extendFlat};
