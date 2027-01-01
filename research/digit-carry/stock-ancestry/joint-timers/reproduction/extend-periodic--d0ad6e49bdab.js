// Exact periodic-stock pump extension of joint timer ancestry.
function extendPeriodic(w,T=2){
 const size=4**T,pad=size;const cuts=w.loops.map((x,i)=>({...x,start:x.i+i*pad,end:x.i+(i+1)*pad}));const base=w.rows.map((r,j)=>{const q=r.q.slice();for(let i=cuts.length-1;i>=0;i--)q.splice(cuts[i].i,0,...Array(pad).fill(cuts[i].values[j]));return {q,center:r.center};});const target=base[0],mul=Array.from({length:T},(_,i)=>4**i),decode=s=>mul.map(v=>Math.floor(s/v)%4);
 const inv=Array.from({length:4},()=>Array.from({length:19},()=>[]));for(let s=0;s<4;s++){let l=s>>1,h=s%2;for(let q=0;q<19;q++)for(let j=0;j<2;j++){if(Math.floor((q+j)/10)!==h)continue;let a=(q+l)%10,b=(q+j)%10;inv[s][a+b].push([2*Math.floor((q+l)/10)+j,q]);}}
 function edges(s,y,head=false){let ss=decode(s),out=[];function go(i,q,t,qs){if(i<0){out.push({t,qs:[q,...qs]});return;}for(let [v,x] of inv[ss[i]][q])if(!head||x>0)go(i-1,x,t+v*mul[i],[q,...qs]);}go(T-1,y,0,[]);return out;}
 function terminal(s){let ss=decode(s);if(target.center===null)return ss.every(x=>x===0||x===3)?Array(T+1).fill(null):null;for(let c=0;c<=9;c++){let cs=[c],q=c,ok=true;for(let x of ss){let a=2*q+(x>>1);if(Math.floor(a/10)!==x%2){ok=false;break;}q=a%10;cs.push(q);}if(ok&&q===target.center)return cs;}return null;}
 // Track odd witnesses in all old rows so safety holds even for every pumped length.
 const maskFull=(1<<T)-1,failed=new Set(),cols=[],ports=[0];let visits=0,cs=null;
 function dfs(i,s,mask){visits++;const key=(i*size+s)*(1<<T)+mask;if(failed.has(key))return false;
 if(i===target.q.length){cs=terminal(s);if(cs&&mask===maskFull)return true;failed.add(key);return false;}
 for(let a of edges(s,target.q[i],i===0)){let mm=mask;for(let j=0;j<T;j++)if(a.qs[j]%2)mm|=1<<j;cols.push(a.qs);ports.push(a.t);if(dfs(i+1,a.t,mm))return true;cols.pop();ports.pop();}failed.add(key);return false;}
 if(!dfs(0,0,0))return {success:false,visits};
 const rows=Array.from({length:T},(_,j)=>({q:cols.map(a=>a[j]),center:cs[j]})).concat(base);
 const pumps=cuts.map(c=>{let seen=new Map();for(let i=c.start;i<=c.end;i++){const s=ports[i];if(seen.has(s)){let a=seen.get(s),b=i;return {name:c.name,cut:a,length:b-a,ports:decode(s),patterns:rows.map(r=>r.q.slice(a,b))};}seen.set(s,i);}throw Error("pigeonhole failed");});
 function physical(row){let raw=row.q.concat(row.center===null?[]:[2*row.center],row.q.slice().reverse()),C=[0],D=[];for(const q of raw){let n=q+C.at(-1);D.push(n%10);C.push(Math.floor(n/10));}let g=C.at(-1);if(g)D.push(1);let m=D.length>>1,next={q:D.slice(0,m).map((q,i)=>q+D[D.length-1-i]),center:D.length%2?D[m]:null};let states=Array.from({length:row.q.length+1},(_,i)=>[C[i],C[raw.length-i],g?D[raw.length-i]:0]);return {g,next,states};}
 let checks=0;for(let j=0;j<rows.length-1;j++){const a=physical(rows[j]);if(JSON.stringify(a.next)!==JSON.stringify(rows[j+1])||a.g!==Number(("0".repeat(T)+w.calendar)[j]))throw Error("base mismatch");for(let p of pumps){if(JSON.stringify(a.states[p.cut])!==JSON.stringify(a.states[p.cut+p.length]))throw Error("pump port mismatch");checks++;}}
 const fold=n=>{const d=String(n).split("").map(Number),m=d.length>>1;return {q:d.slice(0,m).map((x,i)=>x+d[d.length-1-i]),center:d.length%2?d[m]:null};};const realize=({q,center})=>BigInt(q.map(x=>Math.min(x,9)).join("")+(center===null?"":center)+q.map(x=>x-Math.min(x,9)).reverse().join(""));
 let controls=0;for(const ext of [[0,0,0,0],[1,0,0,0],[0,2,0,0],[0,0,3,0],[0,0,0,4],[2,3,4,5]]){let rr=rows.map((r,j)=>{const q=r.q.slice();for(let k=pumps.length-1;k>=0;k--){let p=pumps[k],pat=p.patterns[j];q.splice(p.cut,0,...Array.from({length:ext[k]},()=>pat).flat());}return {q,center:r.center};});let n=realize(rr[0]);for(let j=0;j<rr.length;j++){if(JSON.stringify(fold(n))!==JSON.stringify(rr[j])||!rr[j].q.some(q=>q%2)||String(n)===String(n).split("").reverse().join(""))throw Error("integer mismatch "+j);controls++;if(j+1<rr.length)n+=BigInt(String(n).split("").reverse().join(""));}}
 return {success:true,calendar:"0".repeat(T)+w.calendar,pad,visits,checks,controls,rows,pumps,params:w.params};
}
if(require.main===module){const w=require("./twelve_clock_joint_witness.json");console.log(JSON.stringify(extendPeriodic(w),null,2));}
module.exports={extendPeriodic};
