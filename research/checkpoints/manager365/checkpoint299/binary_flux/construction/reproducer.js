const physical=(function(){
function carries(q){const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;}
function next(q){const c=carries(q),d=q.map((x,i)=>(x+c[i])%10);if(c[q.length])d.push(c[q.length]);return d.map((x,i)=>x+d[d.length-1-i]);}
function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
function lowGuard(x,l,b){return x===9?l+b>=1:2*(x%10)+l+b<=9;}
function inspect(A){const names=["A","rho","u","v","q","h","p","g","R","S"];const rows=[A];for(let i=1;i<names.length;i++)rows.push(next(rows[i-1]));const words=Object.fromEntries(names.map((n,i)=>[n,{word:rows[i],width:rows[i].length,carries:carries(rows[i]),admissible:admissible(rows[i])}]));const g=words.g.word,P=g.length,R=words.R.word,cR=words.R.carries,cg=words.g.carries;const guard=R.map((x,i)=>({i,value:x,low:cR[i],reflected:cR[P-i],pass:lowGuard(x,cR[i],cR[P-i])}));let j=3;while(j<P&&g[j]===9&&R[j]===9&&cg[j+1]===1&&cg[P-1-j]===0&&cR[j+1]===0&&cR[P-j]===1)j++;let r=j+1;while(r<P&&cg[r+1]!==1)r++;return{words,guard,guard_pass:guard.every(x=>x.pass),full_S_low:words.S.word.every(x=>x<=9),j,r,interior_high_nine:r+1<words.q.width&&g[r]>=15&&g[r+1]===9};}
return {carries,next,admissible,lowGuard,inspect};
})();
const ports=(function(){
function correlatedPorts(words){
 const A=words.A,r=words.rho,u=words.u,v=words.v,q=words.q,h=words.h,p=words.p,g=words.g;
 const L=A.width,W=r.width,P=h.width;
 const x=A.word,c=A.carries;
 const growing=x[0]===10&&x[1]===18&&c[1]===1&&c[2]===1&&c[L-1]===1&&
 ((x[2]===0&&c[3]===0&&c[L-2]===0&&
  ((x[3]===2&&c[4]===0&&c[L-3]===0&&x[4]===0&&c[5]===0&&c[L-4]===0)||
   (x[3]===11&&c[4]===1&&c[L-3]===1&&
    ((x[4]===0&&c[5]===0&&c[L-4]===0)||(x[4]===9&&c[5]===1&&c[L-4]===1&&c[L-5]===1)))))||
  (x[2]===9&&c[3]===1&&c[L-2]===1&&c[L-3]===1&&x[3]===11&&c[4]===1&&
    ((x[4]===0&&c[5]===0&&c[L-4]===0)||(x[4]===9&&c[5]===1&&c[L-4]===1&&c[L-5]===1))));
 const forced=[1,10,9,2,2].every((a,i)=>r.word[i]===a)&&
 [0,1,1,0,0].every((a,i)=>r.carries[i+1]===a)&&
 [1,0,0,0,0].every((a,i)=>r.carries[W-i-1]===a);
 const up=[3,0,9,5,4].every((a,i)=>u.word[i]===a)&&u.carries[3]===0&&u.carries[W-3]===0&&u.carries[4]===0&&u.carries[W-4]===0&&u.carries[5]===0&&u.carries[W-5]===0;
 const vp=[6,0,18,10,8].every((a,i)=>v.word[i]===a)&&v.carries[3]===1&&v.carries[W-3]===1&&v.carries[4]===1&&v.carries[W-4]===0&&v.carries[5]===0&&v.carries[W-5]===0;
 const qp=[12,1,17,1,17].every((a,i)=>q.word[i]===a)&&[0,1,0,1,0,1].every((a,i)=>q.carries[i]===a)&&q.carries[W-1]===0&&q.carries[W-2]===1&&q.carries[W-3]===0&&q.carries[W-4]===1;
 const modes=L+1===W&&P===W+1&&r.width===u.width&&u.width===v.width&&v.width===q.width&&h.width===p.width&&p.width===g.width&&
 ["A","rho","u","v","q","h","p","g","R"].every((n,i)=>words[n].carries[words[n].width]===[1,0,0,0,1,0,0,1,0][i]);
 const initial=[3,4].every(i=>h.word[i]===9&&p.word[i]===9&&g.word[i]===9);
 return{growing,forced,up,vp,qp,modes,initial,pass:growing&&forced&&up&&vp&&qp&&modes&&initial};
}
function minimalInteriorControl(physical){
 const L=15,prefixes=[[10,18,0,2,0],[10,18,0,11,0],[10,18,0,11,9],[10,18,9,11,0],[10,18,9,11,9]];
 let examined=0,port_pass=0,guard_pass=0,target_pass=0,witness=null;
 outer:for(const prefix of prefixes)for(let a5=0;a5<=18;a5++)for(let a6=0;a6<=18;a6++)for(let center=0;center<=18;center+=2){
 const half=[...prefix,a5,a6,center],A=half.concat(half.slice(0,-1).reverse());examined++;
 const result=physical.inspect(A),ports=correlatedPorts(result.words);
 if(!ports.pass)continue;port_pass++;if(!result.guard_pass)continue;guard_pass++;
 if(result.j!==5||result.r!==6||!result.interior_high_nine)continue;target_pass++;
 witness={input:A,ports,result};break outer;
 }
 return{scope:"Targeted complete-word feasibility at older width15 for the earliest interior high-return/following-nine location j5/r6/next7; all five previously retained older prefix alternatives and the true even center are covered. No larger widths or new prefix catalogue are searched.",width:L,finite_space_bound:5*19*19*10,examined,port_pass,guard_pass,target_pass,witness};
}
return{correlatedPorts,minimalInteriorControl};
})().correlatedPorts;
const engine=(function(){
function ancestryCellTransitions(st,wantG){
 const result=[];
 function walk(k,x,values,outs,inner){
 if(x<0||x>18||!Number.isInteger(x))return;
 const leftOut=Math.floor((x+st.left[k])/10);if(leftOut>1)return;
 for(let b=0;b<=1;b++){
 if(Math.floor((x+b)/10)!==st.right[k])continue;
 const val=[...values,x],o=[...outs,leftOut],ins=[...inner,b];
 if(k===7&&wantG!==null&&x!==wantG)continue;
 if(k===8){
 if(!(x===9?st.left[k]+b>=1:2*(x%10)+st.left[k]+b<=9))continue;
 const S=2*x+st.left[k]+b-10*(leftOut+st.right[k]);if(S<0||S>9)continue;
 result.push({left:o,right:ins,previousA:val[0],previousQ:val[4],previousG:val[7],previousARight:st.right[0],previousQRight:st.right[4],previousGRight:st.right[7],cells:val,S,prior:st});continue;
 }
 let y;
 if(k===0)y=x+st.previousA+st.left[k]+st.right[k]-10*(leftOut+st.previousARight);
 else if(k===4)y=x+st.previousQ+st.left[k]+st.right[k]-10*(leftOut+st.previousQRight);
 else if(k===7)y=x+st.previousG+st.left[k]+st.right[k]-10*(leftOut+st.previousGRight);
 else y=2*x+st.left[k]+b-10*(leftOut+st.right[k]);
 walk(k+1,y,val,o,ins);
 }
 }
 for(let a=0;a<=18;a++)walk(0,a,[],[],[]);
 return result;
}
function runAncestryJoint(){
 const starts=[];
 for(const a of [{prev:0,low:0,right:0,prevR:0},{prev:0,low:0,right:1,prevR:0},{prev:9,low:1,right:1,prevR:1}])for(let e=0;e<=1;e++){
 starts.push({left:[a.low,0,0,0,1,0,0,1,0],right:[a.right,0,0,0,e,1,1,0,1],previousA:a.prev,previousQ:17,previousG:9,previousARight:a.prevR,previousQRight:1,previousGRight:0,cells:null,prior:null});
 }
 const first=starts.flatMap(s=>ancestryCellTransitions(s,null)).filter(s=>s.cells[7]<=4&&s.cells[8]===s.cells[7]+10);
 const high=first.flatMap(s=>ancestryCellTransitions(s,18));
 const nine=high.flatMap(s=>ancestryCellTransitions(s,9));
 const strip=s=>s?{left:s.left,right:s.right,previousA:s.previousA,previousQ:s.previousQ,previousG:s.previousG,previousARight:s.previousARight,previousQRight:s.previousQRight,previousGRight:s.previousGRight,cells:s.cells,S:s.S,prior:strip(s.prior)}:null;
 return{scope:"Exact three-cell interior port feasibility including the genuine growing A->rho map, all three earlier NG maps, qG/hF/pF/gG/RF and local SourceGuard. Both retained A4=0 andA4=9 port families are present. This is a local port check, not complete-word realization or a Lean proof.",first_low_cells:first.length,high18_extensions:high.length,next9_extensions:nine.length,witness:nine.length?strip(nine[0]):null,high_rows:high.map(strip)};
}
return {ancestryCellTransitions,runAncestryJoint};
})();
const close=(function(){
function closeByTrueCenter(physical,ports,engine,initial,levels){
 const summaries=[],seenWords=new Set();let nodes=initial.map(s=>({s,prefix:[10,18,0,2,0,s.prior.prior.cells[0],s.prior.cells[0],s.cells[0]]})),witness=null;
 for(let layer=0;layer<=levels;layer++){
 let tested=0;const distinct=new Map();for(const n of nodes){const key=JSON.stringify([n.s.left,n.s.right,n.s.previousA,n.s.previousQ,n.s.previousG,n.s.previousARight,n.s.previousQRight,n.s.previousGRight]);if(!distinct.has(key))distinct.set(key,n);}nodes=[...distinct.values()];
 outer:for(const n of nodes)for(const center of [null,0,2,4,6,8,10,12,14,16,18]){
 const A=n.prefix.concat(center===null?[]:[center],n.prefix.slice().reverse()),id=JSON.stringify(A);if(seenWords.has(id))continue;seenWords.add(id);tested++;
 const result=physical.inspect(A),p=ports(result.words);
 if(p.pass&&result.guard_pass&&result.j===5&&result.r===6&&result.words.g.word[6]===18&&result.words.g.word[7]===9){
 witness={input:A,ports:p,result,construction:{layer,center,prefix:n.prefix}};break outer;
 }
 }
 summaries.push({layer,processed_index:7+layer,state_count:nodes.length,distinct_complete_words_tested:tested});
 if(witness||layer===levels)break;
 const next=[];for(const n of nodes)for(const s of engine.ancestryCellTransitions(n.s,null))next.push({s,prefix:[...n.prefix,s.cells[0]]});nodes=next;
 }
 return{scope:"Exact carry-state continuation of the existing three-cell high18/next9 survivors, with both even and odd real-center closures. Only the already-retained older A01234=10,18,0,2,0 arm is used; no fixed-prefix catalogue is extended.",levels_limit:levels,summaries,witness};
}return closeByTrueCenter;
})();
const initial=engine.runAncestryJoint().high_rows.flatMap(s=>engine.ancestryCellTransitions(s,9)).filter(s=>s.prior.prior.prior.previousA===0);
return close(physical,ports,engine,initial,3);
