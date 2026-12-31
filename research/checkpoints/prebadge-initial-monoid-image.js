/* Exact whole-word prebadge initial saturation, P196.
 * No arithmetic change; numeric checkpoint, not a Lean safety proof.
 * Run: node prebadge-initial-monoid-image.js head-clock.json vertical.json [old-certificate.js]
 * Raw Git blobs: head-clock 08af48c516f7aebc831fe0c59b0a9a390a3ddeb7;
 * vertical bcecb454be5c5aa204e949a61f984be290ab5986.
 * Prior whole-word artifact: 4bd3e593cbf788f601174e47873061737f75c189.
 * Full observer: raw D/H partial transformations on every state; full
 * causal transition relations k=0,1,2; separate terminal badge.
 * The reduced observer replaces each causal relation by its row from
 * the genuine empty view. Both initial images use D,H,Q2 and exact
 * arbitrary-length I1. Growth is saturated at B=6, not bounded in length.
 * Empty genuine Q2 row can never revive: pruning is exact.
 * B0,B1,B2 are cumulative grammar-qualified exact backward languages.
 * By VerticalRankedTwo, on FinishAccepted paths each deletion loses two
 * growth clocks and Done has at most one; hence G<6 needs at most two.
 * No claim that the initial image is closed under high macros, no claim
 * for finer observations including exact length, exact G or prefix/suffix.
 */
function verifyPrebadge(domain,vertical,oldCertificate){
  const V=eval("("+vertical.source+")")(),I=V.det(V.image(V.initial(7),18)),D=domain.grammar,H=domain.headClock.D,R=V.R;
  const assert=(b,s)=>{if(!b)throw Error(s)};
  assert([I,D,H].every(N=>N.starts.length===1&&N.T.every(row=>row.every(xs=>xs.length<=1))),"partial deterministic inputs");
  function causal(k,fullMonoid){
    const views=[];
    function full(c,p){views.push([c,...p]);if(p.length<k)for(let x=0;x<19;x++)full(c,[...p,x])}
    for(let c=0;c<11;c++)full(c,[]);
    function trunc(p){if(p.length===k)views.push([-1,...p]);else for(let x=0;x<19;x++)trunc([...p,x])}trunc([]);
    const ix=new Map(views.map((v,i)=>[v.join(),i])),cache=[];
    function step(i,x){
      let row=cache[i]??(cache[i]=[]);if(row[x]!==undefined)return row[x];
      const [c,...p]=views[i],out=[];
      function go(j,r,v){
        if(j===p.length){
          if(c===-1){out.push(ix.get([-1,...v].join()));return}
          for(let [s,y]of R[c][r])if(y===-1){let w=s>=11?[...v,s-11]:v;out.push(ix.get([w.length>k?-1:s>=11?0:s,...w.slice(0,k)].join()))}
          return
        }
        for(let [s,y]of R[11+p[j]][r])if(y>=0)go(j+1,y,[...v,s-11])
      }
      go(0,x,[]);assert(out.every(Number.isInteger),"view index");return row[x]=out
    }
    const ss=[[]],si=new Map([["",0]]),st=[Array(44).fill(0)];
    function id(v){v=[...new Set(v)].sort((a,b)=>a-b);let key=v.join();if(!si.has(key)){assert(ss.length<65536,"subset encoding limit");si.set(key,ss.length);ss.push(v);st.push([])}return si.get(key)}
    function next(q,x){if(st[q][x]===undefined)st[q][x]=id(ss[q].flatMap(i=>step(i,x)));return st[q][x]}
    const z=fullMonoid?String.fromCharCode(...views.flatMap((_,i)=>[i,id([i])])):"",M=[z],mi=new Map([[z,0]]),mt=[];
    function mul(q,x){
      if(!fullMonoid)return next(q,x);
      let row=mt[q]??(mt[q]=[]);if(row[x]!==undefined)return row[x];
      let s=M[q],a=[];for(let j=0;j<s.length;j+=2){let u=next(s.charCodeAt(j+1),x);if(u)a.push(s.charCodeAt(j),u)}
      let w=String.fromCharCode(...a);if(!mi.has(w)){mi.set(w,M.length);M.push(w)}return row[x]=mi.get(w)
    }
    function row0(q){return fullMonoid?(M[q].charCodeAt(0)===0?M[q].charCodeAt(1):0):q}
    function live(q,b){return ss[row0(q)].some(i=>{let [c,...p]=views[i];return p.every(q=>b===44?q<=9:q===0||q===11)&&(c===-1||c===0||(b===44?c<=5:c===1))})}
    return {mul,M,ss,live,row0,start:fullMonoid?0:id([ix.get("0")])}
  }
  function observer(fullMonoid){
    const C=[0,1,2].map(k=>causal(k,fullMonoid)),A=[D,H],sizes=A.map(N=>N.N);
    const T=A.map(N=>Array.from({length:44},(_,x)=>Uint16Array.from([0,...N.T.map(r=>(r[x][0]??-1)+1)])));
    const mon=[sizes.map(n=>String.fromCharCode(...Array.from({length:n},(_,i)=>i+1)))],id=new Map([[mon[0].join("|"),0]]),mt=[];
    function next(q,x){let r=mt[q]??(mt[q]=[]);if(r[x]!==undefined)return r[x];let u=mon[q].map((s,i)=>String.fromCharCode(...Array.from(s,c=>T[i][x][c.charCodeAt(0)])));let key=u.join("|");if(!id.has(key)){id.set(key,mon.length);mon.push(u)}return r[x]=id.get(key)}
    function dom(m,x){return A.every((N,i)=>{let q=mon[m][i].charCodeAt(N.starts[0])-1;return q>=0&&N.T[q][x].some(u=>N.F[u])})}
    function image(N,{low=false,cap=400000}={}){
      const Q=[],seen=new Set(),F=new Set(),HI=new Set(),LO=new Set();
      function add(i,m,c,g){let key=[i,m,...c,g].join();if(!seen.has(key)){seen.add(key);Q.push([i,m,c,g])}}
      for(let i of N.starts)add(i,0,C.map(c=>c.start),0);
      for(let j=0;j<Q.length;j++){
        let [i,m,c,g]=Q[j];
        for(let x=44;x<46;x++)if(N.T[i][x].some(u=>N.F[u])&&dom(m,x)&&C[2].live(c[2],x)){let key=[m,...c,x].join();F.add(key);(g>=6?HI:LO).add(key)}
        for(let x=0;x<44;x++)if(N.T[i][x].length){
          let gg=g+(x>=4?1:0);if(low&&gg>5)continue;
          let z=C[2].mul(c[2],x);if(C[2].row0(z)===0)continue;
          let cc=[C[0].mul(c[0],x),C[1].mul(c[1],x),z];
          for(let u of N.T[i][x])add(u,next(m,x),cc,Math.min(6,gg))
        }
        if(Q.length>cap)return {capped:true,visited:j+1,states:Q.length,F,HI,LO}
      }
      return {capped:false,states:Q.length,F,HI,LO}
    }
    function key(w){let m=0,c=C.map(c=>c.start);for(let x of w.slice(0,-1)){m=next(m,x);c=c.map((q,k)=>C[k].mul(q,x))}return [m,...c,w.at(-1)].join()}
    function stats(z){return {capped:z.capped,states:z.states,classes:z.F.size,high:z.HI.size,low:z.LO.size,rawMonoids:mon.length,causalMonoids:fullMonoid?C.map(c=>c.M.length):undefined,causalSubsets:C.map(c=>c.ss.length)}}
    return {image,key,stats}
  }
  function incl(A,B){const q=[],m=new Set();function add(a,b){let k=[a,b].join();if(!m.has(k)){m.add(k);q.push([a,b])}}for(let a of A.starts)add(a,B.starts[0]);for(let j=0;j<q.length;j++){let [a,b]=q[j];if(A.F[a]&&(b<0||!B.F[b]))return false;for(let x=0;x<46;x++)for(let u of A.T[a][x])add(u,b<0?-1:(B.T[b][x][0]??-1))}return true}
  function and(A,B){const S=[],M=new Map(),T=[],F=[];function id(a,b){let key=[a,b].join();if(!M.has(key)){M.set(key,S.length);S.push([a,b]);T.push([]);F.push(A.F[a]&&B.F[b])}return M.get(key)}let starts=A.starts.flatMap(a=>B.starts.map(b=>id(a,b)));for(let j=0;j<S.length;j++){let [a,b]=S[j];for(let x=0;x<46;x++)T[j].push(A.T[a][x].flatMap(u=>B.T[b][x].map(v=>id(u,v))))}return V.rightMin(V.trim({N:S.length,starts,T,F}))}
  assert(incl(D,H),"grammar implies head clock");
  const full=observer(true),P=full.image(I),ps=full.stats(P);
  assert(!P.capped&&P.states===26797&&P.F.size===6688&&P.HI.size===6688,"full initial saturation");
  const neg=oldCertificate.chain.map(w=>({G:w.filter(x=>x>=4&&x<44).length,initialClass:P.F.has(full.key(w))}));
  assert(neg.every(x=>!x.initialClass),"old chain separation");
  const reduced=observer(false),J=reduced.image(I),js=reduced.stats(J);
  assert(!J.capped&&J.states===26685&&J.F.size===6674&&J.HI.size===6674,"reduced initial saturation");
  const B0=and(V.success(null),D),preAnd=eval("("+domain.preAnd+")");
  function layer(N){const q=preAnd(V,N,D,100000,1500000);assert(!q.capped,"preimage cap");return V.rightMin(V.un(N,q.D))}
  const B1=layer(B0),B2=layer(B1);
  const stats=[B0,B1,B2].map(V.stats);
  assert(stats[0].N===43&&stats[1].N===1031&&stats[2].N===15815&&stats[2].edges===183303,"exact cumulative basin");
  return {scope:"Exact all-length initial class images and cumulative low-exit NFA. No high macro closure or full negative-class projection claim.",fullInitial:ps,reducedInitial:js,oldChain:neg,cumulativeLowExit:stats}
}
if(require.main===module){const fs=require("fs");if(!process.argv[2]||!process.argv[3])throw Error("provide raw head-clock and vertical JSON blobs");const old=require(process.argv[4]||"./whole-word-causal-monoid-obstruction.js").certificate;console.log(JSON.stringify(verifyPrebadge(JSON.parse(fs.readFileSync(process.argv[2],"utf8")),JSON.parse(fs.readFileSync(process.argv[3],"utf8")),old),null,2))}
module.exports={verifyPrebadge};
