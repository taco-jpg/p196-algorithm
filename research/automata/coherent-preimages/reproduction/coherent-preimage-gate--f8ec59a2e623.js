// P196 coherent preimage gate: exact quotient and replay.
// git cat-file blob bcecb454be5c5aa204e949a61f984be290ab5986 > numeric.json
// node coherent-preimage-gate.js numeric.json replay
// node coherent-preimage-gate.js numeric.json exact 9 10 [state-cap]
//
// Let D=DeleteStep(none), R=D^2, C_m=CausalPossible_m,
// E=Done union Pre_D(Done). For m>=0, C_(m+1)=Done union Pre_D(C_m).
// Reverse inclusion is checked causal lift (39e9257a...) and Done soundness.
// Forward: in a C_(m+1) trace from full empty/none, ordinary width never
// decreases. If final view is full empty, every row is an exact terminal
// row, hence Done. Otherwise peel the first ordinary column: terminal rows
// before birth consume ports without output; first birth emits a pair with
// center none; subsequent Row.cons or PairPrefix.cons steps emit the next
// port and pair signal. The residual trace starts full empty/none and is
// a C_m trace. Full->truncated commutes with peeling the first element;
// truncated->truncated removes the first element from PairPrefix.cons.
// ViewMayAccept consumes the peeled final pair through the original reader.
// Hence the scan and residual trace are genuine, not independent guesses.
// Iterating twice yields C_(k+2r)=union_{j<r} Pre_R^j(E) union Pre_R^r(C_k).
// Replacing E by full FinishAccepted leaves equality unchanged: E is included,
// FinishAccepted is in every C_m and backward closed under D.
// This identity is for unguarded exact D. Genuine initial paths preserve
// the proved local domains and head-clock allowance; no additional,
// nonhereditary restriction is silently imposed.
//
// Fuse I0, special center18 scan, 2r ordinary scans and residual C_k.
// Concatenate head, consecutive observed pair signals and causal tail into q,
// with actual center or truncation. n=2+2r+k is WIDTH, not a time horizon.
// A full row's terminal fixes the inner high carry; a truncated row permits
// either bit. All other high carries are forced backwards by
// floor((q_i+h_next)/10), and low carries forwards. At most two successors;
// each checked against original numeric transitions, including head.
// Short true suffixes keep their actual center and finish early; no padding.
// Finite graph exhaustion proves all-length gate emptiness. Cap = UNKNOWN.
// Replay proves a finite counterexample, NOT arbitrary-r obstruction, literal
// palindrome, or literal196 safety.
function coherent(V) {
  const R=V.R,A=V.initial(),ports=V.ports;
  const check=(ok,msg)=>{if(!ok)throw Error(msg)};
  const id=(g,l,h,d)=>g?4+20*l+10*h+d:2*l+h;
  const center=c=>c===0?null:2*(c-1);
  const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const has=(s,p,t,y)=>R[s][p].some(z=>z[0]===t&&z[1]===y);
  function badge(q){return q>=1&&q<=9?44:q===11?45:-1;}
  function accepting(q,c){
    const b=badge(q[0]);
    return b>=0&&q.slice(1).every(x=>b===44?x<=9:x===0||x===11)&&
      (c<0||V.badFinish(b,center(c)));
  }
  function step(q,c,b,n,verify=true){
    const m=q.length,h=new Uint8Array(m+1);
    if(c>=0){
      let l=0;
      for(const a of q)l=Math.floor((a+l)/10);
      h[m]=c===0?l:Math.floor((2*(c-1)+l)/10);
    }else h[m]=b;
    for(let i=m-1;i>=0;i--)h[i]=Math.floor((q[i]+h[i+1])/10);
    const g=h[0],a=q[0];
    let l=Math.floor(a/10),d=(a+h[1])%10;
    let p=id(g,l,h[1],d),ps=[p],y=[a%10+(g?1:d)];
    if(verify)check(A.T[a][p].includes(y[0]),"initial head");
    for(let i=1;i<m;i++){
      const x=q[i],z=h[i+1];
      const yy=(x+l)%10+(g?d:(x+z)%10);
      const ll=Math.floor((x+l)/10),dd=(x+z)%10,np=id(g,ll,z,dd);
      if(verify)check(has(11+x,p,11+yy,np),"original pair "+i);
      y.push(yy);ps.push(np);l=ll;d=dd;p=np;
    }
    let cc=c;
    if(c>=0){
      let t;
      if(g&&c!==0)t=11+(2*(c-1)+l)%10+d;
      else t=g?1+d:c===0?0:1+(2*(c-1)+l)%10;
      if(verify)check(has(c,p,t,-1),"original terminal");
      if(t>=11){y.push(t-11);cc=0;}else cc=t;
      if(y.length>n){y.length=n;cc=-1;}
    }
    return {q:y,c:cc,ps,g};
  }
  const key=(q,c)=>String.fromCharCode(c+2,...q.map(a=>a+20));
  function exact(k,r,cap=Infinity){
    check(Number.isSafeInteger(k)&&k>=0&&Number.isSafeInteger(r)&&r>=0,"k,r");
    check(cap===Infinity||(Number.isSafeInteger(cap)&&cap>=1),"cap");
    const n=2+k+2*r;
    const nodes=[{q:[7],c:10,prev:-1,b:0}],seen=new Map([[key([7],10),0]]);
    for(let i=0;i<nodes.length;i++){
      const {q,c}=nodes[i];
      if(q.length>=2&&accepting(q,c)){
        const bits=[];
        for(let j=i;nodes[j].prev>=0;j=nodes[j].prev)bits.push(nodes[j].b);
        return {status:"witness",k,r,n,visited:nodes.length,time:bits.length,
          final:q,center:c,bits:bits.reverse().join("")};
      }
      for(let b=0;b<(c<0?2:1);b++){
        const z=step(q,c,b,n),s=key(z.q,z.c);
        if(seen.has(s))continue;
        if(nodes.length>=cap)return {status:"unknown-cap",k,r,n,visited:nodes.length};
        seen.set(s,nodes.length);nodes.push({q:z.q,c:z.c,prev:i,b});
      }
    }
    return {status:"empty-all-length",k,r,n,visited:nodes.length};
  }
  function directDone(){return V.witness(V.trim(V.initial()),V.success(18));}
  // Stream the original row/column square: emitted port is the next
  // scan's input. Each configuration has its own exact causal tail.
  // Counts exclude final badge. Deterministic seed reproduces the witness;
  // validation uses original table transitions rather than a sampled claim.
  function replay(n,time,seed0,configs,expected){
    check(configs.every(({k,r})=>n===2+k+2*r),"configuration width");
    let q=[7],c=10,seed=seed0;
    const J=Math.max(...configs.map(x=>1+2*x.r));
    const sig=Array.from({length:J+1},(_,j)=>j===1?10:0);
    const count=Array(J+1).fill(0),growth=Array(J+1).fill(0);
    const last=configs.map(()=>[0]),causalRows=configs.map(()=>0);
    const view=(q,c,j)=>[c,...q.slice(j+1)];
    const bound=(v,k)=>v[0]===-1?v.length===k+1:v.length<=k+1&&v[0]>=0&&v[0]<11;
    const signal=(q,c,j)=>j<q.length?11+q[j]:c;
    for(let t=0;t<time;t++){
      seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
      const z=step(q,c,seed&1,n,true);
      for(let j=0;j<=J&&j<q.length;j++){
        count[j]++;growth[j]+=z.g;
        check(ports[z.ps[j]].g===z.g,"clock");
        if(j===0)continue;
        const s=signal(q,c,j),u=signal(z.q,z.c,j),out=z.ps[j];
        check(sig[j]===s&&has(s,z.ps[j-1],u,out),"scan "+j+" time "+t);
        sig[j]=u;
      }
      // Terminal row consumes its input port without emission.
      if(q.length<=J){
        const j=q.length,s=signal(q,c,j),u=signal(z.q,z.c,j);
        check(sig[j]===s&&has(s,z.ps[j-1],u,-1),"birth/terminal scan "+j);
        sig[j]=u;
      }
      for(let i=0;i<configs.length;i++){
        const {k,r}=configs[i],j=1+2*r;
        if(q.length>j){
          const a=view(q,c,j),b=view(z.q,z.c,j);
          check(eq(last[i],a)&&bound(a,k)&&bound(b,k),"causal view");
          // step checked all pair transitions, true terminal if full,
          // and truncation at n. The tail is precisely CausalStep_k.
          last[i]=b;causalRows[i]++;
        }
      }
      q=z.q;c=z.c;
    }
    check(c===-1&&eq(q,expected)&&accepting(q,c),"final observed Bad prefix");
    let b=badge(q[0]);
    check(A.T[q[0]][b].some(i=>A.F[i]),"initial badge");
    for(let j=1;j<=J;j++){
      const zz=R[sig[j]][b];
      check(zz.length===1&&zz[0][0]===30,"scan badge "+j);
      b=zz[0][1];
      check(growth[j-1]-growth[j]===(j===1?1:2),"growth loss");
    }
    for(let i=0;i<configs.length;i++){
      const j=1+2*configs[i].r,v=last[i];
      check(causalRows[i]===count[j],"causal port count");
      check(v[0]===-1&&v.slice(1).every(x=>b===44?x<=9:x===0||x===11),"causal badge");
    }
    return {status:"exact-witness",n,time,seed0,final:q,center:c,
      scanPortCounts:count,scanGrowthBudgets:growth,
      configurations:configs.map((x,i)=>({...x,causalRows:causalRows[i],finalView:last[i]})),
      directDone:directDone()};
  }
  return {step,exact,replay,directDone};
}
const packetSha="bcecb454be5c5aa204e949a61f984be290ab5986";
const expected=[2,2,3,9,9,4,7,6,0,0,6,7,8,9,5,9,6,0,3,8,9,4,0,0,0,0,1,5,6,5,9];
function runReplay(V){
  return coherent(V).replay(31,510813,196,[{k:9,r:10},{k:15,r:7}],expected);
}
if(typeof module!=="undefined")module.exports={coherent,runReplay};
if(typeof require!=="undefined"&&require.main===module){
  const fs=require("fs"),crypto=require("crypto");
  const [path,mode="replay",kk,rr,limit]=process.argv.slice(2);
  const raw=fs.readFileSync(path);
  const sha=crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
  if(sha!==packetSha)throw Error("wrong numeric packet blob "+sha);
  const V=eval("("+JSON.parse(raw.toString()).source+")")();
  if(mode==="replay")console.log(JSON.stringify(runReplay(V),null,2));
  else if(mode==="exact"){
    if(kk===undefined||rr===undefined)throw Error("exact k r [cap]");
    console.log(JSON.stringify(coherent(V).exact(Number(kk),Number(rr),
      limit===undefined?Infinity:Number(limit)),null,2));
  }else throw Error("mode: replay or exact");
}
