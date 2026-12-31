/* P196 whole-word causal monoid obstruction (numeric exact, not new Lean proof).
 * Run: node whole-word-causal-monoid-obstruction.js <head-clock-packet.json>
 * The argument is the raw JSON Git blob 08af48c516f7aebc831fe0c59b0a9a390a3ddeb7.
 * All 31*46 original numeric transitions were cross-checked against blob bcecb454be5c5aa204e949a61f984be290ab5986.
 * No finite horizon fit: a single certified collision excludes every predicate of the
 * stated observer tuple, irrespective of automaton size or word length.
 *
 * Let B=6 and E be the exact low exit. Initial -> a is an original center18 scan;
 * all chain words satisfy D,H,Q2. Equal observer values force P(b0) from P(a).
 * The macros b0->b2->b4->b6 preserve P at budgets 19,15,11,7;
 * b6->b8 exits to G=3, and b8->b9->Done proves b8 in the true low exit.
 * Contradiction to ranked-two hExit. No assertion that b0 is on the seed orbit.
 *
 * Observer class: entire causal transition relation on all bounded views k=0,1,2
 * (ports only); full badge-word relation of D and H; exact word length and growth
 * budget; first 18 ports and last port+badge. Any function of these is excluded,
 * including arbitrary products/Boolean combinations/right and left context tests
 * of these monoids. A trimmed automaton with language G<=18 also has the empty
 * relation on both words (otherwise append a coaccessible suffix to a reachable
 * prefix). This includes low-budget exit automata and bounded low layers.
 * Not excluded: arbitrary regular invariants, causal k>=3, or D/H monoids on
 * the raw port word BEFORE the badge (these last observers distinguish this pair).
 */
const certificate = {"refs":{"vertical":"bcecb454be5c5aa204e949a61f984be290ab5986","prefix":"818285a541bdef3064e3eacf1478f56638691de6","domain":"08af48c516f7aebc831fe0c59b0a9a390a3ddeb7","ranked":"72f1a77a7030af6f43ef2b985903f245e12c502f","causal":"a72ca018e6576bed732d71a9af71d7f04a78da27"},"positive":[3,11,3,1,11,30,21,1,2,2,15,0,1,0,43,3,38,2,15,1,0,32,3,27,2,4,0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,44],"initial":[1,40,1,27,1,0,32,14,24,0,1,1,25,0,0,0,41,1,40,1,27,0,0,41,1,40,1,27,0,0,41,1,40,0,37,1,0,28,0,35,0,1,0,35,1,0,0,26,0,1,27,0,44],"initialSignals":[9,24,18,22,14,18,27,17,18,26,21,11,13,15,20,29,27,24,21,11,15,20,29,27,24,21,11,15,19,28,26,22,19,27,21,12,13,18,26,18,25,20,29,21,11,11,12,15,20,20,14,18,30],"chain":[[3,11,3,1,11,30,21,1,2,2,15,0,1,0,43,3,38,2,4,1,1,34,0,30,2,23,3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,44],[11,39,3,0,0,29,1,3,0,28,2,34,0,13,1,1,34,0,4,0,29,3,24,0,0,19,2,18,3,11,1,2,14,2,1,35,0,29,2,1,3,15,0,2,1,44],[3,0,0,12,3,3,1,5,0,27,0,23,3,2,24,0,6,0,8,3,6,0,1,27,1,32,3,10,2,1,39,0,1,34,0,6,1,2,2,38,1,2,1,44],[0,6,0,26,3,0,33,1,16,1,11,3,19,1,2,10,3,16,2,16,1,2,26,0,3,38,1,13,3,1,0,42,3,1,2,44],[3,0,12,3,42,1,13,3,39,1,2,13,3,26,0,14,2,1,10,0,3,32,3,22,3,2,0,30,2,3,1,44],[3,11,3,39,2,1,6,3,8,0,28,1,2,15,0,3,10,3,26,2,1,1,33,1,2,1,44],[0,3,11,3,15,0,12,3,0,29,0,3,21,3,21,2,1,1,33,1,2,1,44],[0,6,2,1,7,0,2,42,3,24,0,3,2,17,3,0,2,44],[0,0,38,2,20,1,3,0,31,2,1,1,44],[3,3,0,4,0,2,2,44]],"scanSignals":[[0,8,6,1,18,25,22,14,18,26,17,24,18,25,25,20,15,20,20,20,20,11,11,18,26,25,21,12,13,15,22,14,24,18,20,20,20,23,15,21,18,26,25,20,20,11,15,20,20,20,30],[8,21,13,15,19,25,20,11,12,17,24,15,19,28,26,21,12,13,13,15,21,13,14,17,24,19,29,23,17,24,17,25,15,20,20,12,13,19,29,27,24,15,20,20,20,30],[0,0,0,9,8,6,1,12,13,17,23,22,15,20,11,12,14,18,22,15,17,24,17,21,12,21,12,18,27,23,19,27,24,15,20,22,14,19,28,23,16,23,15,30],[0,3,5,22,15,19,29,28,20,20,27,25,20,20,20,26,23,15,20,22,13,17,20,29,29,24,18,27,25,19,27,26,22,14,19,30],[0,0,9,8,24,18,27,25,21,11,13,22,15,18,25,15,21,11,17,23,17,26,23,21,12,15,20,17,25,20,20,30],[0,8,6,17,24,18,20,11,15,19,24,18,26,17,23,17,23,17,20,20,20,20,20,20,20,20,30],[0,0,8,6,12,13,21,12,14,20,29,28,25,21,18,26,22,13,23,16,22,13,30],[0,3,6,1,14,17,24,23,16,17,24,19,28,21,12,14,19,30],[0,0,5,10,25,20,11,11,19,28,25,19,30]]};

function verify(cert,domain,original=null){
  function check(x,msg){if(!x)throw Error(msg)}
  const ports=[],ids=new Map();for(let g=0;g<2;g++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let d=0;d<(g?10:1);d++){ids.set([g,l,h,d].join(),ports.length);ports.push({g,l,h,d})}
  const center=c=>c===null?0:1+c/2, decode=s=>s===0?null:2*(s-1);
  const badStart=q=>q>=1&&q<=9?44:q===11?45:-1;
  const badStep=(b,q)=>b===44?(q<=9?44:-1):(q===0||q===11?45:-1);
  const badFinish=(b,c)=>b===44?(c===null||c<=8):(c===null||c===0);
  function trans(s,x){
    if(s===30)return [];
    if(x>=44){if(s<11)return [];const b=badStep(x,s-11);return b<0?[]:[[30,b]]}
    const {g,l,h,d}=ports[x];
    if(s<11){const c=decode(s);if((c===null?l:Math.floor((c+l)/10))!==h)return [];if(g&&c!==null)return [[11+(c+l)%10+d,-1]];return [[center(!g?(c===null?null:2*((c+l)%10)):2*d),-1]]}
    const q=s-11,out=[];for(let b=0;b<2;b++)if(Math.floor((q+b)/10)===h)out.push([11+(q+l)%10+(g?d:(q+b)%10),ids.get([g,Math.floor((q+l)/10),b,g?(q+b)%10:0].join())]);return out
  }
  const R=Array.from({length:31},(_,s)=>Array.from({length:46},(_,x)=>trans(s,x)));
  if(original)check(JSON.stringify(R)===JSON.stringify(original.R),"original numeric transition mismatch");
  const a=cert.positive,b=cert.chain[0],D=domain.grammar,H=domain.headClock.D;
  function run(N,w,start=N.starts){let s=start;for(let x of w)s=[...new Set(s.flatMap(u=>N.T[u][x]))];return s.sort((a,b)=>a-b)}
  function acc(N,w){return run(N,w).some(u=>N.F[u])}
  function scan(w,v,s,signals){let i=0;check(signals.length===w.length,"signal length");for(let j=0;j<w.length;j++){let t=signals[j],m=R[s][w[j]].filter(([r,y])=>r===t&&(y<0||v[i]===y));check(m.length===1,"scan transition "+j);if(m[0][1]>=0)i++;s=t}check(s===30&&i===v.length,"scan output")}
  function initial(w){let q=7;for(let x of w.slice(0,-1)){const {g,l,h,d}=ports[x];if(l!==Math.floor(q/10)||Math.floor((q+h)/10)!==g||d!==(g?(q+h)%10:0))return false;q=q%10+(g?1:(q+h)%10);if(q===0)return false}return badStart(q)===w.at(-1)}
  function done(w){let s=0;for(let x of w.slice(0,-1)){let r=R[s][x].filter(([t,y])=>t<11&&y<0);if(r.length!==1)return false;s=r[0][0]}return badFinish(w.at(-1),decode(s))}
  function growth(w){return w.slice(0,-1).filter(x=>ports[x].g===1).length}
  check(initial(cert.initial),"StackInit");scan(cert.initial,a,10,cert.initialSignals);
  for(let w of [cert.initial,a,...cert.chain])check(acc(D,w)&&acc(H,w),"domain/head-clock");
  for(let j=0;j<cert.chain.length-1;j++){scan(cert.chain[j],cert.chain[j+1],0,cert.scanSignals[j]);check(growth(cert.chain[j])===growth(cert.chain[j+1])+2,"clock loss")}
  check(done(cert.chain.at(-1)),"Done");
  check(a.length===51&&b.length===51&&growth(a)===19&&growth(b)===19&&a.at(-1)===44&&b.at(-1)===44,"length/budget/badge");
  check(a.slice(0,18).join()===b.slice(0,18).join()&&a.slice(-2).join()===b.slice(-2).join(),"ends");
  function monoid(N){for(let i=0;i<N.N;i++)check(run(N,a,[i]).join()===run(N,b,[i]).join(),"full badge-word monoid "+i);return N.N}
  function causal(k){
    const views=[];function full(c,p){views.push([c,...p]);if(p.length<k)for(let x=0;x<19;x++)full(c,[...p,x])}
    for(let c=0;c<11;c++)full(c,[]);
    function trunc(p){if(p.length===k)views.push([-1,...p]);else for(let x=0;x<19;x++)trunc([...p,x])}trunc([]);
    const ix=new Map(views.map((v,i)=>[v.join(),i])),cache=new Map();
    function step(i,x){let key=i*44+x;if(cache.has(key))return cache.get(key);const [c,...p]=views[i],out=[];
      function go(j,r,v){if(j===p.length){if(c===-1){out.push(ix.get([-1,...v].join()));return}
          for(let [s,y] of R[c][r])if(y===-1){let w=s>=11?[...v,s-11]:v;out.push(ix.get([w.length>k?-1:s>=11?0:s,...w.slice(0,k)].join()))}return}
        for(let [s,y]of R[11+p[j]][r])if(y>=0)go(j+1,y,[...v,s-11])}
      go(0,x,[]);check(out.every(Number.isInteger),"causal finite bounds");const u=[...new Set(out)];cache.set(key,u);return u
    }
    const ss=[],si=new Map(),st=[];function id(v){v=[...new Set(v)].sort((a,b)=>a-b);let key=v.join();if(!si.has(key)){si.set(key,ss.length);ss.push(v);st.push([])}return si.get(key)}
    function runSet(q,w){for(let x of w){if(st[q][x]===undefined)st[q][x]=id(ss[q].flatMap(i=>step(i,x)));q=st[q][x]}return q}
    let groups=new Map();for(let i=0;i<views.length;i++){
      const p=runSet(id([i]),a.slice(0,18));if(!groups.has(p)){const u=runSet(p,a.slice(18,-1)),v=runSet(p,b.slice(18,-1));check(u===v,"causal monoid k="+k+" view "+i);groups.set(p,{count:0,inputImage:ss[p].length,outputImage:ss[u].length})}groups.get(p).count++;
    }
    function reached(w){return ss[runSet(id([ix.get("0")]),w.slice(0,-1))].map(i=>views[i])}
    function live(w){let b=w.at(-1);return reached(w).some(([c,...p])=>p.every(q=>badStep(b,q)===b)&&(c===-1||badFinish(b,decode(c))))}
    if(k===2)for(let w of [a,...cert.chain])check(live(w),"semantic Q2");
    return {k,views:views.length,equal:views.length,groups:[...groups.values()],positiveEndpoint:k===2?reached(a):undefined}
  }
  const causalStats=[0,1,2].map(causal);
  return {initial:true,domain:true,scans:cert.chain.length-1,done:true,budgets:cert.chain.map(growth),Dmonoid:monoid(D),Hmonoid:monoid(H),causalStats}
}

if (require.main === module) { const fs = require('fs'); if (!process.argv[2]) throw Error('provide raw head-clock JSON packet'); console.log(JSON.stringify(verify(certificate,JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2)); }
module.exports={certificate,verify};
