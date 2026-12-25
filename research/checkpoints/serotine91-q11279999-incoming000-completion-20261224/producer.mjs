function produceQIncoming000() {
  "use strict";
  const target = [11,2,7,9,9,9,9,10,9,9,9,9,7,2,11];
  const width = target.length;
  const stats = {inverse_targets:0, recursive_states:0, outer_trials:0, center_trials:0, forward_word_checks:0, canonical_realization_checks:0};
  const key = w => w.join(",");
  const eq = (a,b) => a.length === b.length && a.every((v,i) => v === b[i]);
  const assert = (ok,msg) => {if (!ok) throw new Error(msg);};
  function forwardWord(p) {
    const carries = [0], digits = [];
    for (let i=0;i<p.length;i++) {const s=p[i]+carries[i];digits.push(s%10);carries.push(Math.floor(s/10));}
    if (carries[p.length] !== 0) return {growth:1, carries, digits, word:null};
    return {growth:0,carries,digits,word:digits.map((v,i)=>v+digits[p.length-1-i])};
  }
  function reverseNongrowth(q) {
    assert(q.length===width && q.every((v,i)=>Number.isInteger(v)&&v>=0&&v<=18&&v===q[width-1-i]),"Bad inverse target");
    stats.inverse_targets++;
    const found=[],seen=new Set();
    function visit(i,cf,cb,half,ports) {
      stats.recursive_states++;
      if (i===Math.floor(width/2)) {
        for (let p=0;p<=18;p+=2) {
          stats.center_trials++;
          if (Math.floor((p+cf)/10)!==cb || 2*((p+cf)%10)!==q[i]) continue;
          const source=[...half,p,...half.slice().reverse()];
          const sk=key(source);assert(!seen.has(sk),"Duplicate complete predecessor");
          const f=forwardWord(source);stats.forward_word_checks++;
          assert(f.growth===0&&eq(f.word,q),"Reverse/forward mismatch");
          assert(source[0]>0 && source[i]%2===0,"Unrealizable source");
          seen.add(sk);found.push({source,target:q.slice(),carries:f.carries,next_digits:f.digits,ports:[...ports,{index:i,p,forward_carry:cf,backward_carry:cb}]});
        }
        return;
      }
      for (let p=(i===0?1:0);p<=18;p++) for(let b=0;b<=1;b++) {
        stats.outer_trials++;
        if (Math.floor((p+b)/10)!==cb || (p+cf)%10+(p+b)%10!==q[i]) continue;
        visit(i+1,Math.floor((p+cf)/10),b,[...half,p],[...ports,{index:i,p,forward_carry:cf,backward_carry:cb,inner_backward_carry:b}]);
      }
    }
    visit(0,0,0,[],[]);
    return found;
  }
  const layers=[{depth:0,words:[target]}],edgeLayers=[],parent=new Map();
  for(let depth=1;depth<=3;depth++) {
    const edges=[],words=[],seen=new Set();
    for(const q of layers[depth-1].words) {
      for(const e of reverseNongrowth(q)) {
        const sk=key(e.source);assert(!seen.has(sk),"One deterministic source has two targets");
        seen.add(sk);words.push(e.source);edges.push(e);parent.set(sk,{depth,target:e.target});
      }
    }
    layers.push({depth,words});edgeLayers.push({depth,edges});
  }
  const paths=layers[3].words.map(p=>{
    const p2=parent.get(key(p));assert(p2&&p2.depth===3,"Missing depth3 parent");
    const p1=parent.get(key(p2.target));assert(p1&&p1.depth===2,"Missing depth2 parent");
    const p0=parent.get(key(p1.target));assert(p0&&p0.depth===1&&eq(p0.target,target),"Missing depth1 parent");
    return {words:[p,p2.target,p1.target,target]};
  });
  function realize(w) {
    const ds=Array(width).fill(0);
    for(let i=0;i<Math.floor(width/2);i++){ds[i]=Math.max(0,w[i]-9);ds[width-1-i]=Math.min(w[i],9);}
    ds[Math.floor(width/2)]=w[Math.floor(width/2)]/2;
    assert(ds.every(v=>Number.isInteger(v)&&v>=0&&v<=9)&&ds[width-1]>0,"Bad canonical realization");
    const n=BigInt(ds.slice().reverse().join(""));
    assert(eq(ds.map((v,i)=>v+ds[width-1-i]),w),"Digit realization mismatch");
    stats.canonical_realization_checks++;
    return {n,digits_lsd_first:ds};
  }
  const digits = n => n.toString().split("").reverse().map(Number);
  const columnWord = n => {const d=digits(n);return d.map((v,i)=>v+d[d.length-1-i]);};
  const reverse = n => BigInt(n.toString().split("").reverse().join(""));
  const step = n => n+reverse(n);
  const palindrome = n => n===reverse(n);
  const witnesses=[];
  for (const path of paths) {
    const r=realize(path.words[0]),orbit=[r.n];
    for(let i=0;i<7;i++)orbit.push(step(orbit[i]));
    const clock=orbit.slice(0,7).map((n,i)=>orbit[i+1].toString().length-n.toString().length);
    const firstPal=orbit.findIndex(palindrome);
    const sourceWords=orbit.slice(0,4).map(columnWord);
    assert(sourceWords.every((w,i)=>eq(w,path.words[i])),"Numeric incoming path mismatch");
    const expectedClock=[0,0,0,1,0,0,0];
    witnesses.push({
      start:r.n.toString(),digits_lsd_first:r.digits_lsd_first,
      orbit:orbit.map(String),clock,first_palindrome_index:firstPal,
      start_mod11:Number(r.n%11n),q_mod11:Number(orbit[3]%11n),
      same_incoming_words:true,
      clock0001000:eq(clock,expectedClock),
      first_palindrome_at_seven:firstPal===7
    });
  }
  assert(witnesses.every(w=>w.clock0001000&&w.first_palindrome_at_seven),"Unexpected finite Q future behavior");
  return {
    schema:"p196-r91-single-q-incoming000-computation-v1",
    status:"COMPUTATIONAL_ONLY_NOT_LEAN_ACCEPTED",
    scope:{target,width,reverse_steps:3,reverse_mode:"nongrowth_only",ordinary196_orbit_queries:0,other_inverse_targets:0},
    stats,
    layer_counts:layers.map(l=>({depth:l.depth,words:l.words.length})),
    edge_counts:edgeLayers.map(l=>({depth:l.depth,edges:l.edges.length})),
    path_count:paths.length,layers,edge_layers:edgeLayers,paths,
    witness_count:witnesses.length,witnesses,
    selected_path_index:paths.findIndex(p=>p.words[0].slice(0,6).join(",")==="1,7,15,10,9,8"),
    selected_witness:witnesses[paths.findIndex(p=>p.words[0].slice(0,6).join(",")==="1,7,15,10,9,8")]??null
  };
}

// Reproduce only the recorded single-target, depth-three result.
console.log(JSON.stringify(produceQIncoming000(), null, 2));
