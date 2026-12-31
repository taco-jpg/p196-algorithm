"use strict";
/* Independent whole-source/API review. This program does not invoke Lean,
   read object files, regenerate Fwd tables, or execute accepted proofs. */
function review010011(input) {
  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
  const B=input.bodies, map=JSON.parse(input.map_text);
  const checks=[], artifacts={}, observations={};
  const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const norm=s=>s.replace(/\s+/g,"");
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const hit=(name,ok,details={})=>checks.push({name,pass:!!ok,details});
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  const decl=(s,name)=>{
    const re=new RegExp("^(?:private\\s+)?(?:theorem|def|lemma|inductive|abbrev)\\s+"+name+"\\b","m");
    const at=s.search(re);if(at<0)throw new Error("Missing declaration "+name);
    const rem=s.slice(at),m=/\n(?=(?:(?:private\s+)?(?:theorem|def|lemma|inductive|abbrev)|namespace|end|#print)\s)/.exec(rem);
    return m?rem.slice(0,m.index):rem;
  };
  const header=(s,n)=>decl(s,n).split(":=")[0].trim();
  const pcore="source/P196/Direct196Overflow/BFourFourteenFourteenElevenReturn.lean.txt";
  const plate="source/P196/Direct196Overflow/BFourFourteenFourteenElevenLate.lean.txt";
  const core=B[pcore],late=B[plate],audit=B["audit/core_full1_predicate.lean.txt"],laudit=B["audit/late_full1.lean.txt"];
  const P=JSON.parse(B["dependency_plan.json"]),Q=JSON.parse(B["optional_late_dependency_plan.json"]);
  const old=JSON.parse(B["reference/literal_parent136_plan.json"]),L8=JSON.parse(B["reference/late8_plan.json"]);
  const donors=JSON.parse(B["donor_bindings.json"]);
  hit("original complete map identity",eq(pin(input.map_text),{bytes:12153,sha256:"04825463952cca2ca1a64c5b19e78ea4cbb8b4a931c199b8d15eddaa5e9a58a2",git_blob:"57479b4369bcf73a35c0b22362d8c28d67ee2cc9"}));
  hit("all32 input bodies present",map.files.length===32&&Object.keys(B).length===32);
  for(const f of map.files) {
    const actual=pin(B[f.path]);artifacts[f.path]=actual;
    hit("whole input identity "+f.path,eq(actual,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}),actual);
  }
  const C="P196.Direct196Overflow.BFourFourteenFourteenElevenReturn",T="P196.Direct196Overflow.BFourFourteenFourteenElevenLate";
  const rows=Object.keys(P.providers);
  hit("136 whole accepted rows equal inherited parent",rows.length===136&&eq(P.providers,old.providers),{compared:rows.length});
  hit("optional late accepted table remains whole136",eq(P.providers,Q.providers));
  hit("late8 original26 complete rows are literal subset",Object.keys(L8.providers).length===26&&Object.entries(L8.providers).every(([m,r])=>eq(P.providers[m],r)),{compared:Object.keys(L8.providers).length});
  hit("core has zero pending suppliers",P.pending_providers.length===0&&P.pending_provider_count===0);
  hit("optional late has exactly two pending suppliers",Q.pending_providers.length===2&&Q.pending_provider_count===2&&Q.pending_providers.every(r=>r.status==="SOURCE_ONLY_UNCOMPILED_PENDING_NATIVE"));
  for(const [label,plan,src,au,module,nodes,edges] of [
    ["core",P,core,audit,C,137,208],["late",Q,late,laudit,T,139,211]]) {
    const target=plan.targets[0],sourcepin=pin(src),auditpin=pin(au);
    hit(label+" source/audit/target identities",plan.targets.length===1&&target.module===module&&eq(target.source,sourcepin)&&eq(target.audit,auditpin));
    hit(label+" complete direct imports",eq(target.imports,imports(src)));
    const combined={...plan.providers};
    for(const r of plan.pending_providers||[])combined[r.module]=r;
    for(const r of plan.targets)combined[r.module]=r;
    const expectedGraph=Object.fromEntries(Object.entries(combined).map(([m,r])=>[m,r.imports]));
    hit(label+" graph exactly reflects all selected metadata imports",eq(plan.graph,Object.fromEntries(Object.entries(expectedGraph).map(([m,ds])=>[m,ds.filter(d=>d.startsWith("P196."))]))));
    const projectEdges=Object.values(expectedGraph).flat().filter(m=>m.startsWith("P196."));
    const missing=[...new Set(projectEdges.filter(m=>!combined[m]))];
    const standard=[...new Set(Object.values(expectedGraph).flat().filter(m=>!m.startsWith("P196.")))].sort();
    const order=plan.topological_order,seen=new Set(),ordering=[];
    for(const m of order) {
      if(!combined[m]||seen.has(m))ordering.push(m+":duplicate-or-unknown");
      for(const dep of expectedGraph[m]||[])if(dep.startsWith("P196.")&&!seen.has(dep))ordering.push(m+" before "+dep);
      seen.add(m);
    }
    const reachable=new Set();
    const visit=m=>{if(reachable.has(m)||!combined[m])return;reachable.add(m);for(const d of expectedGraph[m])visit(d);};
    visit(module);
    hit(label+" graph closure/standard roots",missing.length===0&&eq(standard,["Lean","Std"]),{missing,standard});
    hit(label+" graph minimal and acyclic",seen.size===nodes&&order.length===nodes&&ordering.length===0&&reachable.size===nodes,{nodes:seen.size,reachable:reachable.size,ordering});
    hit(label+" declared counts",Object.keys(combined).length===nodes&&projectEdges.length===edges&&plan.node_count===nodes&&plan.project_import_edges===edges,{nodes,projectEdges:projectEdges.length});
    hit(label+" audits and source have exact endpoint inventory",src.match(/^#print axioms /gm).length===target.full_theorem_count+target.definition_count&&au.match(/^#print axioms /gm).length===target.full_theorem_count+target.definition_count);
  }
  const pc=Q.pending_providers.find(r=>r.module===C),pl=Q.pending_providers.find(r=>r.module==="P196.Direct196Overflow.BFwdW3LateEightExclusions");
  hit("pending core source/audit match reviewed selection",eq(pc.source,P.targets[0].source)&&eq(pc.audit,P.targets[0].audit)&&eq(pc.imports,P.targets[0].imports));
  hit("pending late8 preserves original full source/audit/import record",eq(pl.source,L8.target.source)&&eq(pl.audit,L8.target.audit)&&eq(pl.imports,L8.target.imports));
  hit("late8 referenced complete source matches pending record",eq(pin(B["reference/late8_source.lean.txt"]),{bytes:pl.source.bytes,sha256:pl.source.sha256,git_blob:pl.source.git_blob}));
  hit("core and late qualifications retain uncompiled/historical status",P.status==="SOURCE_ONLY_UNCOMPILED"&&Q.status==="SOURCE_ONLY_UNCOMPILED_PENDING_TWO_SOURCE_PARENTS"&&P.qualification.includes("Historical three-stage")&&Q.qualification.includes("source-only parents"));
  hit("no admission or unsafe proof constructs in target sources",![core,late].some(s=>/^\s*(?:axiom|unsafe|opaque)\b|\bsorry\b|\badmit\b|\bby_contra\b|\bnative_decide\b/m.test(s)));
  hit("two official private aliases, no generic helper definitions copied",core.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&core.match(/^macro /gm).length===2&&!/^(?:private )?(?:theorem|def) (?:ng_cell|ng_old_inverse|growing_emission|actual_two_seven_seven_growing_predecessor)\b/m.test(core));
  for(const d of donors.donors) {
    const path="reference/sources/"+d.module+".lean.txt",s=B[path],row=P.providers[d.module];
    hit("whole accepted defining source bound "+d.module,!!s&&eq(pin(s),d.source)&&eq(row,d.provider_record),{source:d.source,authority:row.authority});
    hit("actual source imports match retained supplier row "+d.module,eq(imports(s),row.imports));
    for(const n of d.private_symbols||[])hit("exact private API "+d.module+"."+n,new RegExp("^private (?:theorem|def) "+n+"\\b","m").test(s)&&s.includes("namespace "+d.namespace));
    for(const n of d.public_symbols||[])hit("exact public API "+d.module+"."+n,new RegExp("^(?:theorem|def|inductive) "+n+"\\b","m").test(s));
  }
  hit("Ten alias has actual module and namespace",core.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&core.includes("let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  hit("Nine alias has distinct actual defining namespace",core.includes("let supplier := "+String.fromCharCode(96)+"P196.Actual196TwoFourteenPZeroAOneNineNineEleven")&&core.includes("let space := "+String.fromCharCode(96)+"Actual196TwoFourteenPZeroAOne"));
  const specs=[
    ["P196.Direct196Overflow.BTenEighteenZeroNineReturn","NgCell"],
    ["P196.Direct196Overflow.BTenEighteenZeroNineReturn","ng_cell"],
    ["P196.Direct196Overflow.BTenEighteenZeroNineReturn","ng_old_inverse"],
    ["P196.Direct196Overflow.BTenEighteenZeroNineReturn","growing_emission"],
    ["P196.Actual196TwoFourteenPZeroAOneNineNineEleven","actual_two_seven_seven_growing_predecessor"],
    ["P196.Actual196BSecondNongrowingRootOneGrowingRestriction","growing_source_balance"],
    ...["overflow_uncons","short_forward_nongrowing","nongrowing_prefix","growing_four_frame","actual_width_four_positive"].map(n=>["P196.Actual196FourteenSourceNineReturnSlice01",n]),
    ["P196.Actual196FourteenSourceNineReturnSlice02","actual_width_five_three"],
    ["P196.Direct196Overflow.ZeroGapASecondActual","previous_columns"],
    ...["NoOverflow","OverflowTail"].map(n=>["P196.Agent104P620Witness.PrefixInverse",n]),
    ...["segment","wordPrefix","wordPrefix_eq_range_map"].map(n=>["P196.Agent104P620Witness.ActualPrefix",n]),
    ...["Admissible","canonical_admissible","carry_bounded","folded_carry_transition","nextWidth","carry"].map(n=>["P196.Foundations.LychrelDigitSums",n])];
  const api=specs.map(([module,name])=>({module,name,body:decl(B["reference/sources/"+module+".lean.txt"],name)}));
  observations.complete_consulted_api_bodies=api;
  const find=n=>api.find(a=>a.name===n).body;
  hit("actual277 reused with its exact time2 and width4 guards",norm(header(find("actual_two_seven_seven_growing_predecessor"),"actual_two_seven_seven_growing_predecessor")).includes("(ht:2≤t)(hL:4≤L)")&&core.includes("actual_width_five_three (t-1) K y roomK canY"));
  hit("NG inverse retains non-nine and bounded-output prerequisites",norm(find("ng_old_inverse")).includes("(positive:1≤y)(bound:y≤17)(notNine:y≠9)(lobit:lo<2)"));
  hit("terminal nil is an existential reverse-carry obligation",norm(find("OverflowTail")).includes("(terminal:∃z,z<2∧carryaz=y)"));
  const predName="FourFourteenFourteenElevenEarlierAt",theorem="actual_four_fourteen_fourteen_eleven_history",lateTheorem="actual_late_four_fourteen_fourteen_eleven_history";
  const predDecl=decl(core,predName);
  const predicate=predDecl.slice(predDecl.indexOf(":=")+2).split("\n/--")[0].trim();
  const exStart=audit.indexOf("    (Canonical");
  const exEnd=audit.indexOf(") := rfl",exStart);
  const expanded=audit.slice(exStart+5,exEnd);
  hit("complete predicate rfl body literal",norm(predicate)===norm(expanded),{conjuncts:predicate.split("∧").length});
  hit("49 complete predicate conjunctions",predicate.split("∧").length===49);
  const ptype="Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Prop";
  hit("predicate full function signature",norm(audit).includes(norm("#check ("+predName+" : "+ptype+")")));
  const coreHeader="theorem "+theorem+" (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hh : h<2) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h]) : ∃ y K z R a b c r k, "+predName+" t L h d y K z R a b c r k";
  const coreCheck="#check ("+theorem+" : ∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h] → ∃ y K z R a b c r k, "+predName+" t L h d y K z R a b c r k)";
  hit("core complete public statement exactly expected",norm(header(core,theorem))===norm(coreHeader));
  hit("core full1 audit is entire expected statement",norm(audit).includes(norm(coreCheck)));
  const qualified="Direct196Overflow.BFourFourteenFourteenElevenReturn."+predName;
  const lateHeader="theorem "+lateTheorem+" (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hh : h<2) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h]) (late : 102≤t) : ∃ y K z R a b c r k, _root_."+qualified+" t L h d y K z R a b c r k ∧ a=0";
  const lateCheck="#check (Direct196Overflow.BFourFourteenFourteenElevenLate."+lateTheorem+" : ∀ (t L h : Nat) (d : Nat → Nat), 6≤L → h<2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 5=[4,14,14,11,1+4*h] → 102≤t → ∃ y K z R a b c r k, "+qualified+" t L h d y K z R a b c r k ∧ a=0)";
  hit("late full public statement retains time guard and whole history",norm(header(late,lateTheorem))===norm(lateHeader));
  hit("late full1 audit is entire expected statement",norm(laudit).includes(norm(lateCheck)));
  const ports=[];
  for(const [row,w,low,far] of [["y","K",["0","0","0","0","1"],["0","0","0","1","1"]],["z","R",["1","a","b","c","r"],["a","b","c","r","k"]]])for(let i=1;i<=5;i++){
    const a="carry (columnSum "+row+" "+w+") "+i+"="+low[i-1],b="carry (columnSum "+row+" "+w+") ("+w+"-"+i+")="+far[i-1];
    ports.push(a,b);hit("physical low/far "+row+" cut"+i,norm(predicate).includes(norm(a))&&norm(predicate).includes(norm(b)));
  }
  observations.physical_twenty_cuts=ports;
  hit("both own-width complete maps retained",norm(predicate).includes(norm("(∀ i, i<L → nextColumns (columnSum y K) K i=columnSum d L i)"))&&norm(predicate).includes(norm("(∀ i, i<K → nextColumns (columnSum z R) R i=columnSum y K i)")));
  hit("physical terminal k defined before raw nil",core.includes("let k := carry q (R-5)")&&core.includes("have rev4 : SevenColumn.carry (q 4) k=r := back 4")&&core.includes("exact OverflowTail.nil ⟨k,hk,terminal⟩"));
  hit("two actual witnesses selected once",core.split("ZeroGapASecondActual.previous_columns").length-1===1&&core.split("accepted010Nine[actual_two_seven_seven_growing_predecessor]").length-1===1);
  hit("same y/K used for277 accepted predecessor",norm(core).includes(norm("(t-1) K y (by omega) (by omega) canY firstY")));
  hit("natural subtraction and let-q normalization explicit",core.includes("show t-1-1=t-2 by omega")&&core.includes("change nextWidth q K=L at widthY")&&core.includes("change nextWidth p R=K at widthZ")&&core.includes("change carry p R=1 at oneZ"));
  hit("derived clock uses same oldest canonical row",core.includes("actual_width_five_three (t-2) R z (by omega) canZ"));
  hit("late calls core once and preserves original returned predicate",late.split("Return.actual_four_fourteen_fourteen_eleven_history").length-1===1&&late.includes("have kept := history")&&late.includes("exact ⟨y,K,z,R,a,b,c,r,k,kept,aZero⟩"));
  hit("late applies old coverage to SAME z/R at exact t-2",norm(late).includes(norm("(t-2) R z canZ (by omega)"))&&late.includes("avoid.1 bad")&&late.includes("avoid.2.1 bad"));
  const destruct=late.slice(late.indexOf("rcases history with ⟨")+"rcases history with ⟨".length,late.indexOf("⟩",late.indexOf("rcases history with ⟨"))).replace(/\s+/g,"").split(",");
  hit("late49-field destructuring exact canonical/source positions",destruct.length===49&&destruct[28]==="canZ"&&destruct[33]==="sourceZ"&&destruct[3]==="ha"&&destruct[4]==="hb",{destruct});
  // Independent original-equation local enumeration. No accepted graph or orbit is run.
  const C10=(x,b)=>Math.floor((x+b)/10),D10=(x,b)=>(x+b)%10;
  function ng(outputs) {
    let states=[{q:[],lo:[0],far:[0]}];
    for(const out of outputs) {
      const next=[];
      for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<2;z++) {
        const lo=s.lo.at(-1),far=s.far.at(-1);
        if(C10(x,z)===far&&D10(x,lo)+D10(x,z)===out)next.push({q:[...s.q,x],lo:[...s.lo,C10(x,lo)],far:[...s.far,z]});
      }states=next;
    }return states;
  }
  function growing(outputs) {
    let states=[];
    for(let q0=0;q0<=18;q0++)for(let a=0;a<2;a++)if(1+D10(q0,0)===outputs[0]&&C10(q0,a)===1)states.push({q:[q0],lo:[0,C10(q0,0)],far:[1,a]});
    for(let i=1;i<outputs.length;i++) {
      const next=[];
      for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<2;z++) {
        if(C10(x,z)===s.far[i]&&D10(x,s.lo[i])+D10(s.q[i-1],s.far[i])===outputs[i])next.push({q:[...s.q,x],lo:[...s.lo,C10(x,s.lo[i])],far:[...s.far,z]});
      }states=next;
    }return states;
  }
  const raw=[];
  for(let h=0;h<2;h++) {
    const ngs=ng([4,14,14,11,1+4*h]),gs=growing([4,14,14,11,1+4*h]),zrows=growing([2,7,7,5,10+2*h]);
    hit("original equations current NG unique h"+h,eq(ngs,[{q:[2,7,7,5,10+2*h],lo:[0,0,0,0,0,1],far:[0,0,0,0,1,1]}]),{profiles:ngs});
    hit("original equations current G empty h"+h,gs.length===0);
    hit("complete older G profile count h"+h,zrows.length===(h===0?32:20),{count:zrows.length});
    const rawSet=new Set(zrows.map(JSON.stringify)),formula=[];
    for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++)if(c+h<=1+r&&k+h<=1+r){
      formula.push({q:[11,5+9*a,2+9*b,3+9*c,7+2*h+9*r],lo:[0,1,a,b,c,r],far:[1,a,b,c,r,k]});
    }
    hit("formula is exactly complete original-equation set h"+h,rawSet.size===formula.length&&formula.every(s=>rawSet.has(JSON.stringify(s))));
    raw.push(...zrows.map(s=>({h,...s})));
  }
  for(const R of [5,6,7,8]) {
    const i=R-5,possible=raw.filter(s=>s.q[i]===s.q[4]);
    hit("width"+R+" necessary reflection leaves none",possible.length===0,{reflected_index:i});
  }
  const parity=raw.filter(s=>s.q[4]%2===0),width9=parity.filter(s=>s.far[5]===s.lo[4]);
  hit("width9 parity forces r1 without deleting either h",parity.length===32&&parity.every(s=>s.far[4]===1)&&[0,1].every(h=>parity.some(s=>s.h===h)));
  hit("width9 physical k=c still retains16 necessary local profiles",width9.length===16&&[0,1].every(h=>width9.some(s=>s.h===h)));
  const neutral=raw.filter(s=>s.h===1&&s.far[4]===0);
  hit("neutral-nine h1 r0 branch retained with physical c=k=0",neutral.length===4&&neutral.every(s=>s.q[4]===9&&s.lo[4]===0&&s.far[5]===0));
  let fifthFailures=[],fourteenFailures=[];
  for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(D10(x,1)+D10(13,z)===14)fourteenFailures.push([x,z]);
  for(let h=0;h<2;h++)for(let D=0;D<19;D++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++){
    if(C10(3+9*c,r)===c&&D10(D,c)+D10(3+9*c,r)===10+2*h&&C10(D,k)===r)
      if(D!==7+2*h+9*r||C10(D,c)!==r||c+h>1+r||k+h>1+r)fifthFailures.push([h,D,c,r,k]);
  }
  hit("new first14 digit contradiction independent scalar cases",fourteenFailures.length===0);
  hit("new fifth-cell lemma independent bounded cases",fifthFailures.length===0);
  observations.original_equation_profiles=raw;
  observations.width9_necessary_profiles=width9;
  observations.profile_qualification="Finite local necessary profiles only; no actual occurrence, graph coverage, or source compilation inferred.";
  const bounded=JSON.parse(B["bounded_peer/review.json"]);
  hit("bounded peer remains explicitly separate from whole source peer",bounded.status==="PASS_BOUNDED_SCALAR_API_REVIEW_SOURCE_NOT_REVIEWED"&&bounded.passed===29&&bounded.failed===0);
  return {schema:"p196.010011.independent-whole-source-checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"FINDINGS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,observations,input_artifacts:artifacts,actions:{native:0,source_edits:0,accepted_proof_replays:0,provider_object_reads:0,accepted_forward_graph_recomputations:0,dependency_metadata_graph_checks:2},qualification:"Complete selected source/audit/API review plus metadata graph and new local equations only. Prior supplier qualifications are inherited literally."};
}
if(typeof module!=="undefined")module.exports=review010011;
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),a=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),b=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
 const result=review010011({map_text:a.map_text,bodies:{...a.bodies,...b.bodies}});
 process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
}
