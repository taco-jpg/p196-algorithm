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


function residualInverseToolkit(){
 const d=x=>x%10,c=x=>Math.floor(x/10),fm=new Map(),gm=new Map(),rm=new Map();
 function flat(a,b,rs){const key=JSON.stringify([a,b,rs]);if(fm.has(key))return fm.get(key);if(!rs.length)return[[]];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(q+bp)===b&&d(q+a)+d(q+bp)===r)
   for(const suffix of flat(ap,bp,tail))out.push([q,...suffix]);
  fm.set(key,out);return out;
 }
 function grow(p,a,b,rs){const key=JSON.stringify([p,a,b,rs]);if(gm.has(key))return gm.get(key);if(!rs.length)return[0,1].some(z=>c(p+z)===b)?[[]]:[];const[r,...tail]=rs,out=[];
  for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++)if(c(q+a)===ap&&c(p+bp)===b&&d(q+a)+d(p+bp)===r)
   for(const suffix of grow(q,ap,bp,tail))out.push([q,...suffix]);
  gm.set(key,out);return out;
 }
 function roots(p){const key=JSON.stringify(p);if(rm.has(key))return rm.get(key);if(!p.length)return[[]];const out=flat(0,0,p).map(q=>q.slice());
  for(let q=0;q<=18;q++)if(d(q)+1===p[0])for(const suffix of grow(q,c(q),1,p.slice(1)))out.push([q,...suffix]);
  const positive=out.filter(q=>q[0]>0);rm.set(key,positive);return positive;
 }
 function layer(ps,cap){const out=[],seen=new Set();for(let i=ps.length-1;i>=0;i--){const r=roots(ps[i]);for(let j=r.length-1;j>=0;j--){const k=JSON.stringify(r[j]);if(!seen.has(k)){seen.add(k);out.push(r[j]);if(out.length>cap)return{status:"STATE_CAP",cap,partial_count:out.length};}}}return{status:"COMPLETE",values:out.reverse()};}
 return {roots,flat,grow,layer};
}
function review010(inputText,B){
  const I=JSON.parse(inputText),J=JSON.parse(I.prior_complete_inputs),P=JSON.parse(I.plan),LP=JSON.parse(I.late_plan),SP=JSON.parse(I.selected_parent_plan),JP=JSON.parse(J.plan),U=JSON.parse(I.whole_union);
  const checks=[],api=[],info={standard_root_projection:[],actual_import_graph:{},source_headers:{},provider_provenance:[]};
  const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});return !!pass;};
  const norm=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)});
  const verify=(id,s,p)=>{const a=pin(s);check(id,same(a,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob}),{actual:a,expected:p});return a;};
  const imports=s=>[...s.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const body=x=>typeof x==="string"?x:x.body;
  const sourceFor=n=>n===B.target?I.source:n==="P196.DigitCarry.SurvivingCylinderAncestry"?I.surviving_source:n==="P196.Direct196Overflow.BFourFourteenFourteenElevenLate"?I.late_source:J.actual_provider_sources[n]?body(J.actual_provider_sources[n]):body(J.pending_sources[n]);
  function balanced(s,start,open,close){let depth=0;for(let e=start;e<s.length;e++){if(s[e]===open)depth++;else if(s[e]===close&&--depth===0)return[s.slice(start,e+1),e+1];}throw Error("unclosed literal");}
  function leanArray(s,name){const re=new RegExp("(?:private\\s+)?def\\s+"+name+"\\s*:\\s*List \\(List Nat\\)\\s*:=");const m=re.exec(s);if(!m)throw Error("missing array "+name);const start=s.indexOf("[",m.index+m[0].length);return JSON.parse(balanced(s,start,"[","]")[0]);}
  function declaration(s,kind,name){const re=new RegExp("^(?:private\\s+)?"+kind+"\\s+"+name+"\\b","m"),m=re.exec(s);if(!m)return null;const tail=s.slice(m.index),next=/\n(?=(?:private\s+)?(?:theorem|def|macro)\s|#print|end\s|set_option\s)/.exec(tail);return next?tail.slice(0,next.index):tail;}
  function requireApi(n,kind,name,need){const s=sourceFor(n),d=declaration(s,kind,name);check("api:"+n+"."+name,!!d&&need.every(x=>norm(d).includes(norm(x))));if(d)api.push({module:n,name,kind,source:pin(s),complete_declaration:d});return d;}
  verify("complete retained inputs",inputText,B.inputs);
  verify("selected source",I.source,B.source);verify("full audit",I.audit,B.audit);verify("imported audit",I.imported,B.imported);verify("selected plan",I.plan,B.plan);
  const headers=[...I.source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  check("one public theorem only",same(headers,["actual_late_four_fourteen_fourteen_eleven_impossible"]));
  check("full public header literal",I.source.includes(B.expected_public_type+" := by"));
  const ah=I.audit.slice(I.audit.indexOf("example")+"example".length,I.audit.indexOf(" :="));
  const ph=B.expected_public_type.replace(/^theorem\s+\w+/,"");
  check("full audit literal theorem type",norm(ah)===norm(ph));
  check("full audit exact invocation",I.audit.includes("_root_."+B.endpoint+" t L h d room hh can head late"));
  check("full audit one example",(I.audit.match(/^example\b/gm)||[]).length===1);
  check("full and separate imported axiom endpoint",I.audit.includes("#print axioms _root_."+B.endpoint)&&I.imported.includes("#print axioms _root_."+B.endpoint));
  check("separate imported audit exactly one print",(I.imported.match(/^#print axioms/gm)||[]).length===1);
  check("target counts full1 and no predicates",P.targets.length===1&&P.targets[0].full_theorem_count===1&&P.targets[0].definition_count===0&&P.targets[0].definition_endpoints.length===0);
  check("target source-only label",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
  check("no proof admissions or native decide",!/\b(sorry|admit|native_decide|axiom)\b/.test(I.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  check("strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000"].every(x=>I.source.includes(x)));
  check("Lean imported for official private-name macro",imports(I.source)[0]==="Lean"&&I.source.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  check("private supplier namespace and module exact",I.source.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&I.source.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn"));
  const all={...P.providers,...P.pending_providers,[B.target]:P.targets[0]};
  check("provider and project counts",Object.keys(P.providers).length===158&&Object.keys(P.pending_providers).length===4&&Object.keys(all).length===163&&P.node_count===163);
  for(const[n,r]of Object.entries(all)){
    const s=sourceFor(n);verify("source identity:"+n,s,r.source);
    const im=imports(s),pr=im.filter(x=>x.startsWith("P196."));
    check("complete source import row:"+n,same(im,r.imports));
    check("project graph projection:"+n,same(pr,P.graph[n]));
    check("all direct imports accounted:"+n,im.every(x=>all[x]||P.standard_roots.includes(x)));
    info.actual_import_graph[n]=im;info.source_headers[n]=im;
    if(!same(im,P.graph[n]))info.standard_root_projection.push({module:n,full_imports:im,frozen_projection:P.graph[n]});
    if(P.providers[n]&&n!=="P196.DigitCarry.SurvivingCylinderAncestry"){
      check("literal inherited provider row:"+n,same(r,JP.providers[n]));
      info.provider_provenance.push({module:n,literal_from:"prior_complete_inputs.plan",object_metadata_present:r.object!==null&&r.object!==undefined});
    }
  }
  check("157 literal inherited rows",Object.keys(JP.providers).length===157&&Object.keys(JP.providers).every(n=>same(P.providers[n],JP.providers[n])));
  check("136 original010 whole rows",Object.keys(LP.providers).length===136&&Object.keys(LP.providers).every(n=>same(P.providers[n],LP.providers[n])));
  check("145 selected-parent whole rows",Object.keys(SP.providers).length===145&&Object.keys(SP.providers).every(n=>same(P.providers[n],SP.providers[n])));
  check("historical provider custody count literal",same(P.provider_custody_counts,{literal_original_010_providers:136,additional_historical_source_rows_with_null_objects:22,new_acceptances:0}));
  const surv=P.providers["P196.DigitCarry.SurvivingCylinderAncestry"];
  check("Surviving raw object remains null",surv.object===null&&surv.authority.raw_object_pin===null&&surv.authority.canonical_object_pool_admission_claimed===false);
  verify("original Surviving receipt",I.surviving_receipt,surv.authority.original_receipt);
  check("original three-stage qualification retained",surv.authority.historical_qualification.includes("No fourth gate")&&surv.authority.qualification_scope.includes("Receipt-level"));
  check("historical receipt source identity",I.surviving_receipt.includes(surv.source.git_blob)&&I.surviving_receipt.includes("lean4checker P196.DigitCarry.SurvivingCylinderAncestry"));
  check("old pending Return and Fwd whole rows retained",LP.pending_providers.every(r=>same(P.pending_providers[r.module],r)));
  check("late former target original row retained",same(P.pending_providers["P196.Direct196Overflow.BFourFourteenFourteenElevenLate"].original_row,LP.targets[0]));
  check("terminal core remains pending",P.pending_providers["P196.DigitCarry.TerminalPrefixCylinderAncestry"].status==="SOURCE_ONLY_NATIVE_PENDING"&&P.pending_providers["P196.DigitCarry.TerminalPrefixCylinderAncestry"].object===null);
  check("no unrequested sibling imports",Object.keys(all).every(n=>!/(TerminalNineGrowing|TerminalGrowingSixth|BFiveTwelveTenTwelveNineSelected|BFiveTwelveTenTwelveNineExcluded)/.test(n)));
  const index=new Map(P.topological_order.map((n,i)=>[n,i]));
  check("topological order exact node set",index.size===163&&Object.keys(all).every(n=>index.has(n)));
  check("all project edges precede dependents",Object.entries(P.graph).every(([n,ds])=>ds.every(d=>index.get(d)<index.get(n))));
  check("project edge count",Object.values(P.graph).reduce((n,ds)=>n+ds.length,0)===P.project_import_edges);
  const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);for(const d of P.graph[n])visit(d);}visit(B.target);
  check("minimal all project nodes reachable",reachable.size===163);
  check("standard roots explicitly declared",same(P.standard_roots,["Lean","Std"]));
  check("no source conflict in project projection",info.standard_root_projection.every(r=>r.full_imports.filter(x=>x.startsWith("P196.")).join("|")===r.frozen_projection.join("|")));
  const fm="P196.Foundations.LychrelDigitSums",tm="P196.DigitCarry.TerminalPrefixCylinderAncestry",sm="P196.DigitCarry.SurvivingCylinderAncestry",ten="P196.Direct196Overflow.BTenEighteenZeroNineReturn",ret="P196.Direct196Overflow.BFourFourteenFourteenElevenReturn",late="P196.Direct196Overflow.BFourFourteenFourteenElevenLate";
  requireApi(fm,"theorem","numeric196_width_bounds",["Canonical (Lychrel196.orbit 196 K) e W","K+11 ≤ 4*W"]);
  requireApi(fm,"theorem","folded_carry_transition",["i < L","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"]);
  requireApi(fm,"theorem","carry_bounded",["q i ≤ 18","∀ i, i ≤ L → carry q i ≤ 1"]);
  requireApi(fm,"theorem","canonical_admissible",["Canonical n d L","Admissible L (columnSum d L)"]);
  requireApi(ten,"theorem","growing_emission",["private theorem","0 < i","i < L","carry p L = 1","(p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10"]);
  requireApi(tm,"theorem","actual_prefix_inverse_closed",["(v : Nat)","(hd : Canonical v d K)","(he : Canonical (step v) e J)","(hn : 1≤n) (hk : n≤K)","∈ rootsInvClosed"]);
  requireApi(tm,"def","rootsInvClosed",["flatInv 0 0","growInvClosed q (q/10) 1","p.headD 0 > 0"]);
  requireApi(tm,"def","growInvClosed",["terminalBit p b","(q+a)/10=ap","(p+bp)/10=b"]);
  requireApi(tm,"def","terminalBit",["(List.range 2).any","(p+z)/10=b"]);
  requireApi(sm,"def","Cover",["∃ p,p∈ps ∧ cols q 0 p.length=p"]);
  requireApi(sm,"theorem","take_cols",["(hm : m≤n)","(cols q i n).take m=cols q i m"]);
  requireApi(sm,"def","coverChain",["a::b::rest => coverageCheck a b && coverChain (b::rest)"]);
  requireApi(sm,"theorem","coverChain_actual196",["xs.length+24≤t","Canonical (orbit 196 (t+1-xs.length)) e J","Cover (xs.getLastD [])"]);
  requireApi("P196.Actual196TwoFourteenPZeroAOneObstruction","theorem","actual_six_four_ten_impossible",["(hL : 4 ≤ L)","(hd : Canonical (orbit 196 t) d L)","[6,4,10]) : False"]);
  const pd=requireApi(ret,"def","FourFourteenFourteenElevenEarlierAt",["10≤L ∧ 9≤R","K=L","carry (columnSum y K) (K-5)=1","carry (columnSum z R) 5=r","carry (columnSum z R) (R-5)=k","SevenColumn.carry (7+2*h+9*r) k=r","c+h≤1+r ∧ k+h≤1+r"]);
  requireApi(late,"theorem","actual_late_four_fourteen_fourteen_eleven_history",["(late : 102≤t)","FourFourteenFourteenElevenEarlierAt","∧ a=0"]);
  check("original history has 49 conjunction fields",(pd.slice(pd.indexOf(": Prop :=")+9,pd.indexOf("/--")<0?undefined:pd.indexOf("/--")).match(/∧/g)||[]).length===48);
  const survSource=I.surviving_source,covers={};
  for(const n of [4,11,15,16])covers[n]=leanArray(survSource,"cover"+n);
  for(const[n,p]of [[4,[1,15]],[11,[1,6,2]],[11,[7,4,10]],[15,[1,8,2]]])check("old public cover membership:"+p.join(","),covers[n].some(q=>same(p,q)));
  check("old cover16 literally empty",covers[16].length===0);
  for(let n=5;n<=16;n++)requireApi(sm,"theorem","cover"+n+"_checked",["coverageCheck cover"+(n-1)+" cover"+n+"=true"]);
  check("five and only five safe cuts",norm(declaration(I.source,"def","safeCut"))===norm("private def safeCut (p : List Nat) : Bool := decide (p.take 3=[1,8,2] ∨ p.take 2=[1,15] ∨ p.take 3=[1,6,2] ∨ p.take 3=[7,4,10] ∨ p.take 3=[6,4,10])"));
  check("cover cut guards 26/37/30/30 exact",I.source.includes("change 2+24≤t")&&I.source.includes("change 13+24≤t")&&(I.source.match(/change 6\+24≤t/g)||[]).length===2);
  const layers=Array.from({length:31},(_,n)=>leanArray(I.source,"layer"+n));
  check("new literal list sizes",same(layers.map(x=>x.length),B.expected_counts));
  check("exact saved union list order",same(layers,U.layers));
  check("saved union counts retained",same(U.counts,B.expected_counts));
  const scalar=[],computedInitial=new Map();
  for(let h=0;h<2;h++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++)for(let j=0;j<2;j++)for(let s=0;s<19;s++){
    const d=7+2*h+9*r;
    if(c+h<=1+r&&k+h<=1+r&&Math.floor((d+k)/10)===r&&Math.floor((s+j)/10)===k&&(s+r)%10+(d+k)%10>=9){
      const p=[11,5,2+9*b,3+9*c,d,s];scalar.push({h,b,c,r,k,j,s,head:p,emitted_sixth:(s+r)%10+(d+k)%10});computedInitial.set(p.join(","),p);
    }
  }
  check("all 434 original initial profiles retained",scalar.length===434&&computedInitial.size===220);
  const set0=new Set(layers[0].map(p=>p.join(",")));
  check("initial220 exact coverage",computedInitial.size===set0.size&&[...computedInitial.keys()].every(k=>set0.has(k)));
  const cut=p=>p[0]===1&&p[1]===15?"115":same(p.slice(0,3),[1,8,2])?"182":same(p.slice(0,3),[1,6,2])?"162":same(p.slice(0,3),[7,4,10])?"7410":same(p.slice(0,3),[6,4,10])?"6410":null;
  const kit=residualInverseToolkit(),steps=[];
  for(let n=0;n<31;n++){
    const a=layers[n];check("layer shape:"+n,a.every(p=>p.length===6&&p[0]>0&&p.every(x=>Number.isInteger(x)&&0<=x&&x<=18)));
    check("layer unique:"+n,new Set(a.map(p=>p.join(","))).size===a.length);
    if(n===30)continue;
    const next=new Set(layers[n+1].map(p=>p.join(","))),reached=new Set(),miss=[],st={layer:n,input_count:a.length,next_count:next.size,raw_edges:0,membership_edges:0,cut_edges:0,cuts:{},missing:miss};
    for(const p of a)for(const q of kit.roots(p)){st.raw_edges++;const k=q.join(",");if(next.has(k)){st.membership_edges++;reached.add(k);}else{const c=cut(q);if(c){st.cut_edges++;st.cuts[c]=(st.cuts[c]||0)+1;}else miss.push({input:p,missing:q});}}
    st.unreached_next=[...next].filter(k=>!reached.has(k));
    check("new transition complete original equations:"+n,miss.length===0,st);
    check("no unexplained next rows:"+n,st.unreached_next.length===0);
    check("literal kernel certificate declaration:"+n,I.source.includes("private theorem layer"+n+"_checked : closedStep layer"+n+" layer"+(n+1)+"=true := by\n  decide"));
    steps.push(st);
  }
  check("empty final literal",layers[30].length===0);
  check("initial kernel certificate retains all six binary parameters",I.source.includes("∀ h b c r k j : Fin 2, ∀ s : Fin 19,")&&I.source.includes("(s.val+j.val)/10=k.val"));
  check("all layers ordered once in final chain",I.source.includes("["+Array.from({length:31},(_,n)=>"layer"+n).join(",")+"]"));
  check("all thirty checked relations used",Array.from({length:30},(_,n)=>"layer"+n+"_checked").every(x=>I.source.slice(I.source.indexOf("private theorem complete_chain")).includes(x)));
  check("physical Y reflected index and next carry",I.source.includes("K-1-5=K-6")&&I.source.includes("carry (columnSum y K) (K-6)≤1")&&I.source.includes("yr5] at reflectedY"));
  check("physical Z reflected index and terminal retained",I.source.includes("R-1-5=R-6")&&I.source.includes("(columnSum z R 5+carry (columnSum z R) (R-6))/10=k"));
  check("same Z growing map and sixth equality",I.source.includes("(mapsZ 5 (by omega)).symm.trans emitted")&&I.source.includes("(columnSum z R 5+r)%10+(7+2*h+9*r+k)%10"));
  check("final carries remain free",I.source.includes("⟨r,hr⟩ ⟨k,hk⟩")&&I.source.includes("⟨carry (columnSum z R) (R-6),nextFarZ⟩")&&!I.source.includes("have rZero")&&!I.source.includes("have kZero"));
  check("clock argument conservative and natural subtraction exact",I.source.includes("(ht : xs.length+37≤t)")&&I.source.includes("s+1-(b::rest).length=t+1-(a::b::rest).length")&&I.source.includes("change 31+37≤t-2"));
  check("generic cut is same actual predecessor",I.source.includes("actual_safeCut_false s J e he age roomJ cut")&&I.source.includes("(orbit 196 s) e d J K 6 he hdStep (by decide) roomJ"));
  check("final same selected row and empty-list contradiction",I.source.includes("closedChain_actual196 allLayers (t-2) R z canZ guard")&&I.source.includes("have lastEmpty : allLayers.getLastD []=[] := rfl"));
  check("new obligations have unbounded proof heartbeats only",(I.source.match(/set_option maxHeartbeats 0 in/g)||[]).length===31&&!I.source.includes("maxRecDepth 0"));
  const summary={passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,new_initial_profiles:scalar.length,new_initial_prefixes:computedInitial.size,literal_lists:31,new_closed_transition_relations:30,project_nodes:163,project_edges:P.project_import_edges,inherited_rows:158,full_public_theorems:1,predicates:0,old_accepted_certificate_evaluations:0,native_actions:0,provider_replays:0,object_reads:0};
  return {schema:"p196-late010011-independent-checks-v1",status:summary.failed?"REVIEW_FINDINGS":"STATIC_SOURCE_API_AND_NEW_RELATIONS_PASS_NATIVE_PENDING",summary,checks,source_import_projection:info.standard_root_projection,complete_import_graph:info.actual_import_graph,api_inventory:api,independent_initial_profiles:scalar,independent_transitions:steps,qualification:B.scope,authorship_disclosure:B.authorship_disclosure};
}

if (typeof module !== 'undefined') { module.exports = {review010}; if (require.main === module) { const fs=require('fs'); const result=review010(fs.readFileSync(process.argv[2],'utf8'),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))); process.stdout.write(JSON.stringify(result,null,2)+'\n'); if(result.summary.failed)process.exitCode=1; } }
