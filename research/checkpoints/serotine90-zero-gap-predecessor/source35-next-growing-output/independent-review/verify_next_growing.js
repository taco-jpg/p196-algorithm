function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}



function verifyNextGrowingIndependent(z) {
  const checks=[];
  function ck(name,condition,detail=null){if(!condition)throw new Error(name+(detail?": "+JSON.stringify(detail):""));checks.push({name,pass:true,detail});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const rec=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  const pin=(s,h)=>gitBlob(s)===h;
  function identity(s,r){const p=rec(s);return p.bytes===r.bytes&&p.computed_git_blob===(r.git_blob||r.computed_git_blob)&&p.sha256===r.sha256;}
  function imports(s){return [...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);}
  function header(s,name){const match=new RegExp("^theorem "+name+"(?=[\\s(])","m").exec(s);const p=match?match.index:-1;if(p<0)throw Error("declaration absent "+name);const q=s.indexOf(" := by",p);if(q<0)throw Error("proof boundary absent");return s.slice(p,q);}
  function parts(h){const first=h.indexOf("\n");let stack=[],groups=[],start=-1,colon=-1;
    for(let i=first+1;i<h.length;i++){const c=h[i];if("({[".includes(c)){if(stack.length===0)start=i;stack.push(c);}
      else if(")}]".includes(c)){const left=stack.pop();if("({["[")}]".indexOf(c)]!==left)throw Error("header delimiter mismatch");if(stack.length===0)groups.push(h.slice(start+1,i));}
      else if(c===":"&&stack.length===0){colon=i;break;}}
    if(colon<0)throw Error("result colon absent");
    return {callers:h.slice(first,colon),result:h.slice(colon+1).trim(),
      args:groups.flatMap(s=>s.slice(0,s.indexOf(":")).trim().split(/\s+/))};}
  function tuple(s,needle,last=false){const p=last?s.lastIndexOf(needle):s.indexOf(needle);if(p<0)throw Error("tuple marker absent");
    const start=s.indexOf("⟨",p),end=s.indexOf("⟩",start);return s.slice(start+1,end).split(",").map(x=>x.trim()).filter(Boolean);}
  function fragment(s,t,label){ck(label,count(s,t)===1);}
  function eraseComments(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
  ck("complete immutable author-input body",pin(z.author_input_raw,"1cc667e9e06ece11451de3bff387b65fc8ad5b0f"));
  ck("complete immutable author-index body",pin(z.author_index_raw,"18f692a1701b485144fce271fd6462ee075112f9"));
  ck("author executable pin",pin(z.author_verifier_raw,"0aa79666ec7047f4b955c5f362bc6d756941bac4"));
  ck("author checks pin",pin(z.author_checks_raw,"4f59837286b8015a50c66ac0e4fdc74120f8a884"));
  const x=JSON.parse(z.author_input_raw), idx=JSON.parse(z.author_index_raw), saved=JSON.parse(z.author_checks_raw);
  ck("observed author203 exact output",z.observed_author_output_equals_saved===true&&eq(z.observed_author_output,saved)&&saved.summary.checks===203);
  ck("source-only boundary",eq(z.boundary,{compiler_executed:false,native_run:null,provider_acquisitions:0,ref_actions:0,new_scalar_census:0}));
  const expectedFiles={
    "ZeroGapSource35NextGrowingOutput.lean.txt":"8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
    "ZeroGapActualSource35NextGrowingOutput.lean.txt":"22264a3314a5dc9af5a1a1e6137de5bf03ea936d",
    "ImportedGenericAudit.lean.txt":"2ce01c9ff7499374183ae5cd266045108efd01ef",
    "ImportedActualAudit.lean.txt":"3ae30c13466874cec9561ea5b670835c3e824ac6",
    "PublicAPI.json":"ff0aae612b64bedd5fb32d464d286c50ee2cb575",
    "FullPublicTypes.json":"f4e7d1393df877b41e8ac1949020ad9b6a978237",
    "SourceClosure.json":"6c390faf426963bd41413891c7e6a324cf3803b5",
    "Notes.md":"3d22ebdeda0ffdfbcea9e706318156d7882e2be1"
  };
  ck("exact eight-file domain",eq(Object.keys(x.files).sort(),Object.keys(expectedFiles).sort()));
  for(const [f,p] of Object.entries(expectedFiles))ck("whole selected file "+f,pin(x.files[f],p)&&identity(x.files[f],x.identities[f]),rec(x.files[f]));
  const g=x.files["ZeroGapSource35NextGrowingOutput.lean.txt"],a=x.files["ZeroGapActualSource35NextGrowingOutput.lean.txt"];
  const api=JSON.parse(x.files["PublicAPI.json"]),types=JSON.parse(x.files["FullPublicTypes.json"]),cl=JSON.parse(x.files["SourceClosure.json"]);
  ck("selected two-module full11/13 scope",idx.scope.modules===2&&idx.scope.endpoints===2&&eq(idx.scope.full_arities,[11,13])&&idx.scope.explicit_arguments===24&&idx.scope.full_audits===2);
  ck("API/type endpoint counts",api.endpoints.length===2&&types.endpoints.length===2);
  const namedSources={generic:g,actual:a},auditBodies={generic:x.files["ImportedGenericAudit.lean.txt"],actual:x.files["ImportedActualAudit.lean.txt"]};
  for(let n=0;n<2;n++){
    const e=api.endpoints[n],t=types.endpoints[n],s=namedSources[e.role],audit=auditBodies[e.role],h=header(s,e.theorem_name),q=parts(h);
    ck("literal public source boundary "+e.role,h===e.full_header&&count(s,h+e.header_delimiter)===1&&e.header_delimiter===" := by");
    ck("full literal result "+e.role,q.result===e.full_result);
    ck("derived caller order "+e.role,eq(q.args,e.argument_order)&&q.args.length===e.arity&&e.arity===[11,13][n],q.args);
    ck("full imported example "+e.role,e.full_example_header==="example"+h.slice(("theorem "+e.theorem_name).length)&&count(audit,e.full_example_header+" := by")===1);
    ck("imported argument application "+e.role,audit.includes(e.argument_order.join(" "))&&imports(audit).includes(e.module)&&audit.includes(e.theorem_name));
    ck("type metadata correspondence "+e.role,t.endpoint===e.endpoint&&t.full_header===h&&t.full_example_header===e.full_example_header&&t.full_result===q.result&&eq(t.argument_order,q.args)&&t.arity===q.args.length&&t.header_delimiter===e.header_delimiter);
    ck("source and audit identities "+e.role,identity(s,e.source)&&identity(audit,e.audit)&&t.source_git_blob===gitBlob(s));
    ck("namespace and public axiom command "+e.role,s.includes("namespace "+e.module+"\n")&&s.includes("\nend "+e.module)&&s.includes("#print axioms "+e.theorem_name)&&audit.includes("#print axioms "));
    ck("no unproved declaration or execution escape "+e.role,!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b/.test(eraseComments(s))&&!/^\s*axiom\s/m.test(eraseComments(s)));
  }
  ck("generic Foundation-only import",eq(imports(g),["P196.Foundations.LychrelDigitSums"]));
  ck("actual two genuine imports",eq(imports(a),[
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"]));
  ck("complete source domain equals closure",Object.keys(x.sources).length===22&&cl.module_count===22&&cl.rows.length===22&&eq(Object.keys(x.sources).sort(),cl.ordered.slice().sort())&&new Set(cl.ordered).size===22);
  const rowBy=Object.fromEntries(cl.rows.map(r=>[r.module,r])),position=Object.fromEntries(cl.ordered.map((m,i)=>[m,i]));
  for(const r of cl.rows){const s=x.sources[r.module];
    ck("dependency source identity "+r.module,identity(s,r)&&r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean",rec(s));
    ck("dependency import boundary "+r.module,eq(imports(s),r.imports)&&r.imports.every(m=>m==="Std"||position[m]<position[r.module]));
  }
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of imports(x.sources[m]))if(d!=="Std")visit(d);}
  for(const m of cl.roots)visit(m);
  ck("exact reachable twenty-two-node graph",seen.size===22&&[...seen].every(m=>Object.hasOwn(x.sources,m)));
  ck("selected Foundation",rowBy["P196.Foundations.LychrelDigitSums"].computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("selected corrected forward supplier",rowBy["P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"].computed_git_blob==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769");
  ck("selected corrected18 supplier",rowBy["P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"].computed_git_blob==="c76a1c50ce7429a4db18aac48aa4a74e439d9063");
  ck("selected unchanged combined parent",pin(x.parent_source,"2c399ec02dad05f5b9f517e1357cb39e7523aa12")&&x.sources[api.same_parent.module]===x.parent_source&&api.same_parent.reviewed_index==="42c16202ff96ce81631d55dc4bd92cd8e4aae162");
  ck("full support-definition count and type metadata",Object.keys(api.full_support_definitions).length===5&&eq(api.full_support_definitions,types.full_support_definitions));
  for(const [name,d] of Object.entries(api.full_support_definitions)){
    ck("complete support definition "+name,d.full_definition.startsWith("def "+name)&&d.full_definition.length>100&&count(x.sources[d.module],d.full_definition)===1&&pin(x.sources[d.module],d.source_git_blob));
  }
  ck("complete inverse raw identity",pin(x.inverse_raw,"b4ab141a7a4964ffb5fb53105c73a5a4b8533d62")&&eq(JSON.parse(x.inverse_raw),x.inverse));
  const inv=x.inverse;ck("inverse complete eight pairs",inv.pairs.length===8&&eq(inv.pairs.map(p=>p.filename).sort(),Object.keys(expectedFiles).sort()));
  for(const p of inv.pairs){
    ck("whole reversible pair "+p.filename,p.after===x.files[p.filename]&&identity(p.before,p.before_identity)&&identity(p.after,p.after_identity)&&p.unchanged===(p.before===p.after));
  }
  ck("two unchanged Root files and five creations",inv.pairs.filter(p=>p.unchanged).length===2&&inv.pairs.filter(p=>p.before==="").length===5&&inv.pairs.filter(p=>!p.unchanged&&p.before!=="").map(p=>p.filename).join()==="Notes.md");
  let stageCount=0;
  for(const d of inv.derivations){let s=d.before;
    for(const st of d.stages){if(s.slice(st.offset,st.offset+st.from.length)!==st.from)throw Error("forward stage "+d.name);s=s.slice(0,st.offset)+st.to+s.slice(st.offset+st.from.length);stageCount++;}
    ck("complete forward derivation "+d.name,s===d.after);
    for(const st of d.stages.slice().reverse()){if(s.slice(st.offset,st.offset+st.to.length)!==st.to)throw Error("inverse stage "+d.name);s=s.slice(0,st.offset)+st.from+s.slice(st.offset+st.to.length);}
    ck("complete inverse derivation "+d.name,s===d.before);
  }
  ck("six exact header and tuple stages",stageCount===6);
  for(const c of inv.exact_correspondences){const donor=cl.rows.find(r=>r.computed_git_blob===c.donor_pin);
    ck("literal copied block "+c.name,!!donor&&c.before===c.after&&count(x.sources[donor.module],c.before)===1&&count(a,c.after)===1,{bytes:utf8(c.after).length,computed_git_blob:gitBlob(c.after),donor:c.donor_pin});
  }
  ck("two copy-only correspondences",inv.exact_correspondences.length===2&&!a.includes(".forward_nine_ports")&&a.includes("private theorem forward_nine_ports"));
  const ap=parts(api.endpoints[1].full_header),ph=header(x.parent_source,"actual196_source35_first_departure_combined_bounds"),pp=parts(ph);
  ck("same exact thirteen caller expressions",ap.callers===pp.callers&&eq(ap.args,pp.args)&&ap.args.length===13);
  ck("entire parent result followed by successor",ap.result.startsWith(pp.result+" ∧\n")&&ap.result.slice(pp.result.length).startsWith(" ∧\n        (∃ x : Nat → Nat,"));
  const pt=tuple(x.parent_source,"  exact ⟨",true),at=tuple(a,"  exact ⟨",true);
  const proof=a.slice(a.indexOf(api.endpoints[1].full_header)+api.endpoints[1].full_header.length);
  const ot=tuple(proof,"  obtain ⟨");
  ck("same 78 parent constructor bindings obtained",pt.length===78&&eq(pt,ot));
  ck("same 78 parent constructor bindings returned",at.length===79&&eq(at.slice(0,78),pt)&&at[78]==="hNextGrowing");
  ck("11 original witnesses and67 facts retained",eq(["p","e","f","q","v","V","a","b","c","h","i"],pt.filter(t=>["p","e","f","q","v","V","a","b","c","h","i"].includes(t)))&&idx.scope.old_outer_witnesses===11&&idx.scope.old_facts===67&&idx.scope.new_facts===68);
  ck("parent applied to exact supplied arguments",proof.includes(".actual196_source35_first_departure_combined_bounds\n      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  const foundation=x.sources["P196.Foundations.LychrelDigitSums"];
  const laws={
    canonical_next_overflow:"Canonical (Lychrel196.step n) (extended (columnSum d L) L) (L + 1)",
    canonical_next_no_overflow:"Canonical (Lychrel196.step n) (output (columnSum d L)) L",
    folded_delay_update:"extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
    folded_emission_overflow:"nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
    outer_large_overflow:"(ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1"
  };
  for(const [name,result] of Object.entries(laws))ck("exact imported law "+name,header(foundation,name).includes(result));
  fragment(g,"have hReflect : W-1-(i-1) = W-i := by omega","generic finite reflected index");
  fragment(g,"rw [hNext, hReflect, hPrevious, hHigh] at hDelay","generic actual delay inputs");
  fragment(g,"rw [hLow, hDelayZero] at hEmission","generic actual low port");
  fragment(a,"have hRZero : columnSum r W 0 = 10 := by omega","derived SAME r outer value");
  fragment(a,"NormalizationBridge.outer_large_overflow (columnSum r W) W hrAdm (by omega)","derived growing clock uses actual r");
  fragment(a,"have hRLow2Bound := carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)","actual low2 bound available");
  fragment(a,"change carry (columnSum r W) 3 =\n    (15 + carry (columnSum r W) 2) / 10 at hRLow3Cell","low3 recurrence normalized");
  fragment(a,"have hRNines : ∀ j, 3 ≤ j → j < i → columnSum r W j = 9 := by","complete prior r-nine corridor");
  ck("finite r-nine transport has both true endpoints",a.includes("forward_nine_ports (columnSum d W) (columnSum r W) W j")&&a.includes("forward_nine_ports (columnSum d W) (columnSum r W) W (j+1)")&&a.includes("hCurrent.2.1, hReflect, hNext.2.1] at hEmit"));
  fragment(a,"have hRLowRun : ∀ n, 3+n ≤ i → carry (columnSum r W) (3+n) = 1 := by","finite actual low carry induction");
  fragment(a,"rw [hRNines (3+n) (by omega) (by omega), hPreviousLow] at hCell","physical nine recurrence in induction");
  fragment(a,"have hRPrevious : columnSum r W (i-1) = 9 :=\n    hRNines (i-1) (by omega) (by omega)","previous r-nine derives from i>=5");
  fragment(a,"⟨hDLowI, hDHighI, hRHighI, hDepartureCases, hFourteen, hEighteen⟩","physical high-r port retained from parent");
  fragment(a,"let x : Nat → Nat := extended (columnSum r W) W","SAME actual successor digits defined");
  fragment(a,"canonical_next_overflow (orbit 196 (k+1)) r W hr hrG","canonical successor from supplied row");
  fragment(a,"have hTimeNext : step (orbit 196 (k+1)) = orbit 196 (k+2) := rfl","correct next actual time");
  fragment(a,"have hRWidth : nextWidth (columnSum r W) W = W+1 := by","exact growing successor width");
  fragment(a,"have hrx : ∀ s, s < W+1 →\n      nextColumns (columnSum r W) W s = columnSum x (W+1) s := by","entire finite r-to-x join");
  fragment(a,"simp only [nextColumns, hrG, Nat.one_ne_zero, if_false, x]","join uses defining nextColumns branch");
  ck("no arbitrary canonical replacement",!proof.includes("canonical_exists")&&!proof.includes("Classical.choose"));
  fragment(a,"have hDeltaBound := carry_bounded (columnSum d W) W hdAdm.2.2.1\n    (W-(i+1)) (Nat.sub_le W (i+1))","physical free delta bound");
  fragment(a,"hRPrevious hRLow hRHighI hRanges.2.2","generic applied with SAME actual ports");
  fragment(a,"rw [hrx i (by omega)] at hNext","generic output transported to canonical x");
  fragment(a,"have hMixed : columnSum r W i + 20 =\n        2 * columnSum d W i + carry (columnSum d W) (W-(i+1)) := by omega","correlated mixed relation retains actual delta");
  ck("new conclusion18 guard remains explicit",ap.result.includes("(columnSum v V i = 18 →\n")&&a.includes("intro hVi18")&&a.includes("hEighteen hVi18"));
  for(const [d,off] of [[15,1],[16,3],[17,5]])ck("canonical correlated target"+d,ap.result.includes("columnSum d W i = "+d+" ∧\n")&&ap.result.includes("columnSum x (W+1) i = "+off+"+carry (columnSum d W) (W-(i+1))"));
  ck("all appended components constructed from actual proofs",a.includes("exact ⟨x, hx, hxAdm, hrG, hRWidth, hrx, hRZero,\n      hRLow, hRHighI, hRPrevious, hRNines, hDeltaBound, hNextBounds⟩"));
  // Exact interval endpoints and affine identities, with no orbit or scalar census.
  const floor=(n,d)=>n/d;
  ck("delayed9 with reflected1 emits0",(9n+1n)%10n===0n);
  ck("generic interval has one decimal quotient",floor(10n+1n,10n)===1n&&floor(15n+1n,10n)===1n&&10n-9n===1n&&15n-9n===6n);
  ck("d-head low carries",floor(5n,10n)===0n&&floor(2n,10n)===0n&&floor(7n,10n)===0n);
  ck("derived d high2 and high1",floor(7n+1n,10n)===0n&&floor(2n+0n,10n)===0n);
  ck("outer r column equation",2n*5n+0n+0n-10n*(0n+0n)===10n);
  ck("r low3 interval1",floor(15n+0n,10n)===1n&&floor(15n+1n,10n)===1n);
  ck("nine low and high propagation",floor(9n+0n,10n)===0n&&floor(9n+1n,10n)===1n&&18n+0n+1n-10n*(0n+1n)===9n);
  const R=[8n,4n,2n,1n],D=[14n,2n,1n,0n],delta=[0n,0n,0n,1n];
  ck("affine r+20 equals2d+delta",R.map((c,i)=>c+(i===0?20n:0n)-2n*D[i]-delta[i]).every(c=>c===0n));
  ck("x+29 equals2d+delta",R.map((c,i)=>c-(i===0?9n:0n)+(i===0?29n:0n)-2n*D[i]-delta[i]).every(c=>c===0n));
  ck("three exact offsets and free delta range",eq([2*15-29,2*16-29,2*17-29],[1,3,5])&&1+0===1&&5+1===6);
  ck("historical Root comment explicitly qualified",x.files["Notes.md"].includes("The historical generic comment refers to the earlier unfinished attachment")&&g.includes("actual Source35 port supplier is unfinished"));
  ck("new source scope remains uncompiled",api.native===null&&idx.runtime.native===null&&idx.runtime.activation_base===null&&idx.runtime.provider_intakes===0&&idx.runtime.ref_writes===0);
  return {schema:"p196-next-growing-independent-source-peer-checks-v1",status:"PASS_SOURCE_REVIEW_NATIVE_PENDING",checks,
    summary:{independent_checks:checks.length,author_checks:203,source_modules:2,full_arities:[11,13],explicit_arguments:24,closure_modules:22,whole_file_pairs:8,component_stages:stageCount,exact_donor_copies:2,parent_components:78,current_components:79,parent_facts:67,current_facts:68,caller_arguments_unchanged:13,original_outer_witnesses:11,new_canonical_successor:1,proof_source_corrections:0},
    qualification:"Independent complete reading of the new generic and actual proof sources with literal interfaces, donor blocks, dependency graph, reversible records and analytic algebra checks. No Lean, Python, native proof execution, provider acquisition, scalar census or ref action; the proof sources remain uncompiled."};
}
