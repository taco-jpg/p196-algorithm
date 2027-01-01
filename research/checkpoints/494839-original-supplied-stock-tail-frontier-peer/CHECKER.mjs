/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

function reviewSuppliedStockAndTail(I) {
 const rows=[],C=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>canonical(a)===canonical(b),clean=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),raw=p=>I.texts[p.git_blob],J=p=>JSON.parse(raw(p)),at=(o,p)=>p.reduce((x,k)=>x?.[k],o),imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),norm=s=>s.replace(/\s+/g," ").trim();
 const checkPin=(name,s,p)=>C(name,typeof s==="string"&&same(textPin(s),clean(p)));
 for(const [role,p]of Object.entries(I.refs))checkPin("input."+role,raw(p),p);
 const h=J(I.refs.helper_API),t=J(I.refs.tail_API),hs=raw(I.refs.helper_source),hd=raw(I.refs.helper_driver),ts=raw(I.refs.tail_source),td=raw(I.refs.tail_driver),hc=J(I.refs.helper_contracts),tc=J(I.refs.tail_contracts),hl=J(I.refs.helper_closure),tl=J(I.refs.tail_closure),hi=J(I.refs.helper_inverse),ti=J(I.refs.tail_inverse),hp=J(I.refs.helper_donor_API),tp=J(I.refs.tail_donor_API),pool=J(I.refs.actual77),ad=J(I.refs.actual37_adoption),ctx=J(I.refs.context980);
 const hm=J(I.refs.helper_MAP),ha=J(I.refs.helper_APPEND),tm=J(I.refs.tail_MAP),ta=J(I.refs.tail_APPEND),hSup=J(I.refs.helper_suppliers).rows;
 function headerType(header,name,forallMode){
  const z=header.replace(new RegExp("^(?:private\\s+)?theorem\\s+"+name+"\\s*"),"");if(!forallMode)return z.trim();
  let depth=0,pos=-1;for(let i=0;i<z.length;i++){const c=z[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){pos=i;break;}}
  if(pos<0)throw Error("missing outer type colon "+name);return "∀ "+z.slice(0,pos).trim()+",\n"+z.slice(pos+1).trim();
 }
 for(const [label,a,s,d,expected]of [["helper",h,hs,hd,{decls:4,public:2,private:2}],["tail",t,ts,td,{decls:8,public:3,private:5}]]){
  C(label+".source",same(a.subject.source,I.refs[label+"_source"])&&a.whole_source_utf8===s);C(label+".driver",same(a.subject.driver,I.refs[label+"_driver"]));
  C(label+".whole_driver",a.complete_public_type_driver.whole_utf8===d);
  C(label+".source_imports",label==="helper"?same(a.direct_imports,imports(s)):same(a.direct_imports.map(x=>x.module).sort(),imports(s).sort()));C(label+".driver_imports",same(imports(d),[a.subject.module]));
  C(label+".declaration_count",a.own_declarations.length===expected.decls&&[...s.matchAll(/^(?:private\s+)?theorem\s+/gm)].length===expected.decls);
  C(label+".public_count",a.public_types.length===expected.public&&[...d.matchAll(/^example\b/gm)].length===expected.public);
  C(label+".private_count",a.own_declarations.filter(x=>x.visibility==="private").length===expected.private);
  const publicDecls=a.own_declarations.filter(x=>x.visibility==="public");
  C(label+".source_audits",same(audits(s),publicDecls.map(x=>x.name)));C(label+".driver_audits",same(audits(d),a.ordered_audits));C(label+".public_order",same(a.public_type_order,publicDecls.map(x=>x.qualified_name)));
  for(const [i,x]of a.own_declarations.entries()){
   C(label+".decl."+i+".owner",same(x.source,a.subject.source));C(label+".decl."+i+".extent",s.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);C(label+".decl."+i+".header_extent",s.slice(x.source_header_start_utf16,x.source_header_end_utf16)===x.full_header);
   C(label+".decl."+i+".name",x.qualified_name===a.subject.namespace+"."+x.name);C(label+".decl."+i+".kind",x.kind==="theorem");C(label+".decl."+i+".header_prefix",x.full_declaration.startsWith(x.full_header+" := by"));
   checkPin(label+".decl."+i+".hash",x.full_declaration,x.declaration_identity);checkPin(label+".decl."+i+".header_hash",x.full_header,x.header_identity);
   C(label+".decl."+i+".no_actuality",!/\b(?:ActualProfile|GreatestActual|hLow|hc)\b/.test(x.full_header));
  }
  for(const [i,x]of a.public_types.entries()){
   const decl=publicDecls[i];C(label+".type."+i+".name",x.name===decl.name&&x.qualified_name===decl.qualified_name);C(label+".type."+i+".owners",same(x.source,a.subject.source)&&same(x.driver,a.subject.driver));
   if(label==="helper"){
    const ex=d.slice(x.driver_start_utf16,x.driver_end_utf16),expectedType=headerType(decl.full_header,decl.name,true);
    C(label+".type."+i+".source_header",x.source_header_start_utf16===decl.source_header_start_utf16&&x.source_header_end_utf16===decl.source_header_end_utf16&&x.full_header===decl.full_header);
    C(label+".type."+i+".full_type",norm(x.full_type)===norm(expectedType));C(label+".type."+i+".whole_example",ex===x.imported_example);checkPin(label+".type."+i+".example_hash",ex,x.imported_example_identity);
    const eType=ex.slice(ex.indexOf(":")+1,ex.lastIndexOf(" :=")).trim();C(label+".type."+i+".example_full_type",eType.startsWith("(")&&eType.endsWith(")")&&norm(eType.slice(1,-1))===norm(expectedType));
    C(label+".type."+i+".application",ex.slice(ex.lastIndexOf(" :=")+3).trim()==="@"+decl.qualified_name);
   }else{
    const ex=d.slice(x.driver_example_start_utf16,x.driver_example_end_utf16),expectedType=headerType(decl.full_header,decl.name,false);
    C(label+".type."+i+".source_extent",x.source_start_utf16===decl.source_start_utf16&&x.source_end_utf16===decl.source_end_utf16);
    C(label+".type."+i+".full_header",x.complete_source_header===decl.full_header&&x.complete_source_type===decl.full_header);
    C(label+".type."+i+".whole_example",ex===x.complete_imported_example);checkPin(label+".type."+i+".example_hash",ex,x.imported_example_identity);
    C(label+".type."+i+".example_type",ex.slice(0,ex.lastIndexOf(" :=")).replace(/^example\s*/,"").trim()===expectedType);
    const args=i===0?"q L threshold ha c p hp hReturn n t hWindow":"q L threshold ha c p hp hReturn hNonnegative n hStart";
    C(label+".type."+i+".application",ex.slice(ex.lastIndexOf(" :=")+3).trim()===decl.qualified_name+" "+args);
   }
  }
  const sourceOpen=s.slice(s.indexOf("open "),s.indexOf("set_option autoImplicit")).trim(),driverOpen=d.slice(d.indexOf("open "),d.indexOf("set_option autoImplicit")).trim();
  C(label+".lexical_opens",sourceOpen===driverOpen);
  for(const [nm,z]of [["source",s],["driver",d]]){
   C(label+"."+nm+".autoImplicit",z.includes("set_option autoImplicit false"));C(label+"."+nm+".async",z.includes("set_option Elab.async false"));
   C(label+"."+nm+".no_bypass",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(z.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ")));
  }
 }
 C("helper.declaration_doc",same(J(h.complete_declarations.document),h.own_declarations));
 const htypes=J(h.complete_public_type_driver.full_type_packet);C("helper.type_doc",same(htypes.public_types,h.public_types));C("helper.type_doc_audits",same(htypes.ordered_audits,h.ordered_audits));
 C("tail.declaration_doc",same(J(t.declaration_document).declarations,t.own_declarations));C("tail.type_doc",same(J(t.public_type_document).types,t.public_types));

 C("helper.inverse_source",hi.source.before===""&&hi.source.after===hs);checkPin("helper.inverse_source_before",hi.source.before,hi.source.before_identity);checkPin("helper.inverse_source_after",hi.source.after,hi.source.after_identity);
 C("helper.inverse_driver",hi.driver.before===""&&hi.driver.after===hd);checkPin("helper.inverse_driver_before",hi.driver.before,hi.driver.before_identity);checkPin("helper.inverse_driver_after",hi.driver.after,hi.driver.after_identity);
 C("helper.inverse_donor",same(hi.donor.source,I.refs.helper_donor_source)&&same(hi.donor.API,I.refs.helper_donor_API));
 C("helper.private_two",hi.literal_private_adapters.length===2);
 for(const [i,x]of hi.literal_private_adapters.entries()){
  C("helper.private."+i+".donor_extent",raw(I.refs.helper_donor_source).slice(x.donor_source_start_utf16,x.donor_source_end_utf16)===x.full_declaration);
  C("helper.private."+i+".current_extent",hs.slice(x.new_source_start_utf16,x.new_source_end_utf16)===x.full_declaration);
  checkPin("helper.private."+i+".hash",x.full_declaration,x.identity);
 }
 const oldStep=hp.own_declarations.find(x=>x.name==="actual_rank_preserving_stock_step"),newStep=h.own_declarations.find(x=>x.name==="supplied_rank_preserving_stock_step");
 C("helper.public.old_exact",hi.public_step.before===oldStep.full_declaration);C("helper.public.new_exact",hi.public_step.after===newStep.full_declaration);checkPin("helper.public.old_hash",hi.public_step.before,hi.public_step.before_identity);checkPin("helper.public.new_hash",hi.public_step.after,hi.public_step.after_identity);
 let step=hi.public_step.before;
 for(const [i,x]of hi.public_step.sequential_replacements.entries()){C("helper.public.delta."+i,step.slice(x.start_utf16,x.start_utf16+x.before.length)===x.before);step=step.slice(0,x.start_utf16)+x.after+step.slice(x.start_utf16+x.before.length);}
 C("helper.public.forward",step===hi.public_step.after);
 for(const x of [...hi.public_step.sequential_replacements].reverse())step=step.slice(0,x.start_utf16)+x.before+step.slice(x.start_utf16+x.after.length);
 C("helper.public.reverse",step===hi.public_step.before);C("helper.public.delta_three",hi.public_step.sequential_replacements.length===3);
 C("helper.reconstruction.record",same(hi.new_unconditional_reconstruction,h.own_declarations.find(x=>x.name==="profileSuccessor_markedPattern")));
 for(const [i,p]of [
  "change markedPattern (ms.map Prod.fst)\n    (fun i => (ms.getD i.val (0,none)).2)=ms",
  "apply List.ext_getElem","simp only [markedPattern,List.length_ofFn,List.length_map]",
  "change ((ms.map Prod.fst)[i]'hMap,(ms.getD i (0,none)).2)=ms[i]'hRight",
  "rw [List.getElem_map,getD_at ms i (0,none) hRight]",
  "profileSuccessor_markedPattern c",
  "(realizes_fits q L threshold c 3 n hReal)",
  "(realizes_center q L threshold c 3 n hReal) hRank"
 ].entries())C("helper.body."+i,hs.includes(p));
 C("tail.inverse.parent",same(ti.parent,I.refs.tail_donor_source));C("tail.inverse.current",same(ti.current,I.refs.tail_source));C("tail.inverse.parent_text",ti.whole_parent_utf8===raw(I.refs.tail_donor_source));C("tail.inverse.current_text",ti.whole_current_utf8===ts);
 checkPin("tail.inverse.parent_hash",ti.whole_parent_utf8,ti.parent);checkPin("tail.inverse.current_hash",ti.whole_current_utf8,ti.current);
 C("tail.private_five",t.private_copy_credit.length===5&&ti.reused_private_adapters.length===5);
 for(const [i,x]of t.private_copy_credit.entries()){
  const p=at(tp,x.parent_path),c=at(t,x.own_path);
  C("tail.private."+i+".identities",same(x.parent_source,I.refs.tail_donor_source)&&same(x.parent_API,I.refs.tail_donor_API));
  C("tail.private."+i+".literal",p.full_declaration===c.full_declaration&&c.visibility==="private");
  C("tail.private."+i+".credit",x.literal_full_declaration===true&&x.new_mathematical_credit===false);
  C("tail.private."+i+".parent_source_slice",raw(I.refs.tail_donor_source).slice(p.source_start_utf16,p.source_end_utf16)===p.full_declaration);
 }
 const oldNames=["actual_supplied_window_stock_phases","actual_supplied_period_restores_reserve","actual_supplied_nondepleting_tail"],newNames=["supplied_window_stock_phases","supplied_period_restores_reserve","supplied_nondepleting_tail"];
 const allowed=[[" (hc : ActualProfile q L threshold c)",""],["  have hForward := actual_profile_forward_rank q L threshold ha c hc\n",""],["actual_rank_preserving_stock_step","supplied_rank_preserving_stock_step"],[" (hForward r).1",""],["c hc p hp hReturn","c p hp hReturn"],...oldNames.map((n,i)=>[n,newNames[i]])];
 for(let i=0;i<3;i++){let old=tp.own_declarations.find(x=>x.name===oldNames[i]).full_declaration;for(const [a,b]of allowed)old=old.split(a).join(b);C("tail.public."+i+".only_allowed_delta",old===t.own_declarations.find(x=>x.name===newNames[i]).full_declaration);}
 for(const [i,p]of [
  "profile_cycle_phase c p hReturn 0 (j+1)","Nat.mul_le_mul_right (j+1) hp",
  "periodic_phase_rank c (p*(j+1)) j hReturn' hBound",
  "supplied_rank_preserving_stock_step q L threshold ha\n      (iterate profileSuccessor r c) hRanks (n+r)\n      (hWindow r (by omega))",
  "rw [cycle_prefix_formula c p hReturn s k i] at hEnd",
  "rw [Nat.mul_one,Nat.zero_add,Int.one_mul] at hOnce",
  "unfold actualStock at hOnce\n      rw [hReturn] at hOnce",
  "c p hp hReturn hNonnegative (n+p*k) ih",
  "let k := j/p\n    let s := j%p","have hDecomp : s+p*k=j := Nat.mod_add_div j p",
  "n (s+p*k) (fun j _ => hTail j) s k (Nat.le_refl (s+p*k))"
 ].entries())C("tail.body."+i,ts.includes(p));
 C("bridge.contract_owner",same(tc.pending_helper,I.refs.helper_source));
 const bridge=tc.contracts.find(x=>x.name==="supplied_rank_preserving_stock_step");
 C("bridge.complete_header",bridge.full_header===newStep.full_header);C("bridge.complete_body",bridge.full_declaration===newStep.full_declaration);C("bridge.pending",bridge.qualification==="SOURCE_ONLY_NOT_COMPILED");
 C("bridge.step_conclusions",newStep.full_header.includes("centerWord (rows q L (n+1))")&&newStep.full_header.includes("Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)")&&newStep.full_header.includes("∀ i : Nat,"));
 C("bridge.rank_assumption_explicit",newStep.full_header.includes("hRanks : candidateRank (profileSuccessor c)=candidateRank c"));
 C("bridge.tail_rank_discharged",t.public_types.every(x=>!/\bhRanks\b/.test(x.complete_source_header)));
 C("bridge.all_three_no_actuality",t.public_types.every(x=>!/\b(?:ActualProfile|GreatestActual|hLow|hc)\b/.test(x.complete_source_header)));
 for(const [i,x]of t.public_types.entries()){
  C("tail.premises."+i+".admissible",x.complete_source_header.includes("(ha : FoldedDecimal.Admissible L q)"));
  C("tail.premises."+i+".positive_return",x.complete_source_header.includes("(hp : 0<p) (hReturn : iterate profileSuccessor p c=c)"));
  if(i>0){C("tail.premises."+i+".signs",x.complete_source_header.includes("(hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)"));C("tail.premises."+i+".same_start",x.complete_source_header.includes("(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)"));}
 }

 C("helper.contract_locator",same(h.direct_defining_contracts.document,I.refs.helper_contracts)&&same(h.direct_defining_contracts.path,["contracts"])&&h.direct_defining_contracts.count===34);
 C("tail.contract_locator",same(t.direct_defining_contracts.document,I.refs.tail_contracts)&&same(t.direct_defining_contracts.path,["contracts"])&&t.direct_defining_contracts.count===34);
 C("helper.suppliers_doc",same(h.whole_suppliers,I.refs.helper_suppliers));C("helper.suppliers_count",hSup.length===17);C("tail.suppliers_count",tc.whole_supplier_sources.length===17);
 const pmap=new Map(pool.providers.map(x=>[x.module,x]));
 for(const [label,contracts]of [["helper",hc.contracts],["tail",tc.contracts]]){
  C(label+".contract_count34",contracts.length===34);
  for(const [i,x]of contracts.entries()){
   const full=raw(x.source);
   C(label+".contract."+i+".whole_available",typeof full==="string");
   C(label+".contract."+i+".slice",typeof full==="string"&&full.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
   C(label+".contract."+i+".header_prefix",x.full_declaration.startsWith(x.full_header));
   checkPin(label+".contract."+i+".hash",x.full_declaration,x.declaration_identity);checkPin(label+".contract."+i+".header_hash",x.full_header,x.header_identity);
   const prefix=full.slice(0,x.source_start_utf16),ns=[...prefix.matchAll(/^namespace\s+(\S+)/gm)];const namespace=x.namespace??(ns.length===1&&!/^end\b/m.test(prefix)?ns[0][1]:null);C(label+".contract."+i+".name",namespace!==null&&x.qualified_name===namespace+"."+x.name);
   if(x.module.startsWith("P196.")&&x.module!==h.subject.module){
    const p=pmap.get(x.module);C(label+".contract."+i+".actual_owner",p&&same(p.source,x.source));
    if(label==="helper"){const q=x.current_owner_qualification;C(label+".contract."+i+".locator",q&&same(q.document,I.refs.actual77)&&at(pool,q.path)?.module===x.module);C(label+".contract."+i+".scope",q?.scope_unchanged===true&&same(q.source,p.source)&&same(q.object,p.object));}
    else C(label+".contract."+i+".qualified",x.qualification==="CURRENT37_ADMITTED_ORIGINAL_PROVIDER");
   }else if(x.module===h.subject.module)C(label+".contract."+i+".pending_helper",same(x.source,I.refs.helper_source));
   else C(label+".contract."+i+".official_sdk",x.current_owner_status==="OFFICIAL_LEAN_4_19_SDK_PUBLIC_SOURCE_CONTRACT"&&x.official_source_url.startsWith("https://github.com/leanprover/lean4/blob/v4.19.0/src/"));
  }
 }
 C("helper.SDK_six",hc.contracts.filter(x=>!x.module.startsWith("P196.")).length===6);
 for(const [i,x]of hSup.entries()){
  checkPin("helper.supplier."+i,raw(x.source),x.source);
  C("helper.supplier."+i+".owner",x.module.startsWith("P196.")?same(pmap.get(x.module)?.source,x.source):x.status==="OFFICIAL_LEAN_4_19_SDK_PUBLIC_SOURCE_CONTRACT");
 }
 for(const [i,x]of tc.whole_supplier_sources.entries()){checkPin("tail.supplier."+i,raw(x.pin),x.pin);C("tail.supplier."+i+".actual_owner",same(pmap.get(x.module)?.source,x.pin));C("tail.supplier."+i+".whole_read",x.whole_read===true);}
 C("helper.closure_locator",same(h.complete_source_closure.document,I.refs.helper_closure)&&same(h.complete_source_closure.path,["rows"]));C("tail.closure_locator",same(t.complete_source_closure.document,I.refs.tail_closure));
 C("helper.closure_counts",same(hl.counts,{qualified_prior:70,new_source_only:1,total:71}));C("tail.closure_counts",tl.counts.modules===72&&tl.counts.qualified===70&&tl.counts.pending===2);
 for(const [label,mods,order,root,count]of [["helper",hl.rows,hl.module_order,h.subject.module,71],["tail",tl.modules,tl.topological_order,t.subject.module,72]]){
  const mm=new Map(mods.map(x=>[x.module,x])),top=new Map(order.map((x,i)=>[x,i]));C(label+".closure.unique",mods.length===count&&mm.size===count);C(label+".closure.order_unique",order.length===count&&top.size===count);
  let qualified=0;
  for(const [i,x]of mods.entries()){
   C(label+".closure."+i+".topology",top.has(x.module));
   if(x.object){
    qualified++;const p=pmap.get(x.module);
    C(label+".closure."+i+".pool",!!p);C(label+".closure."+i+".source",p&&same(p.source,x.source));C(label+".closure."+i+".object",p&&same(p.object,x.object));C(label+".closure."+i+".imports",p&&same(p.imports,x.imports));
    if(label==="helper"){C(label+".closure."+i+".locator",same(x.qualification.document,I.refs.actual77)&&at(pool,x.qualification.path)?.module===x.module);C(label+".closure."+i+".scope",x.qualification.scope_unchanged===true);}
    else C(label+".closure."+i+".whole_scope",same(x,p));
   }else{
    const own=x.module===h.subject.module?h:t;C(label+".closure."+i+".pending_source",same(x.source,own.subject.source));C(label+".closure."+i+".pending_imports",same(x.imports,imports(raw(own.subject.source))));C(label+".closure."+i+".pending_status",/SOURCE_ONLY/.test(x.status));
    if(label==="tail")C(label+".closure."+i+".pending_driver",same(x.driver,own.subject.driver));
   }
   for(const dep of x.imports.filter(n=>n.startsWith("P196."))){C(label+".closure."+i+".dep."+dep,mm.has(dep));C(label+".closure."+i+".order."+dep,top.get(dep)<top.get(x.module));}
  }
  C(label+".closure.qualified70",qualified===70);
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const x of mm.get(m).imports.filter(n=>n.startsWith("P196.")))visit(x);}visit(root);C(label+".closure.exact_cone",seen.size===count);
 }
 const hPrior=hl.rows.filter(x=>x.object).map(x=>x.module).sort(),tPrior=tl.modules.filter(x=>x.object).map(x=>x.module).sort();C("bridge.identical_70_priors",same(hPrior,tPrior));
 C("authority.helper_pool",same(h.current_owner_qualification.qualified_pool,I.refs.actual77));C("authority.helper_adoption",same(h.current_owner_qualification.original37_adoption,I.refs.actual37_adoption));C("authority.helper_context",same(h.current_owner_qualification.current980,I.refs.context980));
 C("authority.tail_pool",same(t.current_authority.actual77,I.refs.actual77));C("authority.tail_adoption",same(t.current_authority.adoption37,I.refs.actual37_adoption));C("authority.tail_context",same(t.current_authority.current980,I.refs.context980));
 C("authority.actual_result",ad.comparisons===4294&&Array.isArray(ad.findings)&&ad.findings.length===0&&ad.source_and_type_admissions.length===18);
 C("authority.pool77",pool.providers.length===77&&pool.counts.object_bytes===47937200);C("authority.context980",ctx.count===980&&ctx.excluded_source_ids.length===980&&new Set(ctx.excluded_source_ids).size===980);
 C("authority.helper_fresh",!ctx.excluded_source_ids.includes(h.subject.source.git_blob));C("authority.tail_fresh",!ctx.excluded_source_ids.includes(t.subject.source.git_blob));
 const files=[...hm.rows,...ha.rows,...tm.files,...ta.files];C("delivery.helper18",hm.rows.length+ha.rows.length===18);C("delivery.tail13",tm.files.length+ta.files.length===13);C("delivery.paths_unique",new Set(files.map(x=>x.path)).size===31);
 for(const [i,x]of files.entries()){checkPin("delivery."+i+".hash",raw(x.pin),x.pin);C("delivery."+i+".research_only",x.path.startsWith("research/checkpoints/494839-original-supplied-")&&!/ACTIVATE/.test(x.path));}

 const hx=J(I.refs.helper_INDEX),tx=J(I.refs.tail_INDEX);
 C("delivery.helper_index_subject",same(hx.subject,h.subject));C("delivery.helper_index_API",same(hx.API,I.refs.helper_API));C("delivery.helper_index_MAP",same(hx.MAP,I.refs.helper_MAP));
 C("delivery.tail_index_source",same(tx.source,I.refs.tail_source));C("delivery.tail_index_driver",same(tx.driver,I.refs.tail_driver));C("delivery.tail_index_API",same(tx.API,I.refs.tail_API));C("delivery.tail_index_MAP",same(tx.MAP,I.refs.tail_MAP));
 C("claim.helper_execution_zero",Object.values(h.execution).every(x=>x===0));C("claim.tail_execution_zero",Object.values(t.execution).every(x=>x===0));C("claim.tail_outside38",t.fixed38_selection==="OUTSIDE_FIXED_GUARD38");
 for(const [i,x]of t.direct_imports.entries()){
  const expected=x.module===h.subject.module?{source:h.subject.source,driver:h.subject.driver,object:null}:pmap.get(x.module);
  C("tail.direct_record."+i+".source",expected&&same(x.source,expected.source));C("tail.direct_record."+i+".driver",expected&&same(x.driver,expected.driver));C("tail.direct_record."+i+".object",expected&&same(x.object,expected.object));
 }
 C("helper.closure.authority",same(hl.qualified_pool,I.refs.actual77)&&same(hl.original37_adoption,I.refs.actual37_adoption)&&same(hl.current980,I.refs.context980));
 C("tail.closure.authority",same(tl.actual77,I.refs.actual77)&&same(tl.adoption37,I.refs.actual37_adoption)&&same(tl.current980,I.refs.context980));
 C("claim.helper_native_pending",h.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPES_SOURCE_ONLY_NATIVE_PENDING");C("claim.tail_native_pending",t.status==="SOURCE_AND_FULL_PUBLIC_TYPES_COMPLETE_NATIVE_PENDING");
 return {schema:"P196_SUPPLIED_STOCK_AND_PERIODIC_TAIL_FRONTIER_CHECKS_V1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,execution:{Lean:0,source:0,driver:0,provider:0,observer:0,native:0,original_endpoints:0,archives:0,ref_mutations:0}};
}

export { reviewSuppliedStockAndTail };
