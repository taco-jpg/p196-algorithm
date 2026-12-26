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


function verifyMirrorSevenCorrelatedPeer(I) {
  const checks=[];
  function check(id,ok,evidence){checks.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>t?s.split(t).length-1:0;
  const squash=s=>s.replace(/\s+/g," ").trim();
  const identity=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  function sameIdentity(s,r){return typeof s==="string" && eq(identity(s),{bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});}
  function declaration(s,name){const m=new RegExp("^(?:private\\s+)?(?:def|theorem)\\s+"+name+"\\b","m").exec(s);if(!m)return null;const tail=s.slice(m.index+m[0].length);const n=/\n(?:private\s+)?(?:def|theorem)\s|\n#print|\nend\s/.exec(tail);return s.slice(m.index,n?m.index+m[0].length+n.index:s.length).trimEnd();}
  function theoremHeader(s,name){const m=new RegExp("^theorem\\s+"+name+"\\b","m").exec(s);if(!m)return null;const e=s.indexOf(":= by",m.index);return e<0?null:s.slice(m.index,e).trimEnd();}
  function formals(h){let i=h.indexOf("\n"),out=[];while(i>=0&&i<h.length){while(/\s/.test(h[i]||""))i++;if(h[i]!=="("&&h[i]!=="{")break;const close=h[i]==="("?")":"}";let start=++i,depth=1;for(;i<h.length;i++){if(h[i]===h[start-1])depth++;if(h[i]===close&&!--depth)break;}const group=h.slice(start,i),colon=group.indexOf(":");if(colon<0)throw Error("untyped binder");out.push(...group.slice(0,colon).trim().split(/\s+/));i++;}return out;}
  function callerPrefix(h){let depth=0;for(let i=h.indexOf("\n");i<h.length;i++){if(h[i]==="("||h[i]==="{")depth++;if(h[i]===")"||h[i]==="}")depth--;if(h[i]===":"&&depth===0)return h.slice(h.indexOf("\n"),i+1);}throw Error("caller boundary");}
  function auditHeader(s){let i=s.indexOf("\nexample");i=i>=0?i+1:s.startsWith("example")?0:-1;const e=s.indexOf(":= by",i);return i>=0&&e>i?s.slice(i,e).trimEnd():null;}
  const projectImports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)).filter(n=>n.startsWith("P196."));
  function finalConstructor(s){const i=s.lastIndexOf("\n  exact ⟨");if(i<0)return null;return s.slice(i+10,s.indexOf("⟩",i)).split(",").map(x=>x.trim());}
  const X=JSON.parse(I.author_input_raw),Index=JSON.parse(I.author_index_raw);
  const F=X.files,Inv=JSON.parse(X.inverse_raw),A=JSON.parse(F["PublicAPI.json"]),T=JSON.parse(F["FullPublicTypes.json"]),C=JSON.parse(F["SourceClosure.json"]);
  const P="P196.Actual196NongrowthAdjacency.";
  const GN="ZeroGapMirrorSevenNextCorrelatedProfile",AN="ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile";
  const g=F[GN+".lean.txt"],a=F[AN+".lean.txt"],ga=F["ImportedGenericAudit.lean.txt"],aa=F["ImportedActualAudit.lean.txt"];
  const pg=X.sources[P+"ZeroGapMirrorSevenNextNonNine"],pa=X.sources[P+"ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"];
  const donor=X.sources[P+"ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"],foundation=X.sources["P196.Foundations.LychrelDigitSums"];
  check("input.expected_whole_author_input",gitBlob(I.author_input_raw)==="530b9481e755a10e3f1ec05470d4bdcddf40401f");
  check("input.expected_author_index",gitBlob(I.author_index_raw)==="ffa8d4472d1dace71b4e890c5e5dd66dee4ff834");
  check("input.author_verifier_identity",gitBlob(I.author_verifier_raw)==="ef881e29a60af1d1163b84fa33419e35a8608665");
  check("input.author_result_identity",gitBlob(I.author_checks_raw)==="e9b212676659bc96226402d77e6ca0a8d8cfb64a");
  check("input.exact_eight_files",Object.keys(F).length===8&&Object.keys(X.identities).length===8);
  check("input.full_inverse_identity",gitBlob(X.inverse_raw)==="d53f42a0d9b47a493a8d829c1c54c062ccf78c87");
  for(const [name,s] of Object.entries(F)){
    check("identity.file."+name,sameIdentity(s,X.identities[name]),identity(s));
    const publication=Index.publication.find(r=>r.filename===name);
    check("publication.file."+name,!!publication&&sameIdentity(s,publication));
  }
  const pinned={generic:"10102deab9f004a6190d347ad555435690cf748c",actual:"e9d4f613be377899f24cf0cb8601e6a83b0759f7",parent_generic:"ba24e15d988e2222866c565ea7793ad3ce259420",parent_actual:"e949074bf0695e95b6683608d690fe76c57c7708",canonical_donor:"2a800f2dfb4351ba1818896e875a3693774a6ab4",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const [role,s] of Object.entries({generic:g,actual:a,parent_generic:pg,parent_actual:pa,canonical_donor:donor,foundation}))check("selected_pin."+role,gitBlob(s)===pinned[role],pinned[role]);
  check("parent.independent155_index",gitBlob(X.parent_peer.raw_index)==="1b6a942e6f35de5f65935f36f63173c2d8325b9f");
  check("parent.peer_source_binding",X.parent_peer.raw_index.includes(pinned.parent_generic)&&X.parent_peer.raw_index.includes(pinned.parent_actual));
  check("closure.node_count",C.nodes.length===25&&Object.keys(X.sources).length===25);
  check("closure.unique_nodes",new Set(C.nodes.map(n=>n.module)).size===25);
  const seen=new Set(),edges=[];
  for(const n of C.nodes){
    const body=X.sources[n.module],imports=projectImports(body);
    check("closure.identity."+n.module,sameIdentity(body,n.source),n.source.computed_git_blob);
    check("closure.imports."+n.module,eq(imports,n.imports),imports);
    check("closure.topological."+n.module,imports.every(m=>seen.has(m)));
    imports.forEach(m=>edges.push([n.module,m]));seen.add(n.module);
  }
  const reached=new Set();function visit(n){if(reached.has(n))return;reached.add(n);for(const m of projectImports(X.sources[n]))visit(m);}visit(P+GN);visit(P+AN);
  check("closure.exact_transitive_set",eq([...reached].sort(),Object.keys(X.sources).sort()));
  check("closure.selected_source_copies",X.sources[P+GN]===g&&X.sources[P+AN]===a);
  check("closure.no_extra_math_modules",!C.nodes.some(n=>/ZeroInterval|TwoMoreStep|MirrorFourReturn/.test(n.module)));
  const gh=theoremHeader(g,A.generic.theorem),ah=theoremHeader(a,A.actual.theorem),ph=theoremHeader(pa,"actual196_five_two_seven_nine_mirror_seven_next_non_nine");
  const genericFormals=["v","q","p","d","r","V","W","i","hv","hq","hp","hd","hr","hvG","hqNG","hpNG","hdNG","hWidth","hvq","hqp","hpd","hdr","hProfile","hSeven"];
  const actualFormals=["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"];
  check("api.full_generic24",eq(formals(gh),genericFormals)&&A.generic.explicit_inputs===24);
  check("api.full_actual13",eq(formals(ah),actualFormals)&&A.actual.explicit_inputs===13);
  check("api.explicit_argument_total37",formals(gh).length+formals(ah).length===37);
  check("api.author_formals_exact",eq(X.expected_formals,{generic:genericFormals,actual:actualFormals}));
  check("api.literal_generic_type",gh===T.types.generic&&gh===A.full_types.generic);
  check("api.literal_actual_type",ah===T.types.actual&&ah===A.full_types.actual);
  check("api.support_definition_exact",declaration(g,"MirrorSevenNextCorrelatedProfile")===T.support_definition.trimEnd()&&T.support_definition===A.support_definition);
  check("api.support_definition_physical_carries",["let γ := carry v (V-(i+1))","let η := carry q (W-(i+2))","let θ := carry p (W-(i+2))","let ε := carry d (W-(i+2))"].every(s=>T.support_definition.includes(s)));
  check("api.actual_caller_byte_exact",callerPrefix(ah)===callerPrefix(ph));
  check("api.no_new_caller_hypotheses",eq(A.actual.added_hypotheses,[])&&!callerPrefix(ah).includes("i+2"));
  check("audit.generic_full_header",auditHeader(ga)===gh.replace(/^theorem\s+\S+/,"example"));
  check("audit.actual_full_header",auditHeader(aa)===ah.replace(/^theorem\s+\S+/,"example"));
  check("audit.generic_exact_application",squash(ga).includes("exact "+A.generic.theorem+" "+genericFormals.join(" ")));
  check("audit.actual_exact_application",squash(aa).includes("exact "+A.actual.theorem+" "+actualFormals.join(" ")));
  check("audit.generic_module_and_namespace",projectImports(ga)[0]===P+GN&&ga.includes("open "+P+GN)&&ga.includes("open "+P+"ZeroGapMirrorNineForwardDeparture"));
  check("audit.actual_module_and_namespaces",projectImports(aa)[0]===P+AN&&aa.includes("open "+P+AN)&&aa.includes("open "+P+GN));
  for(const [role,source,name] of [["generic",g,A.generic.theorem],["actual",a,A.actual.theorem],["generic_audit",ga,A.generic.theorem],["actual_audit",aa,A.actual.theorem]]){
    check("source.axiom_print."+role,count(source,"#print axioms "+name)===1);
    check("source.no_escape."+role,!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(source));
    check("source.strict_options."+role,source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  }
  check("source.public_theorem_count",([...g.matchAll(/^theorem\s/gm)].length===1)&&([...a.matchAll(/^theorem\s/gm)].length===1));
  check("source.generic_only_selected_parent_import",eq(projectImports(g),[P+"ZeroGapMirrorSevenNextNonNine"]));
  check("source.actual_two_selected_imports",eq(projectImports(a),[P+GN,P+"ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"]));

  check("inverse.eight_complete_pairs",Inv.files.length===8&&eq(Inv.files.map(f=>f.path).sort(),Object.keys(F).sort()));
  for(const f of Inv.files){
    check("inverse.creation."+f.path,f.before===""&&f.after===F[f.path]&&f.stages.length===1&&f.stages[0].operation==="whole_file_create"&&f.stages[0].before===""&&f.stages[0].after===f.after);
    check("inverse.reverse."+f.path,f.inverse.operation==="whole_file_remove_if_exact"&&f.inverse.before===f.after&&f.inverse.after==="");
    check("inverse.identity."+f.path,sameIdentity(f.after,f.after_identity));
  }
  const H=Inv.public_header_derivation;let forward=H.before,reverse=H.after,headerForward=true,headerReverse=true;
  for(const s of H.stages){headerForward=headerForward&&count(forward,s.before)===s.occurrences;forward=forward.replace(s.before,s.after);}
  for(const s of [...H.stages].reverse()){headerReverse=headerReverse&&count(reverse,s.after)===s.occurrences;reverse=reverse.replace(s.after,s.before);}
  check("inverse.header_two_stages",H.stages.length===2&&H.parent_source===pinned.parent_actual);
  check("inverse.header_forward",headerForward&&forward===H.after&&forward===ah);
  check("inverse.header_reverse",headerReverse&&reverse===H.before&&reverse===ph);
  check("retention.complete_old_header",X.actual_old_header===ph);
  const renamed=ph.replace("theorem actual196_five_two_seven_nine_mirror_seven_next_non_nine","theorem "+A.actual.theorem);
  check("retention.only_correlated_appendix",ah===renamed+X.actual_appendix);
  check("retention.universal_same_row_appendix",X.actual_appendix===String.raw` ∧
        (∀ j : Nat,
          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) (columnSum r W) V W j →
          columnSum v V j = 7 →
          MirrorSevenNextCorrelatedProfile (columnSum v V) (columnSum q W)
            (columnSum p W) (columnSum d W) (columnSum r W) V W j)`);
  const parentCtor=finalConstructor(pa),currentCtor=finalConstructor(a),K=Inv.constructor_correspondence;
  check("retention.parent80_components",parentCtor.length===80&&eq(parentCtor,K.before));
  check("retention.current81_components",currentCtor.length===81&&eq(currentCtor,K.after));
  check("retention.literal80_prefix",eq(parentCtor,currentCtor.slice(0,80))&&currentCtor[80]==="hNextCorrelated");
  const obtained=/\n  obtain ⟨([\s\S]*?)⟩ :=/.exec(a)[1].split(",").map(s=>s.trim());
  check("retention.same_parent_obtain",eq(obtained,parentCtor));
  check("retention.no_witness_reselection",!/\b(?:Classical\.choose|choose_spec|canonical_digits_196|canonical196)\b/.test(a));
  check("retention.eleven_witnesses",eq(A.actual.witnesses,["p","e","f","q","v","V","a","b","c","h","i"])&&A.actual.witnesses.every(n=>parentCtor.includes(n)));
  check("retention.69_to70_flat_facts",parentCtor.length-A.actual.witnesses.length===69&&currentCtor.length-A.actual.witnesses.length===70&&A.actual.retained_facts===69&&A.actual.new_facts===70);
  const CT=Inv.canonical_transport_correspondence;
  check("transport.literal_donor_block",CT.donor===pinned.canonical_donor&&CT.literal===true&&CT.before===CT.after&&CT.after===X.canonical_transport&&count(a,CT.after)===1&&count(donor,CT.before)===1);
  check("transport.actual_same_orbit_next",a.includes("have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl"));
  check("transport.canonical_uniqueness_inputs",a.includes("value_injective (output (columnSum d W)) r W")&&a.includes("(hNextCan.2.2.2.trans hr.2.2.2.symm)"));
  check("transport.finite_reflection_room",a.includes("have hMirror : W-1-j < W := by omega")&&a.includes("rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]"));
  check("transport.no_extra_ng_caller",!actualFormals.includes("hdNG")&&a.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)"));
  const clock=declaration(X.sources[P+"ZeroGapTwoElevenIncomingClock"],"TwoElevenIncomingClockProfile");
  check("transport.clock_field_order",clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
  check("transport.original_clock_retained",a.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩")&&currentCtor.includes("hclock"));
  check("transport.exact_actual_parent_call",squash(a).includes(P+"ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine "+actualFormals.join(" ")));
  check("transport.exact_same_five_rows_call",squash(a).includes("mirror_seven_next_correlated_profile (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) (columnSum r W) V W j hvAdm hqAdm hpa hdAdm hrAdm hvG hqNG hpNG hdNG hVQ hvq hqp hpd hdr hForwardProfile hSeven).2.2"));
  const supplierHeaders={
    carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
    folded_delay_update:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
    folded_emission_overflow:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
    folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    next_column_no_overflow:"theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"
  };
  for(const [name,h] of Object.entries(supplierHeaders))check("foundation.literal_supplier."+name,theoremHeader(foundation,name)===h);
  for(const s of A.canonical_transport.public_suppliers)check("foundation.public_transport_supplier."+s.name,foundation.includes(s.header));
  check("foundation.output_bound_supplier",/^theorem output_bounded\b/m.test(foundation));
  const forwardProfile=declaration(X.sources[P+"ZeroGapMirrorNineForwardDeparture"],"MirrorForwardDepartureProfile");
  const mirrorProfile=declaration(X.sources[P+"ZeroGapMirrorNineCorridorFirstDeparture"],"MirrorFirstDepartureProfile");
  check("math.inherited_room_exact",mirrorProfile.includes("i+1 < V ∧ 4 ≤ v i ∧ v i ≤ 8"));
  check("math.inherited_next_low_cuts",mirrorProfile.includes("carry v (i+1) = 0 ∧ carry q (i+1) = 1"));
  check("math.inherited_p_low_equation",mirrorProfile.includes("d i+10*(carry p (i+1)+1) = 2*p i+β"));
  check("math.forward7_physical_cuts",forwardProfile.includes("(v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1)"));
  check("math.reuses_existing_non9_proof",count(g,"mirror_seven_forces_next_target_non_nine v q p d r V W i")===1&&squash(g).includes("hv hq hp hvG hqNG hpNG hWidth hvq hqp hpd hProfile hSeven"));
  check("math.retains_generic_prior_pair",g.includes("refine ⟨hOriginal, hNotNine, ?_⟩"));
  check("math.no_stricter_next_cut_premise",!gh.includes("i+2 < V")&&!gh.includes("i + 2 < V"));
  check("math.only_coefficient_room_i_plus1",g.includes("hv.2.2.1 (i+1) hRoom")&&!g.includes("hv.2.2.1 (i+2)"));
  check("math.terminal_cut_uses_non_strict_bound",g.includes("(V-(i+2)) (Nat.sub_le V (i+2))"));
  check("math.full_width_and_joins",genericFormals.includes("hWidth")&&["hvq","hqp","hpd","hdr"].every(n=>genericFormals.includes(n))&&gh.includes("(hWidth : V+1 = W)"));

  const anchors={
    delay:"extended v V (V-(i+1)) = 7+carry v (V-(i+1))",
    growing:"change q (i+1) = v (i+1) % 10 + (7+carry v (V-(i+1))) at hEmission",
    reflected_v:"have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2",
    reflected_q:"rw [hQHighZero, hNextReflect] at hQHigh",
    low_q:"rw [hNextIndex, hQLowOne] at hQLow",
    qp:"rw [hqp (i+1) hjW, hNextIndex, hQLowOne, hQHighZero, hNextReflect] at hQP",
    pd:"rw [hpd (i+1) hjW, hNextIndex, hPLowOne, hPHighOne, hNextReflect] at hPD",
    d_high:"rw [hDHighOne, hNextReflect] at hDHigh",
    d_low:"rw [hNextIndex, hDLowZero] at hDLow",
    r_high:"rw [hRHighOne, hNextReflect] at hRHigh",
    dr:"change r (i+1)+20 = 2*d (i+1)+carry d (W-(i+2)) at hDR",
    q9:"have hQNotNine : q (i+1) ≠ 9 := by",
    p_after:"change p (i+1) = 2*q (i+1)+1+carry q (W-(i+2)) at hQP",
    d_after:"change d (i+1)+20 = 2*p (i+1)+1+carry p (W-(i+2)) at hPD",
    q7:"exact ⟨hVZero, hQSeven, hPSixteen, hDFourteen, hRNine,\n      hGammaZero, hEtaOne, hThetaOne, hEpsilonOne⟩",
    q8:"exact ⟨hQEight, hPValue, hDNextValue, hRNextValue, hOldestCases⟩"
  };
  for(const [name,s] of Object.entries(anchors))check("math.source_equation."+name,count(g,s)===1);
  const coeff=e=>Object.fromEntries(Object.entries(e).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
  const add=(...es)=>coeff(es.reduce((o,e)=>{for(const [k,v] of Object.entries(e))o[k]=(o[k]||0)+v;return o;},{}));
  const scale=(m,e)=>coeff(Object.fromEntries(Object.entries(e).map(([k,v])=>[k,m*v])));
  const sub=(a,b)=>add(a,scale(-1,b));
  const replace=(e,k,z)=>add(Object.fromEntries(Object.entries(e).filter(([n])=>n!==k)),scale(e[k]||0,z));
  const range=(e,b)=>Object.entries(e).reduce((a,[k,v])=>{const z=k==="one"?[1,1]:b[k];if(!z)throw Error("missing range "+k);return [a[0]+v*(v<0?z[1]:z[0]),a[1]+v*(v<0?z[0]:z[1])];},[0,0]);
  const Pnext={Q:2,eta:1,one:1};
  const Dnext=add(scale(2,Pnext),{one:-19,theta:1});
  const Rnext=add(scale(2,Dnext),{one:-20,epsilon:1});
  check("algebra.affine_q_to_p",eq(coeff(Pnext),coeff({Q:2,eta:1,one:1})),Pnext);
  check("algebra.affine_p_to_d",eq(Dnext,coeff({Q:4,eta:2,theta:1,one:-17})),Dnext);
  check("algebra.affine_d_to_r",eq(Rnext,coeff({Q:8,eta:4,theta:2,epsilon:1,one:-54})),Rnext);
  const Q7P=replace(Pnext,"Q",{one:7}),Q7D=replace(Dnext,"Q",{one:7}),Q7R=replace(Rnext,"Q",{one:7});
  const Q8P=replace(Pnext,"Q",{one:8}),Q8D=replace(Dnext,"Q",{one:8}),Q8R=replace(Rnext,"Q",{one:8});
  check("algebra.q7_exact_affines",eq(Q7P,coeff({one:15,eta:1}))&&eq(Q7D,coeff({one:11,eta:2,theta:1}))&&eq(Q7R,coeff({one:2,eta:4,theta:2,epsilon:1})),{P:Q7P,D:Q7D,R:Q7R});
  check("algebra.q8_exact_affines",eq(Q8P,coeff({one:17,eta:1}))&&eq(Q8D,coeff({one:15,eta:2,theta:1}))&&eq(Q8R,coeff({one:10,eta:4,theta:2,epsilon:1})),{P:Q8P,D:Q8D,R:Q8R});
  check("algebra.inherited_p_low_one",(2*14+1-9)/10-1===1);
  check("algebra.d_low_one_interval",Math.floor(10/10)===1&&Math.floor(18/10)===1,{D:[10,18]});
  check("algebra.forward_r_forces_d14",Math.ceil((9+20-1)/2)===14,{R_min:9,epsilon_max:1});
  const q9P=[2*9+1-10,2*9+1+1-10],q9Dmax=2*q9P[1]+1+1-20;
  check("algebra.q9_low_carry_one",Math.floor((9+1)/10)===1);
  check("algebra.q9_p_interval",eq(q9P,[9,10]));
  check("algebra.q9_p_low_one",q9P.every(x=>Math.floor((x+1)/10)===1));
  check("algebra.q9_contradiction",q9Dmax===2&&q9Dmax<14,{D_max:q9Dmax,D_min:14});
  check("algebra.q78_low_carry_zero",Math.floor((7+1)/10)===0&&Math.floor((8+1)/10)===0);
  check("algebra.p_next_low_one",Math.floor((15+1)/10)===1&&Math.floor((18+1)/10)===1);
  check("algebra.q7_eta_forced",range(replace(Q7D,"eta",{one:0}),{theta:[0,1]})[1]===12&&12<14);
  check("algebra.q7_theta_forced",range(replace(Q7D,"theta",{one:0}),{eta:[0,1]})[1]===13&&13<14);
  const q7fixedP=replace(Q7P,"eta",{one:1}),q7fixedD=replace(replace(Q7D,"eta",{one:1}),"theta",{one:1});
  check("algebra.q7_p16_d14",eq(q7fixedP,{one:16})&&eq(q7fixedD,{one:14}));
  const q7fixedR=replace(replace(Q7R,"eta",{one:1}),"theta",{one:1});
  check("algebra.q7_epsilon_forced",eq(q7fixedR,coeff({one:8,epsilon:1}))&&range(replace(q7fixedR,"epsilon",{one:0}),{})[1]<9);
  check("algebra.q7_r9",eq(replace(q7fixedR,"epsilon",{one:1}),{one:9}));
  check("algebra.q8_ranges",eq(range(Q8P,{eta:[0,1]}),[17,18])&&eq(range(Q8D,{eta:[0,1],theta:[0,1]}),[15,18])&&eq(range(Q8R,{eta:[0,1],theta:[0,1],epsilon:[0,1]}),[10,17]));
  const gamma0Vmax=10-1, gamma1Vmin=10-1, vMax=18;
  check("algebra.q7_oldest_zero",7-7===0&&gamma0Vmax<10&&Math.floor(gamma0Vmax/10)===0,{gamma:0,remainder:0,v_interval:[0,9],v:0});
  check("algebra.q8_gamma0_oldest1",8-7===1&&gamma0Vmax<10,{gamma:0,remainder:1,v_interval:[0,9],v:1});
  check("algebra.q8_gamma1_oldest10",8-7-1===0&&Math.ceil(gamma1Vmin/10)===1&&Math.floor(vMax/10)===1,{gamma:1,remainder:0,v_interval:[9,18],unique_multiple:10});
  check("algebra.q8_reflected_bits_remain_physical",["17+η","15+2*η+θ","10+4*η+2*θ+ε"].every(s=>T.support_definition.includes(s))&&!T.support_definition.slice(T.support_definition.indexOf("(q (i+1) = 8")).includes("η ="));
  check("algebra.no_scalar_or_orbit_enumeration",Object.values(X.operations).every(v=>v===false)&&I.operations.scalar_enumeration===false&&I.operations.orbit_scan===false);
  const authored=JSON.parse(I.author_checks_raw),reproduced=JSON.parse(I.author_reproduction_raw);
  check("author215.saved_exact_reproduction",I.author_checks_raw===I.author_reproduction_raw&&eq(authored,reproduced));
  check("author215.complete_result",authored.checks_total===215&&authored.passed===215&&authored.failed===0&&authored.checks.length===215&&authored.checks.every(c=>c.pass===true||c.status==="PASS"));
  check("author215.code_entry_and_input",I.author_verifier_raw.includes("function verifyMirrorSevenNextCorrelated")&&Index.author.full_input===gitBlob(I.author_input_raw)&&Index.author.verifier===gitBlob(I.author_verifier_raw));
  check("qualification.source_only_native_null",A.native===null&&A.base===null&&Index.runtime.native===null&&Index.runtime.run===null&&Index.runtime.accepted_keys===null);
  check("qualification.prior_sanity_not_authorship",X.authorship.lean_and_packet==="/root/strip_states_review"&&X.authorship.bounded_algebra_sanity_check==="/root/zero_gap_review"&&I.authorship.prior_bounded_symbolic_sanity===true&&I.authorship.lean_source_author===false);
  check("qualification.no_external_actions",Object.values(I.operations).every(v=>v===false));
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-mirror-seven-correlated-independent-source-checks-v1",
    status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_ONLY_NATIVE_PENDING",
    checks_total:checks.length,passed:checks.length-failed.length,failed:failed.length,
    scope:{modules:2,endpoints:2,full_arities:[24,13],explicit_arguments:37,project_sources:25,import_edges:edges.length,whole_file_creations:8,public_header_stages:2,parent_constructor_components:80,current_constructor_components:81,canonical_witnesses:11,retained_facts:69,current_facts:70},
    selected_sources:pinned,
    symbolic_algebra:{method:"Affine identities and integer intervals; no coefficient/carry/orbit enumeration",P:Pnext,D:Dnext,R:Rnext,Q7:{P:16,D:14,R:9,v:0,gamma:0,eta:1,theta:1,epsilon:1},Q8:{P:Q8P,D:Q8D,R:Q8R,oldest:[[1,0],[10,1]]},physical_boundary:"Only inherited i+1<V; i+2=V is not excluded by a new premise"},
    author_reproduction:{passed:215,exact_bytes:I.author_checks_raw===I.author_reproduction_raw,entry:"verifyMirrorSevenNextCorrelated"},
    qualifications:["Full source/API/correspondence review; no Lean or Python execution and no native acceptance.","Reviewer supplied an earlier bounded symbolic sanity check but did not author the Lean sources.","The displayed branches are necessary correlated alternatives, not occurrence or realizability claims.","Historical supplier source status is unchanged; no host or cohort expansion."],
    operations:I.operations,
    checks
  };
}
