function reviewPublicSourceEnvelope(i,H,P,U){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=U.same,cfg=i.config,s=i.source.content,a=i.audit.content,ds=P(s),full=U.fullAudit(s,a,cfg.module,P);
 const balance=t=>{const st=[],op={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(op));for(const ch of t){if(op[ch])st.push(ch);else if(close.has(ch)&&op[st.pop()]!==ch)return false;}return st.length===0;};
 for(const role of["source","audit"]){
  const r=i[role],h=H(r.content),c=i.api[role];
  add(role+" actual paired origin",r.commit===cfg.pair&&c.commit===cfg.pair);
  add(role+" actual exact path",r.path===c.path);
  add(role+" complete byte count",h.bytes===r.bytes&&h.bytes===c.bytes);
  add(role+" complete SHA256",h.sha256===r.sha256&&h.sha256===c.sha256);
  add(role+" complete Git and API identity",h.git_blob===r.git_blob&&h.git_blob===r.api_git_blob&&h.git_blob===c.git_blob&&h.git_blob===c.git_blob_sha1);
  add(role+" full text read",r.complete_read===true);
 }
 add("single public declaration and no copied private proof",ds.length===1&&!ds[0].private&&ds[0].kind==="theorem");
 add("single exact module namespace",same(s.match(/^namespace .+$/gm),["namespace "+cfg.module])&&same(s.match(/^end .+$/gm),["end "+cfg.module]));
 add("exact source imports",same((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),cfg.expected_imports));
 add("declared import binding exact",same(i.api.imports,cfg.expected_imports));
 add("audit sole current module import",same((a.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[cfg.module]));
 add("strict source options preserved",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 add("strict audit options preserved",a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 add("no proof escape or unchecked native shortcut",![s,a].some(x=>/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(x)));
 add("exact single expanded imported audit",full.length===1&&i.api.full_type_count===1&&i.api.endpoints.length===1);
 const f=full[0],b=i.api.endpoints[0],raw=f.raw_public_type,trim=raw.trim();
 add("exact public endpoint",f.endpoint===cfg.endpoint&&b.theorem===cfg.endpoint);
 add("literal full public/audit type equality",raw===f.raw_audit_type);
 add("author raw and full maps exact",b.raw_type===raw&&b.full_type===trim);
 add("full raw and trimmed byte counts",H(raw).bytes===cfg.raw_type_bytes&&H(trim).bytes===cfg.trimmed_type_bytes);
 add("full raw type pin",same(H(raw),b.raw_type_pin));
 add("full trimmed type pin",same(H(trim),b.trimmed_type_pin));
 add("exact complete caller order",same(f.arguments,cfg.expected_arguments)&&same(b.argument_order,cfg.expected_arguments));
 add("exact explicit caller count",f.arguments.length===cfg.expected_arguments.length&&b.explicit_argument_count===f.arguments.length);
 add("literal full audit application",f.application.trim().split(/\s+/).join(" ")===[cfg.endpoint,...cfg.expected_arguments].join(" "));
 add("raw source and audit delimiters balanced",balance(raw)&&balance(f.raw_audit_type));
 const sp=(s.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14)),ap=(a.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14));
 add("source axiom command resolves to exact endpoint",same(sp.map(x=>x.includes(".")?x:cfg.module+"."+x),[cfg.endpoint]));
 add("source axiom command inside namespace",s.indexOf("#print axioms")>s.indexOf("namespace "+cfg.module)&&s.indexOf("#print axioms")<s.lastIndexOf("end "+cfg.module));
 add("audit exact endpoint axiom command",same(ap,[cfg.endpoint]));
 add("native and parser acceptance unclaimed",i.api.native_acceptance===false&&i.api.lean_parse_verified===false&&i.source_status.native_acceptance===false&&i.source_status.lean_parse_verified===false);
 for(const[name,r]of Object.entries(i.documents)){const h=H(r.content);add("complete author document "+name,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob&&r.complete_read===true);}
 add("actual author final parent is documents",i.metadata.author_final.sha===cfg.author_final&&same(i.metadata.author_final.parents.map(x=>x.sha),[cfg.docs]));
 add("author documents alter only documentary paths",i.comparisons.docs.files.length===21&&i.comparisons.docs.files.every(x=>x.status==="added"&&!String(x.path||x.filename).includes("/sources/")));
 add("author final adds only paired publication receipts",i.comparisons.author_final.files.length===2&&i.comparisons.author_final.files.every(x=>x.status==="added"&&String(x.path||x.filename).endsWith("/PUBLICATION_READBACK.json")));
 add("all forbidden operations absent",Object.values(i.reviewer_operations).every(x=>x===0));
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types:{[cfg.endpoint]:trim},full_expanded_types:{[cfg.endpoint]:f.raw_audit_type.trim()},raw_public_types:{[cfg.endpoint]:raw},raw_expanded_types:{[cfg.endpoint]:f.raw_audit_type},explicit_argument_counts:{[cfg.endpoint]:f.arguments.length},argument_order:{[cfg.endpoint]:f.arguments},source_declaration:ds[0].text};
}

function reviewWidthPositiveClock(i,H,P,U){
 const o=reviewPublicSourceEnvelope(i,H,P,U),checks=o.checks,add=(name,pass)=>checks.push({name,pass:!!pass}),same=U.same,s=i.source.content,fd=i.foundation,fp=H(fd.content),bindings=i.foundation_public_bindings.public_apis;
 add("actual Foundation complete established pin",fp.bytes===218799&&fp.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&fp.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 add("Foundation actual full read and origin",fd.complete_read===true&&fd.commit==="5b3610c79b5a21b925b4a7f8017a43ec315db753"&&fd.path==="lean/P196/Foundations/LychrelDigitSums.lean"&&fd.api_git_blob===fp.git_blob);
 add("exact two public Foundation APIs",same(bindings.map(x=>x.name),["numeric196_width_bounds","decimalLength_of_canonical"]));
 const all=P(fd.content);
 for(const b of bindings){
  const decl=all.find(x=>x.name===b.name);
  add("Foundation exact public type "+b.name,!!decl&&!decl.private&&decl.raw_type===b.raw_type);
  add("Foundation complete literal evidence frame "+b.name,fd.content.includes(b.full_declaration)&&same(H(b.full_declaration),b.pin));
  add("Foundation exact origin pin "+b.name,b.source.commit===fd.commit&&b.source.path===fd.path&&same(b.source.pin,fp));
 }
 const bound=bindings[0].raw_type,len=bindings[1].raw_type;
 add("existing width upper bound and same clock explicit",bound.includes("Canonical (Lychrel196.orbit 196 K) e W")&&bound.includes("2*W ≤ K+7"));
 add("existing decimal-length uniqueness type exact",len===" (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L ");
 const bi=fd.content.indexOf("theorem numeric196_width_bounds"),li=fd.content.indexOf("theorem decimalLength_of_canonical");
 add("numeric width supplier actual namespace",fd.content.lastIndexOf("namespace DecimalWidthGrowth",bi)>fd.content.lastIndexOf("end DecimalWidthGrowth",bi));
 add("decimal length supplier actual namespace",fd.content.lastIndexOf("namespace DecimalQuantitativeMass",li)>fd.content.lastIndexOf("end DecimalQuantitativeMass",li));
 add("one direct numeric width application at k",(s.match(/DecimalWidthGrowth\.numeric196_width_bounds/g)||[]).length===1&&s.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
 add("both direct decimal-length applications",s.includes("(orbit 196 k) d W hcanon).symm.trans")&&s.includes("(orbit 196 k) e V he)")&&(s.match(/DecimalQuantitativeMass\.decimalLength_of_canonical/g)||[]).length===2);
 add("typed width identity preserves supplied W",s.includes("have hWV : W = V :=")&&!s.includes("subst"));
 add("upper bound retained with unused lower binder explicit",s.includes("obtain ⟨e,V,he,_hlower,hupper⟩")&&s.includes("  omega"));
 add("no extra clock or digit prefix premise",!o.raw_public_types[i.config.endpoint].includes("hk")&&!o.raw_public_types[i.config.endpoint].includes("columnSum"));
 add("exact generic positive-clock conclusion",o.raw_public_types[i.config.endpoint].endsWith("0 < k "));
 add("no clock-zero computation or external obstruction import",!s.includes("ClockZero")&&!s.includes("canonical196")&&!s.includes("digits196")&&!s.includes("norm_num")&&!s.includes("decide"));
 add("direct reuse without private copies",i.foundation_public_bindings.private_copy_count===0&&i.foundation_public_bindings.accepted_proof_execution===0);
 const ac=JSON.parse(i.documents["AUTHOR_CHECKS.json"].content),cp=JSON.parse(i.documents["CHECKPOINT.json"].content);
 add("author95 checks attributed without execution",ac.checks_passed===95&&ac.checks_failed===0&&cp.shared_author_checks===95&&cp.shared_author_failures===0);
 add("shared preliminary direction disclosed",i.author_contributions.independent_discovery_claimed===false&&typeof i.author_contributions.root_preliminary_observation==="string"&&typeof i.author_contributions.R134_implementation==="string");
 add("zero new scalar diagnostics",i.author_contributions.new_scalar_diagnostics===0&&i.author_contributions.new_scalar_proofs===0);
 add("standalone current pair path delta exact",i.metadata.bridge.sha===i.config.pair&&i.comparisons.bridge.files.length===2&&i.comparisons.bridge.files.every(x=>x.status==="added"&&String(x.path||x.filename).startsWith(i.config.author_prefix+"/sources/")));
 add("later consumer does not edit bridge source",i.metadata.consumer.parents[0].sha===i.config.pair&&i.comparisons.consumer.files.length===2&&i.comparisons.consumer.files.every(x=>!String(x.path||x.filename).startsWith(i.config.author_prefix+"/")));
 add("consumer approval and current THREE changes excluded",i.source_status.separate_consumer_approved===false&&i.source_status.current_three_changed===false);
 return{...o,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
