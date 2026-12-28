function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}



function checkTask47Review(texts, inputs, H) {
  const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r]));
  ck("twenty complete ordinary references",inputs.reference_count===20 && inputs.references.length===20 && Object.keys(refs).length===20);
  ck("exact reference body set",eq(Object.keys(texts).sort(),Object.keys(refs).sort()));
  for(const r of inputs.references){
    ck("complete body identity "+r.id,typeof texts[r.id]==="string" && eq(H(texts[r.id]),pin(r)));
    ck("ordinary immutable locator "+r.id,/^[0-9a-f]{40}$/.test(r.commit) && !/(?:ORIGINAL.*(?:LOG|log)|\.olean$|\.tar(?:\.gz)?$|\.zip$)/.test(r.path));
  }
  ck("whole reference byte total",inputs.complete_reference_bytes===inputs.references.reduce((n,r)=>n+r.bytes,0));
  const ns="P196.Actual196NongrowthAdjacency.TwoEightTenTwelveIncoming",name="actual196_two_eight_ten_twelve_incoming",ep=ns+"."+name;
  const core="8cb8efd413f78f950a90371d3e1eff7d712a4b46",auditCore="be3af7048473add072559c9abdeaaa71f7ebc9c4";
  const source=texts.source,audit=texts.audit,api=JSON.parse(texts.api),dep=JSON.parse(texts.dependency),binding=JSON.parse(texts.current_binding),repair=JSON.parse(texts.audit_repair);
  const E=extractNative119(source,audit,ns),B=E.blocks,D=zeroBranchBlocks(texts.donor);
  ck("mathematical source actual origin",inputs.reviewed_commit===core && refs.source.commit===core);
  ck("current audit distinct actual authority",inputs.current_audit_commit===auditCore && refs.audit.commit===auditCore);
  ck("current sealed author",inputs.author_final==="d5c096d49bc983253e42ebcd7cf0c7b2762cd685");
  ck("exact source19219 bytes",H(source).bytes===19219 && H(source).git_blob==="12e7265d513c6877150afc62754b6917a4ae2614");
  ck("exact current audit2434 bytes",H(audit).bytes===2434 && H(audit).git_blob==="a2fd4c6207b104e9f5caeeee83c144f3aebfa6b0");
  ck("mathematical source complete path",refs.source.path==="research/checkpoints/actual196-two-eight-ten-twelve-incoming/sources/TwoEightTenTwelveIncoming.lean.txt");
  ck("current audit complete path",refs.audit.path==="research/checkpoints/actual196-two-eight-ten-twelve-incoming/sources/ImportedAudit.lean.txt");
  const imports=["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
  ck("only two accepted direct imports",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),imports));
  ck("metadata complete import vector",eq(api.direct_dependencies,imports));
  ck("audit imports candidate only",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[ns]));
  ck("exact namespace",source.includes("namespace "+ns+"\n") && source.endsWith("end "+ns+"\n"));
  for(const[id,s]of [["source",source],["audit",audit]]){
    ck(id+" strict explicit variables",s.includes("set_option autoImplicit false\n"));
    ck(id+" synchronous elaboration",s.includes("set_option Elab.async false\n"));
    ck(id+" original recursion setting",s.includes("set_option maxRecDepth 100000\n"));
    ck(id+" original heartbeat setting",s.includes("set_option maxHeartbeats 4000000\n"));
    ck(id+" no admitted proof or extra axiom",!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|unsafe|opaque)\s/m.test(s));
    ck(id+" no known unavailable tactics",!/\b(?:by_contra|norm_num|native_decide)\b/.test(s));
    ck(id+" no standalone post-rewrite decide",!/^\s+decide\s*$/m.test(s));
  }
  ck("single public theorem",eq(E.public_names,[ep]));
  ck("twenty private declarations",E.private_names.length===20 && Object.keys(B).length===21);
  ck("one complete imported example",E.example_count===1);
  ck("audit no named theorem wrapper",!/^theorem /m.test(audit));
  ck("source exact axiom command",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[name]));
  ck("audit qualified source endpoint print",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[ep]));
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("complete actual "+key,eq(E[key],api[key]));
  ck("full raw source/audit byte equality",E.raw_public_types[ep]===E.raw_expanded_types[ep]);
  ck("full trimmed source/audit byte equality",E.full_public_types[ep]===E.full_expanded_types[ep]);
  ck("raw type1923 bytes",H(E.raw_public_types[ep]).bytes===1923);
  ck("trimmed type1917 bytes",H(E.full_public_types[ep]).bytes===1917);
  const args=["k","W","a","b","d","hcanon","hW","hab","hbb","h0","h1","h2","h3"];
  ck("all thirteen public arguments",eq(E.argument_order[ep],args));
  ck("all thirteen imported arguments",eq(E.calls[ep],{endpoint:ep,args}));
  ck("metadata exact argument order",eq(api.argument_order,E.argument_order));
  ck("metadata exact caller counts",eq(api.explicit_argument_counts,{[ep]:13}));
  ck("metadata numeric full/imported counts",api.full_type_count===1 && api.full_endpoint_count===1 && api.explicit_imported_types===1 && typeof api.explicit_imported_types==="number");
  ck("source metadata exact file pin",eq(pin(api.source),H(source)) && api.source.path==="sources/TwoEightTenTwelveIncoming.lean.txt");
  ck("audit metadata exact file pin",eq(pin(api.audit),H(audit)) && api.audit.path==="sources/ImportedAudit.lean.txt");
  ck("metadata source-only status",api.source_status==="SOURCE_ONLY_UNCOMPILED" && api.native_acceptance===false);
  ck("current binding exact source string",binding.source_origin===core && binding.source.commit===core);
  ck("current binding exact audit string",binding.audit_origin===auditCore && binding.audit.commit===auditCore);
  for(const role of ["source","audit"]){
    ck("current binding complete "+role+" pin",eq(pin(binding[role]),H(texts[role])));
    ck("current binding complete "+role+" path",binding[role].path===refs[role].path);
  }
  ck("current binding source-only",binding.status==="SOURCE_ONLY_UNCOMPILED" && binding.native_acceptance===false);
  ck("audit adapter two exact frames",repair.frames.length===2 && eq(repair.frames.map(r=>r.id),["full-example-wrapper","source-endpoint-axiom-command"]));
  let forward=texts.old_audit,inverse=audit;
  for(const f of repair.frames){
    ck("audit frame before pin "+f.id,eq(H(f.before),f.before_pin));
    ck("audit frame after pin "+f.id,eq(H(f.after),f.after_pin));
    ck("audit forward unique "+f.id,forward.split(f.before).length===2);
    forward=forward.replace(f.before,f.after);
  }
  for(const f of repair.frames.slice().reverse()){
    ck("audit inverse unique "+f.id,inverse.split(f.after).length===2);
    inverse=inverse.replace(f.after,f.before);
  }
  ck("complete audit exact forward",forward===audit);
  ck("complete audit exact inverse",inverse===texts.old_audit);
  ck("original audit2433 exact pin",H(texts.old_audit).bytes===2433 && H(texts.old_audit).git_blob==="e2cb3ed1a2c9f6c75fd42775862c44b41e5ff0c2");
  ck("audit adapter source never changed",repair.source_origin===core && repair.source_changed===false && repair.public_type_changed===false && repair.audit_full_type_changed===false && repair.audit_rhs_proof_changed===false);
  ck("audit current representation exact",repair.frames[0].after==="example" && repair.frames[1].after==="#print axioms "+ep);
  const oldHeader=/^theorem imported_actual196_two_eight_ten_twelve_incoming\b/m.exec(texts.old_audit);
  const oldRaw=texts.old_audit.slice(oldHeader.index+oldHeader[0].length,texts.old_audit.indexOf(":=",oldHeader.index));
  ck("old/current full audit type literal",oldRaw===E.raw_expanded_types[ep]);
  const proof=s=>s.slice(s.indexOf(":="),s.indexOf("#print axioms")).trimEnd();
  ck("old/current full imported application literal",proof(texts.old_audit)===proof(audit));
  const helpers=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","ng_zero_zero","canonical_clock_width_upper","actual_positive_clock","high_transition"];
  ck("twelve exact utility donor names",eq(dep.literal_donor.helpers.map(r=>r.name),helpers));
  ck("complete actual donor source",dep.literal_donor.ref===refs.donor.commit && dep.literal_donor.path===refs.donor.path && eq(pin(dep.literal_donor),H(texts.donor)));
  for(const r of dep.literal_donor.helpers){
    ck("whole literal utility "+r.name,B[r.name]===D[r.name]);
    ck("documented utility pin with two trailing LF "+r.name,eq(H(B[r.name]+"\n\n"),pin(r)));
  }
  const fresh=["nongrowing_two_eight_fourth_scalar","growing_two_eight_second_scalar","growing_two_eight_third_scalar","growing_two_eight_fourth_scalar","nongrowing_two_eight_profile","nongrowing_source_width_seven","growing_source_width_six","growing_two_eight_profile",name];
  ck("only eight new private declarations and one public lift",eq(Object.keys(B).filter(n=>!helpers.includes(n)),fresh));
  const obligations={
    NgCell:["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"],
    ng_cell:["folded_carry_transition p L i hfit ha.2.2.2.1","next_column_no_overflow p L i hfit ha.2.2.2.1 hng","carry_bounded p L ha.2.2.1 (i+1) (by omega)","carry_bounded p L ha.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))"],
    growing_head:["next_column_overflow_outer p L ha.1 hg","(folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2"],
    growing_emission:["folded_delay_update p L (i-1) hprev ha.2.2.2.1","folded_emission_overflow p L i hfit hg","rw [hi1, hi2] at hdelay"],
    actual_predecessor:["Canonical (orbit 196 (k-1)) a L","NormalizationBridge.canonical_admissible (orbit 196 k) a L hprev","representation_next (orbit 196 k) a (columnSum a L) L hprev","have hmax : nextWidth (columnSum a L) L ≤ L+1","exact (hcols i hi).symm.trans heq.symm"],
    high_transition:["carry p (L-i) = (p i + carry p (L-(i+1)))/10","simpa only [hind] using (folded_carry_transition p L i hfit ha.2.2.2.1).2"],
    nongrowing_two_eight_fourth_scalar:["(hn : NgCell x 0 0 (6+5*a+2*b) l h)","x = 3+2*a+b ∧ l = 0 ∧ h = a","ng_zero_zero x (6+5*a+2*b) l h hn","rcases haCases with rfl | rfl","all_goals exact ⟨by omega,hl,by omega⟩"],
    growing_two_eight_second_scalar:["_ht : u = (x+v)/10","_he : 8 = (x+1)%10+(11+u)%10","x = 6+9*u","rcases huCases with rfl | rfl <;> omega"],
    growing_two_eight_third_scalar:["_ht : v = (x+w)/10","_he : 10+2*a = (x+u)%10+(6+9*u+v)%10","x = 4+2*a+9*v","rcases haCases with rfl | rfl","rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl"],
    growing_two_eight_fourth_scalar:["_hback : w = (x+t)/10","_he : 6+5*a+2*b = (x+v)%10+(4+2*a+9*v+w)%10","x = 2+3*a+2*b+9*w","rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl","rcases hvCases with rfl | rfl <;> rcases hwCases with rfl | rfl"],
    nongrowing_two_eight_profile:["ng_cell p L 0 0 0 2","ng_cell p L 1 0 0 8","ng_cell p L 2 0 0 (10+2*a)","ng_cell p L 3 0 0 (6+5*a+2*b)","have hp2 : p 2 = 5+a := by omega","change carry p (L-4) = a at hh4","have hind : L-4 = 3 := by omega","have hsame : carry p (L-4) = 0 := by simpa only [hind] using hl3","ha.2.2.2.2 3 (by omega) (by omega)","rw [hp3] at hcentral","exact ⟨ha0,by omega⟩"],
    nongrowing_source_width_seven:["have hcases : L = 4 ∨ L = 5 ∨ L = 6","rw [hind,h0,h3] at hsym","rw [hind,h1,h3] at hsym","ha.2.2.2.2 2 (by omega) (by omega)","rw [h2,ha0] at hcentral","rw [hind,h2,h3] at hsym","have hcarryIndex : L-4 = 2 := by omega","rw [hcarryIndex,hl2] at hh4"],
    growing_source_width_six:["have hcases : L = 4 ∨ L = 5","rw [hi0,h0,h3] at hs0","rw [hi1,h1,h2] at hs1","have hw1 : w = 1 := by omega","have ha0 : a = 0 := by omega","rw [hind,h1,h3] at hsym","rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl <;> omega"],
    growing_two_eight_profile:["growing_head_small _ _ _ 2 (by decide) (by decide)","let u := carry p (L-1)","let v := carry p (L-2)","let w := carry p (L-3)","let t := carry p (L-4)","change u = (p 1+v)/10 at hback1","rw [h1,hp0,hl1] at he1","change (p 1+carry p 1)/10 = u","change v = (p 2+w)/10 at hback2","rw [h2,hp1,hl2] at he2","change (p 2+carry p 2)/10 = v","change w = (p 3+t)/10 at hback3","rw [h3,hp2,hl3] at he3","change (p 3+carry p 3)/10 = w","growing_two_eight_fourth_scalar (p 3) a b v w t","have hL6 := growing_source_width_six p L a b u v w","have hboundary6 : L = 6 → a = 0 ∧ b = 1 ∧ v = w ∧ t = u","rw [hind,hp2,hp3] at hsym","have ha0 : a = 0 := by omega","have hb1 : b = 1 := by omega","have hvw : v = w := by omega","have hcarryIndex : L-4 = 2 := by omega","simpa only [hcarryIndex] using hl2","have hboundary7 : L = 7 → w = a ∧ t = v","rw [hp3] at hcentral","have hwa : w = a := by omega","have hcarryIndex : L-4 = 3 := by omega","simpa only [hcarryIndex] using hl3","refine ⟨hL6,u,v,w,t,hub,hvb,hwb,htb,?_,?_,?_,hboundary6,hboundary7⟩","change [carry p L,u,v,w,t] = [1,u,v,w,t]"],
    [name]:["actual_positive_clock k W d hcanon hW","actual_predecessor k W d hk hcanon hW","(hjoin 0 (by omega)).trans h0","(hjoin 1 (by omega)).trans h1","(hjoin 2 (by omega)).trans h2","(hjoin 3 (by omega)).trans h3","by_cases hng : carry (columnSum p L) L = 0","simpa only [nextWidth,if_pos hng] using hnext","hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hl.2.2.1 hh.2.2.2.2","Or.inl ⟨hLW,hng,hL7,hpre,hlow,hhigh,hboundary⟩","carry_bounded (columnSum p L) L haP.2.2.1 L (Nat.le_refl L)","simpa only [nextWidth,if_neg hng] using hnext","Or.inr ⟨hplus,hg,hprofile⟩"]
  };
  for(const[n,parts]of Object.entries(obligations))for(let i=0;i<parts.length;i++)ck("current complete proof obligation "+n+" / "+(i+1),B[n].includes(parts[i]));
  ck("one actual predecessor chosen before the carry split",B[name].split("actual_predecessor k W d hk hcanon hW").length===2 && B[name].indexOf("actual_predecessor")<B[name].indexOf("by_cases hng"));
  const T=E.full_public_types[ep];
  const clauses={
    "actual canonical premise":"(hcanon : Canonical (orbit 196 k) d W)",
    "both original bit bounds":"(hab : a ≤ 1) (hbb : b ≤ 1)",
    "current width and strict clock":"7 ≤ W ∧ 0 < k ∧ (k-1) < k",
    "one predecessor outside disjunction":"∃ p : Nat → Nat, ∃ L : Nat,",
    "same canonical predecessor":"Canonical (orbit 196 (k-1)) p L",
    "same source admissibility and minimum width":"Admissible L (columnSum p L) ∧ 6 ≤ L",
    "exact width relation":"nextWidth (columnSum p L) L = W",
    "complete all-column join":"(∀ i : Nat, i < W →\n          nextColumns (columnSum p L) L i = columnSum d W i)",
    "nongrowing width/carry":"L = W ∧ carry (columnSum p L) L = 0 ∧ 7 ≤ L",
    "nongrowing columns":"[1,4,5+a,3+2*a+b]",
    "nongrowing low vector":"[0,0,0,0,0]",
    "nongrowing high vector":"[0,0,0,0,a]",
    "nongrowing width-seven boundary":"(L = 7 → a = 0 ∧ b = 1)",
    "growing width/carry":"L+1 = W ∧ carry (columnSum p L) L = 1",
    "all growing bits retained":"u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1",
    "growing columns":"[11,6+9*u,4+2*a+9*v,2+3*a+2*b+9*w]",
    "growing low vector":"[0,1,u,v,w]",
    "growing high vector":"[1,u,v,w,t]",
    "growing width-six correlation":"(L = 6 → a = 0 ∧ b = 1 ∧ v = w ∧ t = u)",
    "growing width-seven correlation":"(L = 7 → w = a ∧ t = v)"
  };
  for(const[n,s]of Object.entries(clauses))ck("full public contract "+n,T.includes(s));
  const foundational={
    Admissible:"0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)",
    Canonical:"0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
    nextWidth:"if carry q L = 0 then L else L + 1",
    folded_carry_transition:"carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    next_column_no_overflow:"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)",
    carry_bounded:"∀ i, i ≤ L → carry q i ≤ 1",
    next_column_overflow_outer:"nextColumns q L 0 + 10 * carry q 1 = q 0 + 1",
    value_injective:"(heq : value a L = value b L) : ∀ i, i < L → a i = b i",
    canonical_exists:"∃ d L, Canonical n d L",
    orbit_positive:"0 < Lychrel196.orbit n k",
    canonical_admissible:"(hc : Canonical n d L) : Admissible L (columnSum d L)",
    representation_next:"∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i",
    decimalLength_of_canonical:"(hc : Canonical n d L) : decimalLength n = L",
    numeric196_width_bounds:"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"
  };
  for(const[n,s]of Object.entries(foundational))ck("accepted dependency contract "+n,texts.foundation.includes(s));
  const union=JSON.parse(texts.provider_union),found=union.providers.find(r=>r.module===imports[0]),prefix=union.providers.find(r=>r.module===imports[1]);
  ck("complete Foundation accepted source pin",found.source.bytes===H(texts.foundation).bytes && found.source.sha256===H(texts.foundation).sha256 && found.source.git_blob===H(texts.foundation).git_blob);
  ck("complete Prefix accepted source pin",prefix.source.bytes===H(texts.prefix).bytes && prefix.source.sha256===H(texts.prefix).sha256);
  ck("Prefix import closure",eq([...texts.prefix.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[imports[0]]));
  ck("retained accepted dependency metadata",found.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7" && prefix.accepted_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9");

  ck("growing delayed-emission dependency",texts.foundation.includes("extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10") && texts.foundation.includes("nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)"));
  ck("two complete dependency-binding rows",eq(dep.direct_imports.map(r=>r.module),imports));
  for(const [id,j]of [["foundation",0],["prefix",1]]){
    const r=dep.direct_imports[j];ck("current dependency exact source "+id,eq(pin(r),H(texts[id])));
    ck("current dependency accepted source "+id,r.accepted_provider.source.bytes===H(texts[id]).bytes && r.accepted_provider.source.sha256===H(texts[id]).sha256);
    ck("accepted object is metadata only "+id,r.accepted_provider.object.body_read_in_this_task===false || r.accepted_provider.object_body_read===false);
  }
  const link=dep.upstream_same_history_link,task46=JSON.parse(texts.task46_api),priorReview=JSON.parse(texts.task46_review);
  ck("Task46 exact separate source reference",link.ref===refs.task46_source.commit && link.path===refs.task46_source.path && eq(pin(link),H(texts.task46_source)));
  const previousName="P196.Actual196NongrowthAdjacency.FourSeventeenZeroFiveIncoming.actual196_four_seventeen_zero_five_incoming";
  ck("Task46 complete current interface supplies the target",task46.full_public_types[previousName].includes("[2,8,10+2*a,6+5*a+2*b]") && task46.full_public_types[previousName].includes("Canonical (orbit 196 (k-1)) p W"));
  ck("Task46 separately held genuine origin",link.genuine_report_not_replayed===refs.task46_review.commit && priorReview.reviewed_commit===refs.task46_source.commit);
  ck("Task46 genuine full API and native-pending status",eq(priorReview.full_public_types,task46.full_public_types) && priorReview.status==="SOURCE_API_PASS_NATIVE_PENDING" && priorReview.native_acceptance===false);
  ck("Task46 never introduced as current Lean import",!imports.includes(link.module) && !/^import P196.Actual196NongrowthAdjacency/m.test(source));
  ck("bounded prior fourth-scalar consultation disclosed",dep.consultation.agent==="/root/native117_retry" && dep.consultation.scope.includes("Only the new fourth growing scalar"));
  const author=JSON.parse(texts.author_checks),receipt=JSON.parse(texts.author_receipt),manifest=JSON.parse(texts.author_manifest);
  ck("author98 separately attributed",author.checks_passed===98 && author.checks_failed===0 && author.native_acceptance===false);
  ck("current author source remains exact",receipt.source_origin===core && receipt.audit_origin===auditCore && receipt.source_unchanged===true && receipt.full_types_unchanged===true);
  ck("author actual audit-adapter identity",receipt.audit_adapter_core===auditCore && receipt.audit_adapter_tree==="ba999d523e02884ba5c7ba8610591517ef1b7232");
  ck("author98 returned evidence remains separate",receipt.returned_complete_runner_core.checks_passed===98 && receipt.returned_complete_runner_core.checks_failed===0);
  ck("author receipt numeric type/caller counts",receipt.raw_type_bytes===1923 && receipt.trimmed_type_bytes===1917 && receipt.caller_count===13 && receipt.explicit_imported_types===1);
  ck("author receipt native pending",receipt.native_acceptance===false && receipt.source_only===true && receipt.independent_whole_module_review==="PENDING");
  ck("chunked author manifest recorded but not executed",manifest.part_count===8 && manifest.input.bytes===378893 && manifest.source_origin===core && manifest.audit_origin===auditCore);
  for(const id of ["source","audit","api","dependency","research","author_manifest","author_checker","author_checks","current_binding","audit_repair"]){
    const ref=refs[id],row=receipt.full_current_files.find(r=>r.path===ref.path);
    ck("consumed whole author receipt pin "+id,!!row && eq(pin(row),pin(ref)));
  }
  ck("author checker correction is documentary",binding.author_checker_correction.initial_failed===1 && binding.author_checker_correction.source_or_audit_changed===false);
  for(const s of ['STANDARD = "p196-independent-source-api-review-v1"','require(values and all(value == expected_commit for value in values)','require(entry["path"] == target[role + "_origin_path"]','reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"','reviewed["full_expanded_audit_matches_public_type_byte_for_byte"] is True','type(reviewed["explicit_imported_types"]) is int'])ck("actual strict report adapter "+s,texts.adapter.includes(s));
  const failed=checks.filter(c=>!c.pass);
  return{schema:"p196-task47-independent-source-check-results-v1",reviewed_commit:core,audit_origin:auditCore,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,
    full_public_types:E.full_public_types,full_expanded_types:E.full_expanded_types,raw_public_types:E.raw_public_types,raw_expanded_types:E.raw_expanded_types,argument_order:E.argument_order,explicit_argument_counts:E.explicit_argument_counts,
    native_acceptance:false,scalar_census_executions:0,old_author_checker_executed:false,mathematical_review_method:"Complete proof/API inspection and direct symbolic reasoning. Prior fourth-cell consultation and Task46 review are disclosed; static reproduction authenticates evidence and does not replace Lean."};
}
function checkTask47Report(report,result,inputs,texts,H){
  const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r])),eps=Object.keys(result.full_public_types);
  ck("standard schema",report.schema==="p196-independent-source-api-review-v1");
  ck("native-pending source status",report.status==="SOURCE_API_PASS_NATIVE_PENDING" && report.native_acceptance===false);
  ck("exact module",report.module==="P196.Actual196NongrowthAdjacency.TwoEightTenTwelveIncoming");
  ck("exact endpoint order",eq(report.endpoints,eps));
  ck("actual reviewed snapshot",report.reviewed_commit===inputs.reviewed_commit);
  ck("zero failures and blockers",report.checks_failed===0 && result.checks_failed===0 && eq(report.blockers,[]));
  ck("current independent count",report.checks_passed===result.checks_passed);
  ck("numeric imported count",Number.isInteger(report.explicit_imported_types) && report.explicit_imported_types===1);
  ck("numeric full counts",report.full_type_count===1 && report.full_endpoint_count===1);
  ck("trimmed endpoint maps",report.source_review_representation==="standard-endpoint-maps-trimmed");
  ck("full audit equality",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("all declared "+key,eq(report[key],result[key]));
  for(const role of ["source","audit"]){const r=refs[role],e=report[role];
    for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"])if(alias in report)ck("exact commit-string alias "+alias,typeof report[alias]==="string" && report[alias]===r.commit);
    ck(role+" complete commit",e.commit===r.commit);ck(role+" complete path",e.path===r.path);
    ck(role+" complete byte count",e.bytes===r.bytes);ck(role+" complete SHA256",e.sha256===r.sha256);ck(role+" complete Git blob",e.git_blob===r.git_blob);
    ck(role+" literal body",eq(H(texts[role]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));
  }
  ck("author checks separately attributed",report.attributed_author_checks===98 && report.author_checks_replayed===false);
  ck("no scalar diagnostic replay",report.scalar_diagnostics_replayed===false);
  ck("reviewer donor participation explicit",report.reviewer_participation.includes("Task46") && report.reviewer_participation.includes("did not author Task47"));
  ck("fifteen substantive findings",report.findings.length===15 && report.findings.every(f=>f.status==="PASS" && f.explanation.length>100));
  ck("zero original/native/ref operations",eq(report.operations,{native_processes:0,accepted_proof_replays:0,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0}));
  const failed=checks.filter(c=>!c.pass);return{schema:"p196-task47-independent-report-contract-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,native_acceptance:false};
}

if(typeof module!=="undefined")module.exports={checkTask47Review,checkTask47Report};
