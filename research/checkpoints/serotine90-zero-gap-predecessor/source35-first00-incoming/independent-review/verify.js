"use strict";
function verifyFirst00IncomingIndependent(input) {
  const P = JSON.parse(input.author_input.raw);
  const U = Function(P.byte_utility.raw + ";return P196RawDataBytes;")();
  const checks=[];
  const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error("FAIL: "+name);};
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const idok=(s,id)=>equal(identity(s),id);
  const occurrences=(s,t)=>t?s.split(t).length-1:0;
  function stripComments(s) {
    let out="",depth=0,line=false,str=false,escape=false;
    for(let i=0;i<s.length;i++) {
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}
      if(c==='"'){str=true;out+=c;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      out+=c;
    }
    if(depth||str)throw Error("Unclosed Lean lexical boundary");
    return out;
  }
  const imports=s=>[...stripComments(s).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  function header(s,name) {
    const marker="theorem "+name+"\n";
    const at=s.indexOf(marker),end=s.indexOf(" := by",at);
    if(at<0||end<0||occurrences(s,marker)!==1)throw Error("Theorem boundary "+name);
    return s.slice(at,end);
  }
  function callerAndResult(h) {
    let depth=0,bracket=0;
    for(let i=h.indexOf("\n");i<h.length;i++){
      if(h[i]==="(")depth++;else if(h[i]===")")depth--;
      else if(h[i]==="[")bracket++;else if(h[i]==="]")bracket--;
      else if(h[i]===":"&&!depth&&!bracket)return {caller:h.slice(h.indexOf("\n"),i),result:h.slice(i+1)};
    } throw Error("Signature boundary");
  }
  function binders(caller){
    const rows=[];let depth=0,start=-1;
    for(let i=0;i<caller.length;i++){
      if(caller[i]==="("){if(depth===0)start=i+1;depth++;}
      if(caller[i]===")"){depth--;if(depth===0){const g=caller.slice(start,i),at=g.indexOf(":");if(at<0)throw Error("Binder type");const names=g.slice(0,at).trim().split(/\s+/);for(const name of names)rows.push({name,type:g.slice(at+1).trim()});}}
    }
    if(depth)throw Error("Binder balance");return rows;
  }
  const norm=s=>s.replace(/\s+/g," ").trim();
  function constructor(s,prefix) {
    const rows=s.split("\n").filter(l=>l.trim().startsWith(prefix));
    if(rows.length!==1)throw Error("Constructor boundary "+prefix);
    const line=rows[0];return line.slice(line.indexOf("⟨")+1,line.lastIndexOf("⟩")).split(",").map(x=>x.trim());
  }
  function stage(s,t){if(s.slice(t.position,t.position+t.old.length)!==t.old)throw Error("Literal inverse position");return s.slice(0,t.position)+t.new+s.slice(t.position+t.old.length);}
  check("independent input schema",input.schema==="p196-first00-incoming-independent-input-v1");
  check("whole author input authenticated",idok(input.author_input.raw,input.author_input.identity)&&input.author_input.identity.computed_git_blob==="418592e8dee08510c798a19f0ba6b09ce7633535");
  check("byte utility pinned",idok(P.byte_utility.raw,P.byte_utility.identity)&&P.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("author index authenticated",idok(input.author_index.raw,input.author_index.identity)&&input.author_index.identity.computed_git_blob==="1f2fac9b35463da0a628b0cdb7b1c8fff1c7c174");
  check("author executable authenticated",idok(input.author_verifier.raw,input.author_verifier.identity)&&input.author_verifier.identity.computed_git_blob==="b38d06c06c17f18411166e3e039c79a68b57ee7f");
  check("author result authenticated",idok(input.author_checks.raw,input.author_checks.identity)&&input.author_checks.identity.computed_git_blob==="e217dae7fa44dede5c7d1694d9a8f7eea3187454");
  const recorded=JSON.parse(input.author_checks.raw);
  check("author342 exact prior reproduction recorded",input.author_reproduction.status==="PASS_EXACT_ONCE"&&input.author_reproduction.checks===342&&equal(input.author_reproduction.identity,input.author_checks.identity)&&recorded.checks_passed===342&&recorded.failures===0);
  check("no author suite rerun inside independent verifier",input.operations.author_reproductions_before_this_verifier===1&&input.operations.author_reproductions_inside_this_verifier===0);
  const sources=new Map(P.sources.map(s=>[s.module,s])), bySha=new Map(P.sources.map(s=>[s.computed_git_blob,s]));
  check("54 unique complete source nodes",P.sources.length===54&&sources.size===54&&bySha.size===54);
  for(const s of P.sources){
    check("source identity "+s.module,idok(s.body,{bytes:s.bytes,computed_git_blob:s.computed_git_blob,sha256:s.sha256}));
    check("source import declaration "+s.module,equal(imports(s.body),s.imports));
  }
  const arts=new Map(P.artifacts.map(a=>[a.path,a]));
  check("seven unique final artifacts",P.artifacts.length===7&&arts.size===7);
  for(const a of P.artifacts)check("artifact identity "+a.role+" "+a.path,idok(a.body,a.identity));
  const artifact=role=>P.artifacts.find(a=>a.role===role);
  const api=JSON.parse(artifact("api").body),types=JSON.parse(artifact("types").body),closure=JSON.parse(artifact("closure").body);
  const gen=bySha.get("6a15c7442fd763eda6f36d9e4be8391eb83ba2dc").body;
  const actual=bySha.get("232dd69b574ef12e153fe33726964e8eb8386054").body;
  const parent=bySha.get("2223b362e1f991ccdac5739ddadc6d3596aa68c7").body;
  const triple=bySha.get("aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade").body;
  const donor=bySha.get("885a898e14b1b7fcb0216c70e3da2270712c9441").body;
  const foundation=bySha.get("8a865176625283648a8a20dd2411ed77670eb0a2").body;
  check("exact new2 endpoints full27",api.modules===2&&api.endpoints===2&&api.explicit_arguments===27&&equal(api.targets.map(t=>t.arity),[9,18]));
  check("selected target identities",equal(api.targets.map(t=>t.source.computed_git_blob),["6a15c7442fd763eda6f36d9e4be8391eb83ba2dc","232dd69b574ef12e153fe33726964e8eb8386054"]));
  check("selected literal full audits",equal(api.targets.map(t=>t.audit.computed_git_blob),["b4bd166fbaf4638c4f25be4b794745fb5877e0f0","45947b3ec0440a9e383e0519f954b5426ec3317b"]));
  for(let n=0;n<2;n++){
    const t=api.targets[n],s=sources.get(t.module).body,aud=arts.get(t.audit_path).body,name=t.endpoint.split(".").pop(),h=header(s,name),parts=callerAndResult(h),bs=binders(parts.caller);
    check("complete source public header "+t.module,h===t.full_public_header);
    check("explicit arguments independently parsed "+t.module,bs.length===t.arity&&equal(bs.map(x=>[x.name,norm(x.type)]),t.explicit_arguments.map(x=>[x.name,norm(x.type)])));
    check("full audit header substitution "+t.module,t.full_imported_header===h.replace("theorem "+name,"example")&&occurrences(aud,t.full_imported_header+" := by")===1);
    check("full audit application "+t.module,aud.includes("exact @"+t.endpoint+"\n    "+bs.map(x=>x.name).join(" ")));
    check("same exact source audit API pins "+t.module,idok(s,t.source)&&idok(aud,t.audit));
    check("full duplicate PublicTypes "+t.module,types.types[n].full_public_header===h&&types.types[n].full_imported_header===t.full_imported_header&&equal(types.types[n].explicit_arguments,t.explicit_arguments));
    check("exact printed public axioms request "+t.module,s.includes("#print axioms "+name)&&aud.includes("#print axioms "+t.endpoint));
    const code=stripComments(s);
    check("no new unchecked proof mechanism "+t.module,!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b/.test(code));
    check("literal selected options "+t.module,["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(z=>occurrences(s,z)===1));
    check("new target authority remains null "+t.module,t.native_result===null&&t.object===null&&t.base===null);
  }
  const gh=api.targets[0].full_public_header;
  check("generic caller retains actual width and complete edge",gh.includes("(hu : Admissible U u)")&&gh.includes("(hWidth : nextWidth u U = T)")&&gh.includes("(hEdge : ∀ i, i < T → nextColumns u U i = t i)")&&gh.includes("(hT : 7 ≤ T)"));
  check("no supplied nongrowth or center hypothesis",equal(api.targets[0].explicit_arguments.map(x=>x.name),["u","t","U","T","hu","hWidth","hEdge","hT","hHead"]));
  check("correct physical target seven coefficients",gh.includes("[t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [5,2,3,12,4,9,4]"));
  const helper=gen.slice(gen.indexOf("private theorem same_nongrowing_cell_balance"),gen.indexOf("\ntheorem five_two"));
  const donorHelper=donor.slice(donor.indexOf("private theorem same_nongrowing_cell_balance"),donor.indexOf("\ntheorem five_two"));
  const tripleHelper=triple.slice(triple.indexOf("private theorem same_nongrowing_cell_balance"),triple.indexOf("\ntheorem five_leading"));
  check("one literal helper from normalized885a and aba7",helper===donorHelper&&helper.trimEnd()===tripleHelper.trimEnd());
  check("helper uses accepted physical transition and emission",helper.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&helper.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG")&&helper.includes("have hIndex : U-1-i = U-(i+1) := by omega")&&helper.includes("rw [hIndex] at hHigh hEmit"));
  check("Foundation transition type retained",foundation.includes("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)")&&foundation.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
  check("Foundation emission type retained",foundation.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"));
  check("Foundation carries bounded at inclusive endpoint",foundation.includes("∀ i, i ≤ L → carry q i ≤ 1"));
  check("public triple supplier once, with exact seven caller inputs",occurrences(gen,"have hOld := five_leading_selected_triples_nongrowing")===1&&gen.includes("u t U T hu hWidth hEdge (by omega) ⟨h0, Or.inl ⟨h1,h2⟩⟩"));
  check("supplier width clock and physical nongrowth projections",gen.includes("have hUT := hOld.2.1")&&gen.includes("have hNG := hOld.2.2.1")&&gen.includes("have hUSeven : 7 ≤ U := by omega"));
  check("only matching2/3 triple retained",gen.includes("rcases hTrip with hA | hB | hC\n    · exact hA.2.2\n    · have hx := hB.1\n      omega\n    · have hx := hC.1\n      omega")&&triple.includes("(t 1 = 6 ∧ t 2 = 13")&&triple.includes("(t 1 = 6 ∧ t 2 = 18"));
  check("initial low/high cuts physical",gen.includes("[carry u 0,carry u 1,carry u 2,carry u 3] = [0,0,1,0]")&&gen.includes("[carry u U,carry u (U-1),carry u (U-2),carry u (U-3)] = [0,1,0,0]"));
  const cells=[
    {i:3,out:12,x:6,low:0,high:0,nextLow:0,nextHigh:0},
    {i:4,out:4,x:2,low:0,high:0,nextLow:0,nextHigh:0},
    {i:5,out:9,x:4,low:0,high:0,nextLow:0,nextHigh:1},
    {i:6,out:4,x:12,low:0,high:1,nextLow:1,nextHigh:0}
  ];
  for(const c of cells){
    const i=c.i,j=i+1;
    check("cell"+i+" physical room and bounded actual coefficients",gen.includes("have b"+i+" := hu.2.2.1 "+i+" (by omega)")&&gen.includes("same_nongrowing_cell_balance u U "+i+" hu (by omega) hNG"));
    check("cell"+i+" normalized lower recurrence",gen.includes("change carry u "+j+" = (u "+i+" + carry u "+i+") / 10 at hLow"+j));
    check("cell"+i+" normalized reflected recurrence",gen.includes("change carry u (U-"+i+") = (u "+i+" + carry u (U-"+j+")) / 10 at hHigh"+i));
    check("cell"+i+" normalized emission",gen.includes("change nextColumns u U "+i+" + 10 * (carry u "+j+" + carry u (U-"+i+")) =\n    2 * u "+i+" + carry u "+i+" + carry u (U-"+j+") at hEmit"+i));
    check("cell"+i+" complete bounded carries",gen.includes("carry_bounded u U hu.2.2.1 "+j+" (by omega)")&&gen.includes("carry_bounded u U hu.2.2.1 (U-"+j+") (Nat.sub_le U "+j+")"));
    check("cell"+i+" exact result conjunction",gen.includes("have hCell"+i+" : u "+i+" = "+c.x+" ∧ carry u "+j+" = "+c.nextLow+" ∧\n      carry u (U-"+j+") = "+c.nextHigh+" := by omega"));
    check("cell"+i+" fixed balance identity",c.nextLow===Math.floor((c.x+c.low)/10)&&c.high===Math.floor((c.x+c.nextHigh)/10)&&c.out+10*(c.nextLow+c.high)===2*c.x+c.low+c.nextHigh,{qualification:"Only four displayed fixed identities; no candidate scan or Lean execution."});
  }
  check("three complete generic lists,7/8/8",gh.includes("[2,11,1,6,2,4,12]")&&gh.includes("[0,0,1,0,0,0,0,1]")&&gh.includes("[0,1,0,0,0,0,1,0]")&&(gen.match(/congrArg \(fun xs : List Nat/g)||[]).length===12);
  const parentName="original88_retained_oldest_first_zero_profile",actualName="original88_retained_oldest_first_zero_incoming_profile";
  const ph=header(parent,parentName),ah=header(actual,actualName);
  check("actual original18 caller byte identical",callerAndResult(ph).caller===callerAndResult(ah).caller);
  const renamed=ph.replace("theorem "+parentName,"theorem "+actualName);
  let common=0;while(common<renamed.length&&renamed[common]===ah[common])common++;
  let suffix=0;while(suffix<renamed.length-common&&renamed[renamed.length-1-suffix]===ah[ah.length-1-suffix])suffix++;
  const oldMiddle=renamed.slice(common,renamed.length-suffix),extension=ah.slice(common,ah.length-suffix);
  check("entire old actual header survives single insertion",oldMiddle===""&&renamed.slice(0,common)+extension+renamed.slice(common)===ah);
  check("only three new same-z result conjuncts",extension.startsWith(" ∧\n")&&(extension.match(/ ∧/g)||[]).length===3&&extension.includes("[2,11,1,6,2,4,12]")&&extension.includes("[0,0,1,0,0,0,0,1]")&&extension.includes("[0,1,0,0,0,0,1,0]"));
  check("extension has no new existential row or hypothesis",!/∃|→|Canonical|orbit/.test(extension));
  const parentRet=constructor(parent,"exact ⟨hPrior, hAge, hFirst,"),newRet=constructor(actual,"exact ⟨hPrior, hAge, hFirst,");
  const prior=parentRet.slice(3),returned=newRet.slice(3);
  check("all188 selected parent terms preserved in order",prior.length===188&&equal(returned.slice(0,188),prior));
  check("new191 selected constructor appends only three lists",returned.length===191&&equal(returned.slice(188),["hZCoefficients","hZLowEight","hZHighEight"]));
  const extraction=constructor(actual,"obtain ⟨d, hRetained001");
  check("same188 terms destructured then returned",equal(extraction,prior));
  const witnesses=["d","p","e","f","q","v","V","a","b","c","h","i","u","U","z","Z"];
  check("all16 SAME witnesses unchanged",equal(api.parent.same_witnesses,witnesses)&&witnesses.every(w=>prior.filter(x=>x===w).length===1));
  check("parent public endpoint called once at original18 caller",occurrences(actual,"ZeroGapOriginal88OldestFirstZeroProfile."+parentName)===1&&actual.includes("t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne"));
  check("same actual z-to-u edge passed without reconstruction",actual.includes("(columnSum z Z) (columnSum u U) Z U\n    hRetained176 hRetained177 hRetained178 hRetained168 hUSeven"));
  check("retained z canonical time and width",ph.includes("Canonical (orbit 196 (t-23)) z Z")&&ph.includes("nextWidth (columnSum z Z) Z = U")&&ph.includes("(∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j)"));
  check("retained u canonical time and room",ph.includes("Canonical (orbit 196 (t-22)) u U")&&ph.includes("23 ≤ U ∧\n          7 ≤ U"));
  check("discarded duplicate clock facts explicitly unused",actual.includes("obtain ⟨_hZSeven, _hZU, _hzNG, hZCoefficients, hZLowEight, hZHighEight⟩ := hZAll"));
  check("new actual proof creates no replacement row",!/\b(choose|Classical\.choose|canonical_predecessor|numeric196_width_bounds)\b/.test(actual.slice(actual.indexOf(" := by",actual.indexOf("theorem "+actualName))+6)));
  check("complete inverse body authenticated",idok(P.inverse.raw,P.inverse.identity)&&P.inverse.identity.computed_git_blob==="e0f9f53575fb83e3e66e8559238277178d969f0e");
  const inv=JSON.parse(P.inverse.raw);
  check("seven complete file creations and five exact transforms",inv.creation_pairs.length===7&&inv.transforms.length===5);
  for(const p of inv.creation_pairs){
    check("creation both directions "+p.path,p.before===""&&idok(p.before,p.before_identity)&&idok(p.after,p.after_identity)&&stage(p.before,p.forward)===p.after&&stage(p.after,p.inverse)===p.before&&arts.get(p.path).body===p.after);
  }
  for(const t of inv.transforms)check("complete derivation both directions "+t.name,idok(t.before,t.before_identity)&&idok(t.after,t.after_identity)&&stage(t.before,t)===t.after&&stage(t.after,t.inverse)===t.before);
  check("helper literal inverse provenance",inv.literal_helper.complete_body===helper&&inv.literal_helper.modified===false&&inv.literal_helper.donor_source==="885a898e14b1b7fcb0216c70e3da2270712c9441");
  const init=inv.inherited_initial_segment;
  check("initial triple derivation one exact changed span",occurrences(init.before,init.exact_change.old)===1&&init.before.replace(init.exact_change.old,init.exact_change.new)===init.after&&donor.includes(init.before)&&gen.includes(init.after));
  check("header inverse starts at actual frozen parent",inv.transforms[0].before===ph&&inv.transforms[1].after===ah);
  check("constructor inverse binds actual exact tuples",equal(constructor(inv.transforms[4].before,"exact ⟨hPrior, hAge, hFirst,"),parentRet)&&equal(constructor(inv.transforms[4].after,"exact ⟨hPrior, hAge, hFirst,"),newRet));
  const derivedEdges=[];const ext=new Set();
  for(const s of P.sources)for(const im of imports(s.body)){if(sources.has(im))derivedEdges.push({from:s.module,to:im});else ext.add(im);}
  const edgeKey=e=>e.from+" -> "+e.to;
  check("full54/80 exact import closure",closure.node_count===54&&closure.edge_count===80&&closure.nodes.length===54&&derivedEdges.length===80&&equal(derivedEdges.map(edgeKey).sort(),closure.edges.map(edgeKey).sort()));
  check("only Std external import",equal([...ext].sort(),["Std"])&&equal(closure.external_imports,["Std"]));
  check("all closure nodes bind complete selected source identities",closure.nodes.every(n=>sources.has(n.module)&&idok(sources.get(n.module).body,n.source)&&equal(n.imports,imports(sources.get(n.module).body))));
  const order=new Map(closure.topological_order.map((m,i)=>[m,i]));
  check("topological order includes every exact node once",order.size===54&&closure.topological_order.length===54&&P.sources.every(s=>order.has(s.module))&&derivedEdges.every(e=>order.get(e.to)<order.get(e.from)));
  const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const im of imports(sources.get(m).body))if(sources.has(im))visit(im);}visit(api.targets[1].module);
  check("all closure nodes reachable from actual new root",seen.size===54&&closure.root===api.targets[1].module);
  check("pending aba7 status explicit",closure.owner82_nine.source_supplier==="aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade"&&closure.owner82_nine.status==="NATIVE_PENDING_UNTIL_ACTUAL_OWNER_ADMISSION"&&closure.owner82_nine.source_reuse_only===true);
  check("d4 and8297 exact selected overlays",equal(closure.effective_overlays.map(x=>[x.historical,x.selected]),[["85e756170d855889076d8d7137ebfc0e48f68d35","d4b6f559cc710bdebdbb065bafc4f58d2f9e10cd"],["33b56d8917311374d2ce15a77902f8bb61eccda6","829795348d9a806c05d88c48f8745f137b978ae3"]]));
  check("scoped d4 admission is not whole-graph acceptance",closure.effective_overlays[0].scoped_admission==="7d2790a5cc986ad20705531344f54bdf1f528904"&&closure.effective_overlays[0].publication_in_this_packet_is_source_selection_only===true&&closure.effective_overlays[1].native_result===null);
  for(const h of P.historical_source_versions)check("historical failed source retained "+h.module,idok(h.body,h.identity)&&closure.effective_overlays.some(o=>o.module===h.module&&o.historical===h.identity.computed_git_blob));
  check("no context-equivalence transfer",closure.providers_and_runtime_compatibility.includes("no Runtime36-to-R95 substitution"));
  check("source-only result and future authority null",api.status==="SOURCE_ONLY_UNCOMPILED"&&closure.status==="SOURCE_ONLY_UNCOMPILED"&&closure.runtime===null&&closure.base===null&&api.parent.new_caller_premises===0);
  check("review performs no native/provider/ref or proof replay",Object.values(input.operations).filter(v=>typeof v==="number").every(n=>n===0||n===1)&&input.operations.lean===0&&input.operations.provider_intake===0&&input.operations.ref_changes===0&&input.operations.accepted_proof_replay===0&&input.operations.new_enumeration===0);
  const authorIndex=JSON.parse(input.author_index.raw);
  check("author notes exact",idok(input.author_notes.raw,input.author_notes.identity)&&equal(input.author_notes.identity,authorIndex.notes));
  const publicationRaw=new Map(P.artifacts.map(a=>[a.identity.computed_git_blob,a.body]));
  for(const r of [input.author_input,input.author_verifier,input.author_checks,input.author_notes,{raw:P.inverse.raw,identity:P.inverse.identity}])publicationRaw.set(r.identity.computed_git_blob,r.raw);
  check("all12 publication bodies plus index authenticated",authorIndex.publication_rows.length===12&&authorIndex.publication_rows_excluding_this_index===12&&authorIndex.publication_rows.every(r=>publicationRaw.has(r.computed_git_blob)&&idok(publicationRaw.get(r.computed_git_blob),{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256})));
  check("final index source and interface selection exact",equal(authorIndex.sources.map(s=>s.source),api.targets.map(t=>t.source))&&equal(authorIndex.sources.map(s=>s.audit),api.targets.map(t=>t.audit))&&equal(authorIndex.api,artifact("api").identity)&&equal(authorIndex.types,artifact("types").identity)&&equal(authorIndex.closure,artifact("closure").identity));
  check("source-only author native fields stay null",["base","run","job","object","acceptance"].every(k=>authorIndex.native[k]===null)&&["new_execution","accepted_replay","provider_intake","ref_changes"].every(k=>authorIndex.native[k]===0));
  return {schema:"p196-first00-incoming-independent-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,failures:0,scope:{new_modules:2,full_endpoints:2,explicit_arguments:27,arities:[9,18],prior_selected_terms:188,selected_terms:191,same_witnesses:16,closure_nodes:54,closure_edges:80},corrections:[],qualification:"Independent mathematical/source/interface/inverse review. No Lean elaboration or kernel replay. The public aba7 dependency and these two new targets remain native pending. Four displayed balance identities are not a new enumeration.",checks};
}
