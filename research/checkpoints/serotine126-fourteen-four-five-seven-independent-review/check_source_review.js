function review(i,parse,pin,mapFields){
 const checks=[],add=(name,p)=>checks.push({name,pass:p===true});
 const s=i.source.content,a=i.audit.content,api=JSON.parse(i.docs["API_BINDINGS.json"].content);
 const ai=JSON.parse(i.docs["AUTHOR_INPUTS.json"].content),bindings=JSON.parse(i.docs["PROVIDER_BINDINGS.json"].content);
 const ds=parse(s),pub=ds.filter(d=>!d.private),d=pub[0],fqn=api.endpoints[0];
 const raw=d.header.slice(("theorem "+d.name).length),em=[...a.matchAll(/^example\b/gm)];
 const rawAudit=a.slice(em[0].index+7,a.indexOf(":=",em[0].index));
 function leadingArgs(t){
   let p=0,out=[];
   while(p<t.length){
     while(p<t.length&&/\s/.test(t[p]))p++;
     if(t[p]!=="(")break;
     const begin=++p;let depth=1;
     while(p<t.length&&depth){if(t[p]==="(")depth++;if(t[p]===")")depth--;p++;}
     if(depth)throw Error("Unbalanced binder");
     const block=t.slice(begin,p-1),j=block.indexOf(":");
     if(j<0)throw Error("Untyped binder");out.push(...block.slice(0,j).trim().split(/\s+/));
   }return out;
 }
 const args=leadingArgs(raw);
 for(const role of ["source","audit"]){
   const rec=i[role],claim=api[role],actual=pin(rec.content);
   for(const key of ["bytes","sha256","git_blob_sha1"])add(role+" complete "+key,actual[key]===rec[key]&&actual[key]===claim[key]);
   add(role+" paired origin",rec.commit===i.pair&&claim.commit===i.pair);
   add(role+" exact path",rec.path===claim.path);
   add(role+" fetched Git identity",rec.api_git_blob===actual.git_blob_sha1&&claim.git_blob===claim.git_blob_sha1);
 }
 add("one public declaration and no private declarations",ds.length===1&&pub.length===1&&d.kind==="theorem");
 add("sole endpoint identity",api.endpoints.length===1&&fqn===api.module+"."+d.name&&d.name==="actual196_fourteen_four_five_seven_predecessor_profile");
 add("exact two provider imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(bindings.providers.map(p=>"import "+p.module)));
 add("API imports match actual source",JSON.stringify(api.imports)===JSON.stringify(bindings.providers.map(p=>p.module)));
 add("single namespace",JSON.stringify(s.match(/^namespace .+$/gm))===JSON.stringify(["namespace "+api.module])&&s.endsWith("end "+api.module+"\n"));
 add("exact four source options",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
 add("no proof escape or scalar code",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b|sorryAx|#eval|run_elab|NgCell|GrowingHead/.test(s));
 add("source axiom query inside namespace",JSON.stringify(s.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms "+fqn])&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
 add("audit sole import and full1 query",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+api.module])&&JSON.stringify(a.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms "+fqn]));
 add("one complete imported example",em.length===1);
 add("raw public audit type equality",raw===rawAudit);
 add("literal API raw source map",api.raw_public_types[fqn]===raw);
 add("literal API raw audit map",api.raw_expanded_types[fqn]===rawAudit);
 add("literal API complete source map",api.full_public_types[fqn]===raw.trim());
 add("literal API complete audit map",api.full_expanded_types[fqn]===rawAudit.trim());
 add("exact raw and trimmed sizes",pin(raw).bytes===5443&&pin(raw.trim()).bytes===5437);
 add("complete thirteen caller frame",args.length===13&&JSON.stringify(args)===JSON.stringify(["k","W","a","b","d","hk","hcanon","hW","hab","hbb","h0","h1","h2"]));
 add("API thirteen caller frame",api.explicit_argument_counts[fqn]===13&&JSON.stringify(api.argument_order[fqn])===JSON.stringify(args));
 const auditProof=a.slice(a.indexOf(":=",em[0].index)+2,a.indexOf("#print axioms")).replace(/\s+/g," ").trim();
 add("audit exact full FQN application",auditProof==="by exact "+fqn+" "+args.join(" "));
 add("source original canonical caller",raw.includes("(hcanon : Canonical (orbit 196 k) d W)"));
 add("explicit k7 W5 and both bits",["(hk : 7 ≤ k)","(hW : 5 ≤ W)","(hab : a ≤ 1)","(hbb : b ≤ 1)"].every(x=>raw.includes(x)));
 add("selected a retained b derived width8",raw.includes("a = 1 ∧ b ≤ 1 ∧ 8 ≤ W"));
 const providerHeaders=[];
 for(let n=0;n<ai.providers.length;n++){
   const p=ai.providers[n],b=bindings.providers[n],label=n===0?"FiveNine":"Sixteen";
   const expected=i.known_provider_pins[n===0?"FiveNineNine":"SixteenNine"];
   for(const role of ["source","audit","review"]){
     const rec=p[role],computed=pin(rec.content);
     const claimed=role==="review"?b.genuine_source_review:b[role];
     add(label+" "+role+" complete stored pin",computed.bytes===rec.pin.bytes&&computed.sha256===rec.pin.sha256&&computed.git_blob_sha1===rec.pin.git_blob);
     add(label+" "+role+" documentary origin",rec.commit===claimed.commit&&rec.path===claimed.path&&computed.bytes===claimed.bytes&&computed.sha256===claimed.sha256&&computed.git_blob_sha1===claimed.git_blob_sha1);
   }
   add(label+" source matches previously retained actual bytes",pin(p.source.content).sha256===expected.sha256&&pin(p.source.content).git_blob_sha1===expected.git_blob_sha1);
   const decl=parse(p.source.content).find(q=>p.endpoint.endsWith("."+q.name));
   const type=decl.header.slice(("theorem "+decl.name).length).trim();
   providerHeaders.push(decl.header);
   add(label+" actual full public type",type===p.full_type&&type===b.full_public_type);
   add(label+" cached independently read header",decl.header===i.independently_read_provider_public_headers[n].header);
   const peer=JSON.parse(p.review.content);
   add(label+" genuine standard peer",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0);
   add(label+" genuine peer exact pair",peer.reviewed_commit===p.expected_pair&&peer.source.commit===p.source.commit&&peer.audit.commit===p.audit.commit);
   add(label+" genuine peer complete type",peer.full_public_types[p.endpoint]===type&&peer.full_expanded_types[p.endpoint]===type);
   add(label+" genuine peer actual role pins",peer.source.sha256===pin(p.source.content).sha256&&peer.audit.sha256===pin(p.audit.content).sha256);
   add(label+" current application occurs once",d.body.split(p.endpoint.split(".").slice(-2).join(".")).length===2);
   add(label+" exact documented application",d.body.includes(b.application));
 }
 add("both genuine report pins match retained independent handoffs",pin(ai.providers[0].review.content).sha256===i.known_provider_pins.FiveNinePeer.sha256&&pin(ai.providers[1].review.content).sha256===i.known_provider_pins.SixteenPeer.sha256);
 add("SAME p2 used at shifted time",d.body.includes("(k-2) (W-1) (2+5*b) p2 (by omega) hc2 hInnerW (by omega) hp20 hp21 hp22"));
 add("first original canonical application exact",d.body.includes("k W a b d (by omega) hcanon hW hab hbb h0 h1 h2"));
 add("three SAME prefix projections",["(List.cons.inj hprefix2).1","(List.cons.inj (List.cons.inj hprefix2).2).1","(List.cons.inj (List.cons.inj (List.cons.inj hprefix2).2).2).1"].every(x=>d.body.includes(x)));
 add("width guard from original hW6",d.body.includes("Nat.le_trans (by decide : 4 ≤ 5) (Nat.sub_le_sub_right hW6 1)"));
 add("derived external W8",d.body.includes("have hW8 : 8 ≤ W := by omega"));
 for(let n=3;n<=7;n++){
   add("actual time rewrite for row"+n,d.body.includes("have htime"+n+" : (k-2)-"+(n-2)+" = k-"+n+" := by omega")&&d.body.includes("rw [htime"+n+"] at hc"+n));
 }
 add("final width identity explicit",d.body.includes("have hwidthFinal : (W-1)-1 = W-2 := by omega"));
 add("all eight final-row facts rewritten",d.body.includes("simp only [hwidthFinal] at hc7 had7 hclock7 hwidth7 hjoin7 hprefix7 hlow7 hhigh7"));
 const mapping=mapFields(d.header,providerHeaders[0],providerHeaders[1]);
 add("provider field inventory16+40=56",mapping.first_count===16&&mapping.second_count===40&&mapping.current_count===56);
 for(const f of mapping.fields)add("row"+f.row+" "+f.field_type+" exact provider transport",f.equal);
 const base=["haOne","hbb","hW8","p1","p2","p3","p4","p5","p6","p7","hFirst","hLast","hFirstBound","hLastBound"];
 const rowPrefixes=["hc","had","hclock","hwidth","hjoin","hprefix","hlow","hhigh"];
 const expectedTuple=base.concat(Array.from({length:7},(_,n)=>rowPrefixes.map(q=>q+(n+1))).flat());
 const exactTuple=d.body.slice(d.body.lastIndexOf("exact ⟨")+7,d.body.lastIndexOf("⟩")).split(",").map(x=>x.trim());
 add("exact final constructor all70 components",JSON.stringify(exactTuple)===JSON.stringify(expectedTuple));
 add("fourteen actual carry arrays retained",mapping.fields.filter(f=>f.field_type==="low_cuts"||f.field_type==="reflected_cuts").length===14);
 add("both returned high-bit bounds",raw.includes("hFirst ≤ 1 ∧ hLast ≤ 1"));
 const nat=ai.core_nat_basic;
 add("Core Nat exact full source",pin(nat.content).git_blob_sha1==="fe519d6077d7aba9089af05a9b0eda43005e1f1f"&&nat.commit_or_tag==="v4.19.0");
 add("Core subtraction monotonicity exact API",nat.content.includes("protected theorem sub_le_sub_right {n m : Nat} (h : n ≤ m) : ∀ k, n - k ≤ m - k"));
 const saved=ai.saved_provider_acceptance,receipt=JSON.parse(saved.content),module=ai.providers[0].module;
 const p=pin(saved.content),known=i.known_saved_receipt_pin;
 add("saved original receipt exact complete bytes",p.bytes===known.bytes&&p.sha256===known.sha256&&p.git_blob_sha1===known.git_blob_sha1&&saved.reported_git===known.git_blob_sha1);
 add("saved original identity",saved.commit==="6cf124d4f520050f9b9ee4775b26fe5dc6cf4376"&&receipt.identity.run_id===51978201218&&receipt.identity.job_id===160708341596&&receipt.identity.head==="d9e88079dab5227496c6b6d4f5de5edb4e7d059f");
 add("saved original transcript accepted status",receipt.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&receipt.checks_failed===0&&receipt.transcript_valid===true);
 const accepted=receipt.accepted.find(q=>q.module===module),stages=receipt.stages.filter(q=>q.module===module);
 add("accepted Five source exact current pair bytes",accepted.source_sha256===pin(ai.providers[0].source.content).sha256&&accepted.source_bytes===30981);
 add("accepted full2 includes selected public provider",accepted.explicit_imported_types===2&&accepted.endpoints.includes(ai.providers[0].endpoint));
 add("accepted selected endpoint allowed axioms",JSON.stringify(accepted.observed_axioms[ai.providers[0].endpoint].slice().sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"].sort()));
 add("three original accepted stage names",JSON.stringify(stages.map(q=>q.name))===JSON.stringify(["04-compile","04-replay","04-audit"]));
 for(const st of stages){
   add(st.name+" PASS source binding",st.status==="PASS"&&st.returncode===0&&st.source_hashes_before[module]===accepted.source_sha256&&st.source_hashes_after[module]===accepted.source_sha256);
   add(st.name+" unchanged accepted object after stage",JSON.stringify(st.object_hashes_after[module])===JSON.stringify(accepted.object)&&(st.kind==="compile"||JSON.stringify(st.object_hashes_before[module])===JSON.stringify(accepted.object)));
 }
 add("saved acceptance no old proof rebuild or replay",accepted.old_module_builds===0&&accepted.old_module_replays===0);
 add("doc Five acceptance matches actual saved record",JSON.stringify(JSON.parse(i.docs["CURRENT_PROVIDER_STATUS.json"].content).accepted)===JSON.stringify(accepted));
 add("Sixteen and current composition remain native pending",bindings.providers[1].current_native_status==="SOURCE_API_PASS_NATIVE_PENDING"&&api.native_acceptance===false);
 const assembly=JSON.parse(i.docs["SOURCE_ASSEMBLY.json"].content);
 add("whole source reconstruction exact",assembly.components.map(q=>q.text).join("")===s&&assembly.copied_private_declarations===0&&assembly.new_scalar_proofs===0);
 for(const [name,rec]of Object.entries(i.docs)){
   const q=pin(rec.content),e=i.directory.find(x=>x.name===name);
   add(name+" complete file identity",!!e&&q.bytes===e.size&&q.git_blob_sha1===e.sha&&rec.api_git_blob===e.sha);
 }
 add("author exact candidate source and audit",ai.source===s&&ai.audit===a&&ai.raw_type===raw);
 add("author fields match independent extraction",JSON.stringify(ai.fields)===JSON.stringify(mapping.fields.map(f=>f.actual)));
 const ac=JSON.parse(i.docs["AUTHOR_CHECKS.json"].content);
 add("author119+13 separately recorded",ac.source_api_checks===119&&ac.saved_provider_receipt_checks===13&&ac.checks_passed===132&&ac.checks_failed===0);
 add("sixteen documentary additions only",i.comparisons[0].files.length===16&&i.comparisons[0].files.every(f=>f.status==="added"&&!f.filename.includes("/sources/")));
 add("candidate receipt-only final",i.comparisons[1].files.length===1&&i.comparisons[1].files[0].filename===i.prefix+"/PUBLICATION_READBACK.json"&&i.comparisons[1].files[0].status==="added");
 add("source/API scope preserves all action limits",Object.values(i.review_scope).every(v=>v===0));
 return {schema:"p196-r126-pure-seven-independent-source-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
 full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:rawAudit.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:rawAudit},
 explicit_argument_counts:{[fqn]:args.length},argument_order:{[fqn]:args},field_mapping:mapping,
 source_changed:false,native_actions:0,scalar_census_invocations:0,original_endpoint_actions:0};
}
