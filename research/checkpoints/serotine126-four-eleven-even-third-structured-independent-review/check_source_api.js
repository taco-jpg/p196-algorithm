function checkFourEvenStructured(C,H) {
 const checks=[]; const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const q=H(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1);};
 const F=C.files,I=C.author_inputs,A=JSON.parse(F["API_BINDINGS.json"]),D=JSON.parse(F["SOURCE_REPAIR_DELTA.json"]),B=JSON.parse(F["FINAL_BINDING_DELTA.json"]),N=JSON.parse(F["NATIVE_FAILURE_AND_CUSTODY.json"]),S=JSON.parse(F["SOURCE_STATUS.json"]);
 const module="P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile",endpoint=module+".actual196_four_eleven_even_third_incoming_profile",sn="sources/FourElevenEvenThirdIncomingProfile.lean.txt",an="sources/ImportedAudit.lean.txt";
 const source=F[sn],audit=F[an],before=I.records.before_source.content;
 function declarations(text){
  const ms=[...text.matchAll(/^(private\s+)?(def|theorem|lemma)\s+([A-Za-z_][A-Za-z_0-9']*)/gm)];
  return ms.map((m,i)=>{const nameEnd=m.index+m[0].length,assignment=text.indexOf(":=",nameEnd),next=ms[i+1]?.index??text.length;
   const tail=text.slice(assignment+2,next),endMark=tail.search(/^(?:#print axioms\b|end\b)/m),end=endMark<0?next:assignment+2+endMark;
   if(assignment<0||assignment>=next)throw Error("Malformed declaration "+m[3]);
   return{name:m[3],private:!!m[1],kind:m[2],raw:text.slice(nameEnd,assignment),body:text.slice(assignment+2,end),whole:text.slice(m.index,end),start:m.index,end};});
 }
 const oldDs=declarations(before),newDs=declarations(source),om=Object.fromEntries(oldDs.map(x=>[x.name,x])),nm=Object.fromEntries(newDs.map(x=>[x.name,x]));
 const pub=newDs.filter(x=>!x.private),p=nm.actual196_four_eleven_even_third_incoming_profile;
 const examples=[...audit.matchAll(/^example\b/gm)];
 const rawAudit=examples.length===1?audit.slice(examples[0].index+7,audit.indexOf(":=",examples[0].index)):"";
 const bodyAudit=examples.length===1?audit.slice(audit.indexOf(":=",examples[0].index)+2,audit.indexOf("\n#print axioms",examples[0].index)).trim():"";
 const args=[]; let idx=0,raw=p.raw;
 while(idx<raw.length){while(/\s/.test(raw[idx]||""))idx++;if(raw[idx]!=="(")break;let dep=1,j=idx+1,colon=-1;for(;j<raw.length&&dep;j++){if(raw[j]==="(")dep++;else if(raw[j]===")")dep--;else if(raw[j]===":"&&dep===1&&colon<0)colon=j;}if(dep||colon<0)throw Error("Malformed binder");args.push(...raw.slice(idx+1,colon).trim().split(/\s+/));idx=j;}
 const allReads=[...C.reads,...C.core_reads,...C.origin_reads];
 ck("complete current text count",C.reads.length===31,"31 full final source/document texts");
 ck("complete beforeimage/core-pair count",C.core_reads.length===4,"Two modified documentary beforeimages plus exact core source/audit");
 ck("fresh original UTF8 record count",C.origin_reads.length===6,"Measured source, literal audit, prior genuine report and three saved failure documents");
 for(const [i,r] of allReads.entries()){
  const q=H(r.content),e=r.binding.entry;
  ck("read "+i+" full path/blob binding",e.type==="blob"&&e.mode==="100644"&&q.bytes===e.size&&q.git_blob===e.sha,r.binding.commit+":"+r.binding.path);
  const chain=r.binding.parents;
  ck("read "+i+" complete Git path chain",Array.isArray(chain)&&chain.length>0&&chain[chain.length-1].entry.sha===e.sha&&chain.map(x=>x.entry.path).join("/")===r.binding.path&&chain.slice(0,-1).every((x,j)=>x.entry.type==="tree"&&x.entry.sha===chain[j+1].tree),{path:r.binding.path,levels:chain.length});
 }
 ck("actual core metadata",C.core_metadata.sha===C.core&&C.core_metadata.tree.sha==="18878a450305eb9dc658294361e1e94efa4483ae",C.core);
 ck("actual core sole measured-retirement parent",eq(C.core_metadata.parents.map(x=>x.sha),["f06e259953c211cb32c4fdd0667a953c95c76665"]),C.core_metadata.parents.map(x=>x.sha));
 ck("actual final metadata",C.final_metadata.sha===C.final&&C.final_metadata.tree.sha==="1fc37550af5784e216af8fad2ea448bf776ff2d4",C.final);
 ck("actual final sole core parent",eq(C.final_metadata.parents.map(x=>x.sha),[C.core]),C.final_metadata.parents.map(x=>x.sha));
 ck("measured retirement actual parent",C.base_metadata.sha==="f06e259953c211cb32c4fdd0667a953c95c76665"&&eq(C.base_metadata.parents.map(x=>x.sha),["121280a017c000da4cc4aa285994e7838b57d05e"]),C.base_metadata.tree.sha);
 ck("core exactly 27 source-author additions",C.core_delta.length===27&&C.core_delta.every(x=>x.status==="added"&&x.path.startsWith(C.prefix+"/")),{count:C.core_delta.length});
 ck("final exactly six documentary paths",C.final_delta.length===6&&C.final_delta.filter(x=>x.status==="added").length===4&&C.final_delta.filter(x=>x.status==="modified").length===2&&!C.final_delta.some(x=>x.path.includes("/sources/")),{paths:C.final_delta.map(x=>x.path)});
 ck("final current file set matches actual two publication deltas",eq([...new Set([...C.core_delta,...C.final_delta].map(x=>x.path))].sort(),C.reads.map(x=>x.binding.path).sort()),"31 current paths");
 for(const [role,rec] of Object.entries(I.records)){
  const r=C.origin_reads.find(x=>x.role===role);
  ck("original "+role+" complete input equality",!!r&&r.content===rec.content&&r.binding.commit===rec.commit&&r.binding.path===rec.path,rec.commit+":"+rec.path);
  ck("original "+role+" exact three pins",pin(rec.content,rec),{bytes:rec.bytes,git_blob:rec.git_blob,sha256:rec.sha256});
 }
 for(const name of [sn,an]){
  const r=C.core_reads.find(x=>x.name===name);
  ck("core/final unchanged "+name,!!r&&r.content===F[name]&&r.binding.commit===C.core,H(F[name]));
 }
 ck("source exact 21431-byte current pin",pin(source,{bytes:21431,git_blob:"4bc65e3223e646bb069aa937be7a94ed8b9c36f8",sha256:"7a2b3e4b881f16d7a720a56841a420c19ff66dd6dbd576c21dfcaac9026d00ab"}),H(source));
 ck("audit exact unchanged 3465-byte pin",pin(audit,{bytes:3465,git_blob:"c3ec913f781262975aee59c6d45ff577f34aa550",sha256:"8482198719cdc604649a5e90fca459287f7e2be6affd2a2ad80dee34068c2a81"}),H(audit));
 ck("audit literal measured equality",audit===I.records.audit.content,"No audit/type/caller/options delta");
 ck("one exact old private frame",before.split(D.whole_before).length===2&&om.growing_four_even_third.whole===D.whole_before,H(D.whole_before));
 ck("one exact new private frame",source.split(D.whole_after).length===2&&nm.growing_four_even_third.whole===D.whole_after,H(D.whole_after));
 ck("whole forward repair equality",before.replace(D.whole_before,D.whole_after)===source,"Exactly one private declaration frame");
 ck("whole inverse restoration equality",source.replace(D.whole_after,D.whole_before)===before,"Restores entire measured 20206-byte source");
 ck("exact 1225-byte source delta",H(source).bytes-H(before).bytes===1225&&D.delta_bytes===1225,{before:H(before).bytes,after:H(source).bytes});
 ck("17 declaration identities",oldDs.length===17&&newDs.length===17&&eq(oldDs.map(x=>[x.name,x.private,x.kind]),newDs.map(x=>[x.name,x.private,x.kind])),newDs.map(x=>x.name));
 for(const d of newDs){
  ck("unchanged type "+d.name,om[d.name].raw===d.raw,H(d.raw));
  if(d.name!=="growing_four_even_third")ck("unchanged complete declaration "+d.name,om[d.name].whole===d.whole,H(d.whole));
 }
 ck("single public endpoint",pub.length===1&&p.name==="actual196_four_eleven_even_third_incoming_profile",pub.map(x=>x.name));
 ck("full literal public/audit equality",examples.length===1&&p.raw===rawAudit,{public:H(p.raw),audit:H(rawAudit)});
 ck("raw/trimmed type exact lengths",H(p.raw).bytes===2911&&H(p.raw.trim()).bytes===2905,{raw:H(p.raw).bytes,trim:H(p.raw.trim()).bytes});
 const expectedArgs=["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"];
 ck("all 13 explicit callers retained",eq(args,expectedArgs),args);
 ck("audit exact explicit application",bodyAudit==="by\n  exact "+endpoint+" "+expectedArgs.join(" "),bodyAudit);
 ck("audit endpoint axiom request",audit.includes("#print axioms "+endpoint),"Text request only; no observed native axioms");
 ck("API exact source/audit origins",A.source_origin===C.core&&A.audit_origin===C.core,{source:A.source_origin,audit:A.audit_origin});
 ck("API full count and endpoints",A.full_type_count===1&&A.explicit_imported_types===1&&eq(A.endpoints,[endpoint])&&A.module===module,A.endpoints);
 ck("API actual source pins",pin(source,A.source)&&A.source.path===C.prefix+"/"+sn,A.source);
 ck("API actual audit pins",pin(audit,A.audit)&&A.audit.path===C.prefix+"/"+an,A.audit);
 ck("API complete raw maps",A.raw_public_types[endpoint]===p.raw&&A.raw_expanded_types[endpoint]===rawAudit,"All 2911 bytes");
 ck("API complete trimmed maps",A.full_public_types[endpoint]===p.raw.trim()&&A.full_expanded_types[endpoint]===rawAudit.trim(),"All 2905 bytes");
 ck("API exact callers and counts",eq(A.argument_order[endpoint],expectedArgs)&&A.explicit_argument_counts[endpoint]===13&&A.raw_type_bytes===2911&&A.trimmed_type_bytes===2905,A.argument_order[endpoint]);
 const imports=t=>[...t.matchAll(/^import (.+)$/gm)].map(m=>m[1]),options=t=>[...t.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 ck("Foundation-only source import",eq(imports(source),["P196.Foundations.LychrelDigitSums"])&&eq(imports(source),imports(before)),imports(source));
 ck("audit imports exact candidate module",eq(imports(audit),[module]),imports(audit));
 ck("unchanged source option list",eq(options(source),options(before)),options(source));
 for(const [role,t] of [["source",source],["audit",audit]]){
  ck(role+" explicit importer namespaces",t.includes("open DecimalDigits FoldedDecimal Lychrel196"),"All unqualified APIs in scope");
  ck(role+" strict autoImplicit",/^set_option autoImplicit false$/m.test(t),"No added implicit inputs");
  ck(role+" strict async",/^set_option Elab\.async false$/m.test(t),"Sequential elaboration");
  ck(role+" unchanged resource options",/^set_option maxRecDepth 100000$/m.test(t)&&/^set_option maxHeartbeats 4000000$/m.test(t),"Original resource options retained");
  ck(role+" no sorry/admit/native_decide",!/\b(?:sorry|admit|native_decide)\b/.test(t),"Source syntax inspection only");
 }
 const nbody=nm.growing_four_even_third.body;
 const expectedLines=[
 "have hlowEq : (x+u)%10 + 10*l = x+u := by omega",
 "have hbackLo : 10*v ≤ x+t := by omega",
 "have hbackHi : x+t < 10*v+10 := by omega",
 "have hbCases : b = 0 ∨ b = 1 := by omega",
 "have huCases : u = 0 ∨ u = 1 := by omega",
 "have hvCases : v = 0 ∨ v = 1 := by omega",
 "have hres : (7+v)%10 = 7+v := by omega",
 "have hres : (16+v)%10 = 6+v := by omega",
 "have hres : (18+v)%10 = 8+v := by omega",
 "have he : 5+2*c = x%10+(7+v) := by",
 "have he : 5+2*c = (x+1)%10+(6+v) := by",
 "have he : 10+2*c = (x+1)%10+(8+v) := by",
 "have hlv : l = v := by omega",
 "have hx : x = 1+2*c+9*v := by omega",
 "exact Or.inl ⟨rfl,hc1,Or.inl ⟨rfl,hv0,hx0,hl0⟩⟩",
 "exact Or.inl ⟨rfl,hc1,Or.inr (Or.inl ⟨rfl,rfl,hx0,hl0⟩)⟩",
 "exact Or.inl ⟨rfl,hc1,Or.inr (Or.inr ⟨rfl,rfl,hx9,hl1,ht1⟩)⟩",
 "exact Or.inr ⟨rfl,rfl,hx,hlv⟩"
 ];
 for(const [j,s]of expectedLines.entries())ck("inspected structural proof frame "+(j+1),nbody.includes(s),s);
 ck("four explicit constructor leaves",(nbody.match(/^\s+exact Or\./gm)||[]).length===4,"Three left-arm leaves and one right-arm family");
 ck("three localized output normalizations",(nbody.match(/simpa only \[Nat\.zero_add, Nat\.add_zero, Nat\.reduceMul,\s+Nat\.reduceAdd, hres\] using _hout/g)||[]).length===3,"Each uses the original correlated output hypothesis");
 ck("no product tactic/simp_all in changed body",!nbody.includes("<;>")&&!/\bsimp_all\b/.test(nbody),"No change to scalar statement or resource limits");
 ck("bit premises retained",["_hx : x ≤ 18","_hl : l ≤ 1","hu : u ≤ 1","_hv : v ≤ 1","_ht : t ≤ 1","hb : b ≤ 1","hc : c ≤ 1","_hbu : b ≤ u"].every(x=>nm.growing_four_even_third.raw.includes(x)),"All bounds used in symbolic argument remain explicit");
 const prior=JSON.parse(I.records.prior_genuine.content),result=JSON.parse(I.records.saved_result.content),latches=JSON.parse(I.records.saved_latches.content);
 ck("historical genuine prior source identity",prior.source.sha256===H(before).sha256&&prior.source.bytes===H(before).bytes,prior.source);
 ck("historical genuine audit identity",prior.audit.sha256===H(audit).sha256&&prior.audit.bytes===H(audit).bytes,prior.audit);
 ck("historical genuine public full map unchanged",prior.full_public_types[endpoint]===p.raw.trim()&&prior.full_expanded_types[endpoint]===rawAudit.trim(),"No new public theorem claim");
 ck("historical source review not native acceptance",prior.native_acceptance===false&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING",prior.status);
 ck("saved result valid partial native outcome",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.checks_passed===1277&&result.checks_failed===0&&result.transcript_valid===true,{status:result.status,checks:result.checks_passed});
 ck("saved acceptance partition 12 modules/13 endpoints",result.accepted_module_count===12&&result.accepted_endpoint_count===13&&result.partition.accepted.length===12&&!result.partition.accepted.includes(module),result.partition);
 ck("only FourEven failed with no unattempted targets",eq(result.failed_stages,["13-compile"])&&eq(result.partition.failed,[module])&&result.partition.unattempted.length===0&&result.partition.incomplete_unaccepted.length===0,result.failed_stages);
 const fail=result.stages.find(x=>x.name==="13-compile");
 ck("measured failure -6 without produced object",fail&&fail.status==="FAILED"&&fail.returncode===-6&&fail.object_hashes_before[module]===null&&fail.object_hashes_after[module]===null,{returncode:fail?.returncode});
 ck("measured old source identity before/after",fail.source_hashes_before[module]===H(before).sha256&&fail.source_hashes_after[module]===H(before).sha256,H(before));
 ck("original terminal latch CLOSED exactly once",latches.terminal.state==="CLOSED"&&latches.terminal.count===1,{head:latches.terminal.head,run:latches.terminal.run_id,job:latches.terminal.job_id});
 ck("original parser latch CLOSED exactly once",latches.parser.state==="CLOSED"&&latches.parser.count===1&&latches.parser.checks_passed===1277&&latches.parser.checks_failed===0,latches.parser);
 ck("all artifact payloads remain UNREAD0",latches.artifact_payloads.length===3&&latches.artifact_payloads.every(x=>x.state==="UNREAD"&&x.requests===0),latches.artifact_payloads);
 ck("accepted exclusions preserved",eq(latches.accepted_modules_excluded_from_future_recompilation,result.partition.accepted)&&eq(JSON.parse(F["AUTHOR_SCOPE.json"]).accepted_modules,result.partition.accepted),"All twelve accepted modules excluded from recompilation");
 ck("failure cause/location explicitly qualified",N.diagnosis.measured_location===null&&N.diagnosis.native_acceptance===false&&N.diagnosis.lean_parse_verified===false&&N.diagnosis.causal_qualification.includes("does not identify a declaration"),N.diagnosis);
 ck("current source status pending",S.current_native_acceptance===false&&S.source_origin===C.core&&S.audit_origin===C.core&&A.native_acceptance===false&&A.lean_parse_verified===false,S.status);
 ck("two complete documentary binding frames",B.frames.length===2&&eq(B.frames.map(x=>x.path).sort(),["API_BINDINGS.json","SOURCE_STATUS.json"]),B.frames.map(x=>x.path));
 for(const frame of B.frames){
  const old=C.core_reads.find(x=>x.name===frame.path);
  ck("binding complete before/after "+frame.path,old&&old.content===frame.before&&F[frame.path]===frame.after&&pin(frame.before,frame.before_pin)&&pin(frame.after,frame.after_pin),frame.leaf_changes);
 }
 ck("binding changes no executable/input/checker",B.source_bytes_changed===0&&B.audit_bytes_changed===0&&B.checker_bytes_changed===0&&B.input_bytes_changed===0,"Only actual-origin documentary binding");
 const manifest=JSON.parse(F["AUTHOR_INPUTS_MANIFEST.json"]);
 const inputText=manifest.parts.map(x=>F[x.path||x.name]).join("");
 ck("nine complete author input parts",manifest.parts.length===9&&pin(inputText,manifest.whole)&&eq(JSON.parse(inputText),I),manifest.whole);
 ck("exact author 153-check returned reproduction",C.author_reproduction.checks_passed===153&&C.author_reproduction.checks_failed===0&&C.author_reproduction.serialized_report_exact===true&&C.author_reproduction.proof_execution===false,C.author_reproduction);
 const author=JSON.parse(F["AUTHOR_CHECKS.json"]);
 ck("published author report 153/0",author.checks_passed===153&&author.checks_failed===0,{checks_passed:author.checks_passed,checks_failed:author.checks_failed});
 ck("source author and historical contribution disclosed",C.reviewer_qualification.current_author==="Incoming / incoming_repair_gate"&&C.reviewer_qualification.prior_contribution.includes("simp_all")&&C.reviewer_qualification.prior_contribution.includes("current four-branch private proof"),C.reviewer_qualification.prior_contribution);
 for(const [k,v]of Object.entries(JSON.parse(F["AUTHOR_SCOPE.json"]).operations))ck("author operation boundary "+k,v===0,v);
 ck("review no Lean/native/original/census/ref actions",["accepted_proof_reexecutions","scalar_enumerations","original_endpoint_requests","original_parser_invocations","artifact_payload_requests","native_runs","ref_mutations"].every(k=>C.reviewer_qualification[k]===0),"Static/source review only");
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-four-even-structured-independent-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name)};
}
