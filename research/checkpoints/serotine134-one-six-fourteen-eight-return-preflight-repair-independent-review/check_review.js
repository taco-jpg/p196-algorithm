function checkTask33TacticRepair(I,B,H){
 const rows=[],C=(id,ok,evidence)=>rows.push({id,pass:!!ok,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const occ=(s,x)=>x?s.split(x).length-1:0;
 const decls=s=>{const a=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];return a.map((m,i)=>{const e=i+1<a.length?a[i+1].index:s.indexOf("\nend P196.",m.index),v=s.slice(m.index,e),h=v.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],header:v.slice(0,h),body:v};});};
 for(const[n,r]of Object.entries(I.references))C("reference:"+n,typeof B[n]==="string"&&pin(B[n],r),{commit:r.commit,path:r.path,pin:r});
 for(const[n,r]of Object.entries(I.custody))C("metadata:"+n,pin(r.body,r.pin),{url:r.url,pin:r.pin});
 const before=B.before,after=B.source,audit=B.audit,G=JSON.parse(B.historical_review),API=JSON.parse(B.api);
 C("historical-review-standard-status",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING",{schema:G.schema,status:G.status});
 C("historical-source-authority",G.source_origin_commit===I.historical_source.commit&&G.source_origin_path===I.historical_source.path&&pin(before,G.source),G.source);
 C("original-audit-authority",G.audit_origin_commit===I.audit_origin.commit&&G.audit_origin_path===I.audit_origin.path&&pin(audit,G.audit),G.audit);
 C("historical-full-review-is-attributed",G.checks_passed===143&&G.checks_failed===0&&G.report_contract_checks.passed===30&&I.historical_suite_reexecuted===false,{checks:143,contract:30,reexecuted:false});
 C("new-source-exact-pin",pin(after,I.source_origin),I.source_origin);
 C("source-and-original-audit-origins-distinct",I.reviewed_commit===I.source_origin.commit&&I.audit_origin.commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2",{source:I.source_origin.commit,audit:I.audit_origin.commit});
 C("five-proof-frames",I.reviewed_frames.length===5,I.reviewed_frames.map(f=>f.id));
 let forward=before;
 for(const f of I.reviewed_frames){const n=occ(forward,f.before);C("forward-count:"+f.id,n===f.count,{expected:f.count,actual:n});forward=forward.split(f.before).join(f.after);}
 C("complete-forward-reconstruction",forward===after,{before:H(before),after:H(after)});
 let inverse=after;
 for(const f of [...I.reviewed_frames].reverse()){const n=occ(inverse,f.after);C("inverse-count:"+f.id,n===f.count,{expected:f.count,actual:n});inverse=inverse.split(f.after).join(f.before);}
 C("complete-inverse-reconstruction",inverse===before,{before:H(before),inverse:H(inverse)});
 const BD=decls(before),AD=decls(after);
 C("exact-declaration-inventory",BD.length===26&&AD.length===26&&same(BD.map(x=>[x.name,x.private,x.kind]),AD.map(x=>[x.name,x.private,x.kind])),AD.map(x=>({name:x.name,private:x.private,kind:x.kind})));
 C("four-public-and-twenty-two-private",AD.filter(x=>!x.private).length===4&&AD.filter(x=>x.private).length===22,{public:4,private:22});
 for(let i=0;i<BD.length;i++){
  C("declaration-type:"+BD[i].name,BD[i].name==="five_seven_second_scalar"?BD[i].header.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)")===AD[i].header:BD[i].header===AD[i].header,{before:H(BD[i].header),after:H(AD[i].header),private_binder_alpha_only:BD[i].name==="five_seven_second_scalar"});
  if(!I.changed_declarations.includes(BD[i].name))C("literal-body:"+BD[i].name,BD[i].body===AD[i].body,H(AD[i].body));
 }
 const changed=BD.filter((d,i)=>d.body!==AD[i].body).map(x=>x.name);
 C("exact-five-changed-bodies",same(changed,I.changed_declarations),changed);
 for(const kind of ["import ","set_option ","#print axioms "]){const lines=s=>s.split("\n").filter(l=>l.startsWith(kind));C("literal-lines:"+kind,same(lines(before),lines(after)),lines(after));}
 C("unavailable-contradiction-tactics-removed",!after.split("\n").some(l=>/^\s+by_contra\b/.test(l)),{before_count:before.split("\n").filter(l=>/^\s+by_contra\b/.test(l)).length,after_count:0});
 C("no-proof-placeholder",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(after.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms .*$/gm,"")),{checked:"declarations and proof code"});
 const E=G.endpoints,examples=[...audit.matchAll(/^example([\s\S]*?):= by\s*\n\s*exact ([^\n]+)/gm)];
 C("four-audit-examples",examples.length===4,{examples:examples.length});
 for(let i=0;i<E.length;i++){
  const e=E[i],n=e.split(".").at(-1),start=after.indexOf("theorem "+n)+"theorem ".length+n.length,end=after.indexOf(":= by",start),raw=after.slice(start,end),call=examples[i]?.[2].trim().split(/\s+/);
  C("public-raw-type:"+n,raw===G.raw_public_types[e],H(raw));
  C("audit-raw-type:"+n,examples[i]?.[1]===raw&&raw===G.raw_expanded_types[e],H(examples[i]?.[1]??""));
  C("public-trimmed-type:"+n,raw.trim()===G.full_public_types[e],H(raw.trim()));
  C("audit-trimmed-type:"+n,raw.trim()===G.full_expanded_types[e],H(raw.trim()));
  C("audit-exact-call:"+n,call?.[0]===e&&same(call?.slice(1),G.argument_order[e]),call);
  C("original-caller-count:"+n,call?.length-1===I.expected_argument_counts[i]&&G.explicit_argument_counts[e]===I.expected_argument_counts[i],{expected:I.expected_argument_counts[i],actual:call?.length-1});
  C("current-api-raw-type:"+n,API.raw_public_types?.[e]===raw&&API.raw_expanded_types?.[e]===raw,{endpoint:e});
  C("current-api-full-type:"+n,API.full_public_types?.[e]===raw.trim()&&API.full_expanded_types?.[e]===raw.trim(),{endpoint:e});
 }
 C("current-api-numeric-four",API.explicit_imported_types===4,{explicit_imported_types:API.explicit_imported_types});
 C("current-api-argument-order",same(API.argument_order,G.argument_order),API.argument_order);
 C("current-api-caller-map",same(API.explicit_argument_counts,G.explicit_argument_counts),API.explicit_argument_counts);
 C("historical-native-status-not-promoted",G.native_acceptance===false&&I.native_acceptance===false&&I.lean_parse_verified===false,{historical_native:G.native_acceptance,current_native:false,parse:false});
 C("candidate-not-a-measured-Task33-failure",I.repair_classification==="PREVENTIVE_COMPATIBILITY_REPAIR_FROM_TASK32_DIAGNOSTICS",{classification:I.repair_classification});
 C("no-old-suite-or-native-execution",Object.values(I.operations).every(v=>v===0),I.operations);

 const frameDoc=JSON.parse(B.frames),status=JSON.parse(B.status);
 C("author-frames-match-reviewed-five",same(frameDoc.frames.map(f=>({id:f.label,before:f.before,after:f.after,count:1})),I.reviewed_frames),{count:frameDoc.frames.length});
 C("source-status-current-and-unattempted",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.original_task33_attempted===false&&status.native_acceptance===false&&status.frame_count===5,status.repair_basis);
 C("original-audit-copy-literal",B.audit_copy===audit,{original:H(audit),copy:H(B.audit_copy)});
 C("private-binder-only-alpha-renaming",BD.find(d=>d.name==="five_seven_second_scalar").body.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)")===AD.find(d=>d.name==="five_seven_second_scalar").body,{assumption:"a <= 1 retained",proof:"by omega unchanged"});
 const newByCases=after.split("\n").filter(l=>/^\s+by_cases hn :/.test(l)),oldContra=before.split("\n").filter(l=>/^\s+by_contra hn$/.test(l));
 C("three-complete-decidable-case-splits",newByCases.length===3&&oldContra.length===3&&occ(after,"    · exact hn\n")===3,{newByCases,oldContra});
 C("two-explicit-false-eliminations",occ(after,"exact False.elim (growing_")===2,{count:2});
 C("numeric-carry-goal-no-extra-tactic",after.includes("  have hl2 : carry p 2 = 1 := by\n    change (p 1 + carry p 1)/10 = 1\n    rw [hp1,hl1]\n  have he2 :="),{known_values:"p 1 = 15; carry p 1 = 0",goal:"carry p 2 = 1"});
 C("two-thirteen-same-carry-and-contradiction",after.includes("by_cases hn : carry (columnSum p L) L = 0\n    · exact hn\n    · have hb := carry_bounded (columnSum p L) L ha.2.2.1 L (Nat.le_refl L)\n      exact False.elim (growing_two_thirteen_impossible (columnSum p L) L ha hL\n        (by omega) ho0 ho1)"),{retained:"same p, L, ha, hL, ho0, ho1"});
 C("five-seven-same-carry-and-four-columns",after.includes("by_cases hn : carry p L = 0\n    · exact hn\n    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)\n      exact False.elim (growing_five_seven_nine_four_impossible p L ha _hL\n        (by omega) h0 h1 h2 h3)"),{retained:"same p, L and all four column equations"});
 C("ten-fourteen-negative-arm-keeps-cap",after.includes("by_cases hn : carry p L = 0\n    · exact hn\n    · have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)\n      have hcap := growing_ten_second_le_nine p L ha _hL (by omega) h0\n      omega"),{retained:"nextColumns p L 1 <= 9 and h1 = 14"});
 const SM=JSON.parse(I.custody.source_metadata.body),SD=JSON.parse(I.custody.source_delta.body),SL=JSON.parse(I.custody.source_leaves.body);
 C("actual-source-commit-and-parent",SM.sha===I.reviewed_commit&&SM.tree.sha===I.source_tree&&same(SM.parents.map(p=>p.sha),["0a8f12dc81c512f55d969da63c13330eb0a66c73"]),{sha:SM.sha,tree:SM.tree.sha,parents:SM.parents.map(p=>p.sha)});
 C("five-source-core-additions",SD.files.length===5&&SD.files.every(f=>f.status==="added"&&I.core_paths.includes(f.filename)),SD.files.map(f=>({path:f.filename,status:f.status,git_blob:f.sha})));
 for(const[n,r]of Object.entries(I.references).filter(([n])=>["source","audit_copy","api","frames","status"].includes(n)))C("actual-core-leaf:"+n,SD.files.some(f=>f.filename===r.path&&f.sha===r.git_blob),{path:r.path,git_blob:r.git_blob});
 C("exact-source-audit-subtree",SL.tree.length===2&&SL.tree.every(l=>l.type==="blob"&&l.mode==="100644")&&SL.tree.some(l=>l.sha===H(after).git_blob&&l.size===H(after).bytes)&&SL.tree.some(l=>l.sha===H(audit).git_blob&&l.size===H(audit).bytes),SL.tree);
 const HG=JSON.parse(I.custody.old_genuine_metadata.body),HF=JSON.parse(I.custody.old_review_final_delta.body);
 C("historical-genuine-actual-chain",HG.sha===I.references.historical_review.commit&&HF.sha==="feb7ca62dbca90dfc40fc8df335ec0e721e82d2d"&&same(HF.parents.map(p=>p.sha),[HG.sha]),{report:HG.sha,final:HF.sha,parents:HF.parents.map(p=>p.sha)});
 const G16=JSON.parse(B.task16_genuine),G32=JSON.parse(B.task32_genuine),NR=JSON.parse(B.task16_result);
 const consumed16=G.consumed_supplier_interfaces.bound,consumed32=G.consumed_supplier_interfaces.task32,e16=consumed16.module+"."+consumed16.endpoint,e32=consumed32.module+"."+consumed32.endpoint;
 for(const[tag,report,sourceText,auditText,e,raw,sourceCommit]of [["task16",G16,B.task16_source,B.task16_audit,e16,consumed16.raw_type,"31142d47cb053264f0baf435107dcfe16ec932f3"],["task32",G32,B.task32_source,B.task32_audit,e32,consumed32.raw_type,"eb30f5992743926c18bac411658fece69b598a22"]]){
  const name=e.split(".").at(-1),start=sourceText.indexOf("theorem "+name)+"theorem ".length+name.length,end=sourceText.indexOf(":= by",start),actualRaw=sourceText.slice(start,end);
  C("current-supplier-status:"+tag,report.schema==="p196-independent-source-api-review-v1"&&report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.source_origin_commit===sourceCommit,{status:report.status,source:report.source_origin_commit});
  C("current-supplier-whole-source:"+tag,pin(sourceText,report.source),report.source);
  C("current-supplier-original-audit:"+tag,pin(auditText,report.audit),report.audit);
  C("same-consumed-raw-interface:"+tag,actualRaw===raw&&report.raw_public_types[e]===raw&&report.raw_expanded_types[e]===raw,{endpoint:e,pin:H(raw)});
  C("same-supplier-full-interface:"+tag,report.full_public_types[e]===raw.trim()&&report.full_expanded_types[e]===raw.trim(),{endpoint:e});
 }
 const ar=NR.accepted.find(r=>r.module===consumed16.module);
 C("accepted-task16-saved-result",NR.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&NR.checks_passed===166&&NR.checks_failed===0&&ar?.status==="STANDALONE_ACCEPTED_MODULE",{status:NR.status,checks:NR.checks_passed});
 C("accepted-task16-current-source-identity",ar?.source_sha256===H(B.task16_source).sha256&&ar?.source_bytes===H(B.task16_source).bytes&&ar?.original_source_packet_commit==="65194f8a1a949a994deab4d84d8315c98649cb70",{source:ar?.source_sha256,source_bytes:ar?.source_bytes,packet:ar?.original_source_packet_commit});
 C("accepted-task16-only-existing-object",ar?.object?.bytes===930080&&ar?.object?.sha256==="ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34"&&ar?.stage_receipts?.length===3&&ar.stage_receipts.every(r=>r.status==="PASS"),{object:ar?.object,receipts:ar?.stage_receipts});
 C("Task33-originally-unattempted",NR.partition.unattempted.includes(I.module)&&!NR.partition.accepted.includes(I.module),NR.partition);
 const T32F=JSON.parse(I.custody.task32_final_delta.body);
 C("Task32-current-genuine-seal",T32F.sha==="34f8a08054329f3bbe3252e3856c5c5baee43bcd"&&same(T32F.parents.map(p=>p.sha),["7857e6e9b465a4ce0d12a9cc070343dc2784c7b6"]),{final:T32F.sha,parents:T32F.parents.map(p=>p.sha)});
 C("current-API-dependency-source-bindings",API.current_dependency_bindings[0].source===G16.source_origin_commit&&API.current_dependency_bindings[1].source===G32.source_origin_commit&&API.current_dependency_bindings[1].genuine==="7857e6e9b465a4ce0d12a9cc070343dc2784c7b6",API.current_dependency_bindings);
 return{schema:"p196-independent-task33-tactic-repair-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
