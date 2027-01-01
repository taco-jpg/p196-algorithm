function reviewShortRun(input,H){
 const checks=[]; const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>H.canonical(a)===H.canonical(b);
 const p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const raw=k=>input.texts[input.refs[k].git_blob], doc=k=>JSON.parse(raw(k));
 const mask=function maskComments(s){let out="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){out+="  ";depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){out+="  ";depth--;i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(str){out+=s[i];if(s[i]==="\\"&&i+1<s.length){out+=s[i+1];i+=2;}else{if(s[i]==='"')str=false;i++;}}else if(s.slice(i,i+2)==="/-"){out+="  ";depth=1;i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else{if(s[i]==='"')str=true;out+=s[i++];}}if(depth)throw Error("unclosed comment");return out;};
 for(const [k,v] of Object.entries(input.refs))ck("input identity "+k,typeof input.texts[v.git_blob]==="string"&&eq(H.textPin(input.texts[v.git_blob]),p(v)));
 const s=raw("short_source"),dr=raw("short_driver"),a=doc("short_API"),dd=doc("short_decl"),td=doc("short_types"),cc=doc("short_contracts"),std=doc("short_standard"),cl=doc("short_closure"),inv=doc("short_inverse");
 ck("complete API source",a.whole_source_utf8===s);ck("complete API driver",a.complete_public_type_driver.whole_utf8===dr);
 ck("complete type document driver",td.whole_driver_utf8===dr);ck("subject source",eq(a.subject.source,input.refs.short_source));ck("subject driver",eq(a.subject.driver,input.refs.short_driver));
 ck("declaration document join",eq(a.own_declarations,dd.declarations));ck("public type document join",eq(a.public_types,td.public_types));ck("public audit document join",eq(a.ordered_audits,td.ordered_qualified_audits));
 ck("three declarations",dd.declarations.length===3);ck("zero private declarations",dd.declarations.filter(x=>x.private).length===0);ck("three public declarations",dd.declarations.filter(x=>!x.private).length===3);
 ck("three full theorem types",td.public_types.length===3);ck("three declared audits",a.ordered_audits.length===3);
 const lexical=[...mask(s).matchAll(/^(?:private\s+)?(?:noncomputable\s+)?(?:theorem|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
 ck("independent declaration inventory",eq(lexical,dd.declarations.map(x=>x.name)));
 for(const d of dd.declarations){const tag=d.name,cut=s.slice(d.start_utf16,d.end_utf16);ck("own declaration span "+tag,cut===d.complete_declaration);ck("own header prefix "+tag,cut.startsWith(d.complete_header));ck("own declaration hash "+tag,eq(H.textPin(cut),d.declaration_identity));ck("own header hash "+tag,eq(H.textPin(d.complete_header),d.header_identity));ck("own source owner "+tag,eq(d.source,a.subject.source));ck("own namespace "+tag,d.qualified_name===a.subject.namespace+"."+d.name);ck("own visibility "+tag,d.private===/^private\b/.test(d.complete_header));}
 const byName=new Map(dd.declarations.map(x=>[x.name,x]));
 for(const t of td.public_types){const tag=t.name,d=byName.get(t.source_declaration_name);ck("type exact full header "+tag,!!d&&t.complete_header===d.complete_header&&t.full_type===d.complete_header&&t.complete_type===d.complete_header.replace(/^theorem\s+\S+\s*/,""));ck("type declaration offsets "+tag,!!d&&t.source_start_utf16===d.start_utf16&&t.source_end_utf16===d.end_utf16);ck("type owner "+tag,eq(t.source,a.subject.source)&&eq(t.driver,a.subject.driver));ck("type driver slice "+tag,dr.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example);ck("type example aliases "+tag,t.full_example===t.full_imported_example);ck("type example hash "+tag,eq(H.textPin(t.full_example),t.example_identity));ck("type header hash "+tag,eq(H.textPin(t.complete_header),t.header_identity));ck("full expected example type "+tag,t.full_example.startsWith(t.complete_header.replace(/^theorem\s+\S+/,"example")+" := by"));ck("example applies exact public theorem "+tag,t.full_example.includes("exact "+t.qualified_name+" "));}
 const audits=(t,ns)=>[...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
 ck("source audit order",eq(audits(s,a.subject.namespace),a.ordered_audits));ck("driver audit order",eq(audits(dr,a.subject.namespace),a.ordered_audits));ck("type/audit order",eq(td.public_types.map(t=>t.qualified_name),a.ordered_audits));ck("API type order",eq(a.public_type_order,a.ordered_audits));
 const opens=t=>[...t.matchAll(/^open ([\s\S]*?)(?=\n(?:open |set_option |namespace |def |private |theorem |example |#print |end )|$)/gm)].map(m=>m[0].trim());
 ck("lexical open scope",eq(opens(dr),["open "+a.subject.namespace,...opens(s)]));ck("single direct source import",/^import P196\.CarrySwitchOriginalSingleStockCertificate\n/.test(s));ck("single direct driver import",/^import P196\.CarrySwitchOriginalShortRunObstruction\n/.test(dr));
 ck("no proof bypass tokens",!/\b(sorry|admit|axiom|unsafe|partial|opaque|native_decide|run_tac|implemented_by|extern)\b/.test(mask(s)));
 ck("no native/evaluation directives",!/^#(?:eval|reduce|synth|compile)\b/m.test(mask(s)));
 ck("exact addition empty before",inv.before.source_utf8===""&&inv.before.driver_utf8==="");ck("exact addition source",inv.after.source_utf8===s&&eq(inv.after.source,a.subject.source));ck("exact addition driver",inv.after.driver_utf8===dr&&eq(inv.after.driver,a.subject.driver));
 ck("42 project contracts",cc.contracts.length===42);ck("API contract array exact",eq(a.direct_defining_contracts,cc.contracts));ck("18 complete project owners",cc.whole_suppliers.length===18);
 const ownText=new Map();for(const w of cc.whole_suppliers){const text=w.complete_source_utf8??w.full_source_utf8;ownText.set(w.source.git_blob,text);ck("whole supplier hash "+w.module,typeof text==="string"&&eq(H.textPin(text),w.source));ck("whole supplier qualified module source "+w.module,cl.modules.some(x=>x.module===w.module&&eq(x.source,w.source)));}
 for(const c of cc.contracts){const text=ownText.get(c.source.git_blob),cut=text?.slice(c.source_start_utf16,c.source_end_utf16);ck("contract complete source span "+c.qualified_name,cut===c.full_declaration);ck("contract header "+c.qualified_name,typeof cut==="string"&&cut.startsWith(c.full_header));if(c.declaration_identity)ck("contract hash "+c.qualified_name,eq(H.textPin(c.full_declaration),c.declaration_identity));if(c.header_identity)ck("contract header hash "+c.qualified_name,eq(H.textPin(c.full_header),c.header_identity));}

 ck("seven Std records",std.contracts.length===7);ck("five complete Std owners",std.whole_sources.length===5);
 const st=new Map();for(const w of std.whole_sources){const text=w.complete_source_utf8??w.whole_utf8;st.set(w.source.git_blob,text);ck("Std whole owner hash "+w.source.git_blob,eq(H.textPin(text),w.source));}
 for(const c of std.contracts){const text=st.get(c.source.git_blob),cut=text?.slice(c.source_start_utf16,c.source_end_utf16);ck("Std exact span "+c.qualified_name,cut===c.full_declaration);ck("Std exact header "+c.qualified_name,cut?.startsWith(c.full_header));if(c.declaration_identity)ck("Std declaration hash "+c.qualified_name,eq(H.textPin(c.full_declaration),c.declaration_identity));}
 ck("measured cast-one exact official theorem",std.contracts.some(c=>c.qualified_name==="Int.natCast_one"&&c.full_declaration==="protected theorem natCast_one : ((1 : Nat) : Int) = (1 : Int) := rfl"));
 const providers=doc("actual77").providers;ck("77 original qualified pool",providers.length===77);ck("77 module cone",cl.modules.length===77);ck("71 copied scope rows",cl.modules.filter(x=>x.object).length===71);ck("five historical source-only parents plus own",cl.modules.filter(x=>!x.object).length===6);ck("113 edges",cl.edges.length===113);
 const rank=new Map(cl.topological_order.map((m,i)=>[m,i])),derived=[];ck("topological coverage",rank.size===77&&cl.modules.every(x=>rank.has(x.module)));
 for(const m of cl.modules){const text=raw("module_"+m.module),im=[...mask(text).matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));ck("module whole source "+m.module,eq(H.textPin(text),m.source));ck("literal imports "+m.module,eq(im,m.imports.filter(x=>x.startsWith("P196."))));for(const d of im){derived.push({from:m.module,to:d});ck("import topology "+m.module+" -> "+d,rank.has(d)&&rank.get(d)<rank.get(m.module));}if(m.object){const row=providers.find(x=>x.module===m.module);ck("qualified source/object "+m.module,!!row&&eq(row.source,m.source)&&eq(row.object,m.object));ck("entire original provider scope "+m.module,!!row&&eq(row,m.original_scope_record));ck("qualification locator "+m.module,eq(m.qualification.document,input.refs.actual77)&&eq(providers[m.qualification.path[1]],row));}else ck("pending object has no native credit "+m.module,!m.object&&m.status.includes("PENDING"));}
 ck("complete derived edge set",eq(derived.map(x=>x.from+" -> "+x.to).sort(),cl.edges.map(x=>x.from+" -> "+x.to).sort()));
 for(const m of cl.modules.filter(x=>!x.object&&x.module!==cl.root)){const pa=doc("parent_API_"+m.module),pr=doc("parent_peer_"+m.module);ck("pending parent API owner "+m.module,eq(pa.subject.source,m.source));ck("closed parent peer source "+m.module,eq(pr.subject.source,m.source));ck("closed parent peer API "+m.module,eq(pr.subject.API,input.refs["parent_API_"+m.module]));ck("closed parent peer status "+m.module,/CLOSED/.test(pr.status)&&(!pr.findings||pr.findings.length===0));}

 const prior=doc("short_prior_API"),si=doc("short_source_inverse");
 ck("prior full source",prior.whole_source_utf8===raw("short_prior_source"));
 ck("source inverse before",si.before_utf8===raw("short_prior_source")&&eq(si.before,input.refs.short_prior_source));
 ck("source inverse after",si.after_utf8===s&&eq(si.after,input.refs.short_source));
 ck("exact two preventive regions",si.regions.length===2);
 let forward=si.before_utf8;
 for(let i=0;i<si.regions.length;i++){const r=si.regions[i],at=forward.indexOf(r.before);ck("unique forward repair "+i,at>=0&&forward.indexOf(r.before,at+1)<0);ck("sequential exact repair offset "+i,at===r.start_utf16);forward=forward.slice(0,at)+r.after+forward.slice(at+r.before.length);}
 ck("whole forward source inverse",forward===s);
 let reverse=s;for(let i=si.regions.length-1;i>=0;i--){const r=si.regions[i],at=reverse.indexOf(r.after);ck("unique reverse repair "+i,at>=0&&reverse.indexOf(r.after,at+1)<0);reverse=reverse.slice(0,at)+r.before+reverse.slice(at+r.after.length);}
 ck("whole reverse source inverse",reverse===si.before_utf8);
 ck("all public headers unchanged",eq(dd.declarations.map(x=>x.complete_header),prior.own_declarations.map(x=>x.complete_header)));
 ck("two other proof bodies unchanged",dd.declarations.slice(1).every((x,i)=>x.complete_declaration===prior.own_declarations[i+1].complete_declaration));
 ck("all imported examples unchanged",eq(td.public_types.map(x=>x.full_example),prior.public_types.map(x=>x.full_example)));
 ck("all audit names unchanged",eq(a.ordered_audits,prior.ordered_audits));
 ck("driver unchanged",dr===prior.complete_public_type_driver.whole_utf8);
 ck("no native failure ascribed to ShortRun",a.current_source_correction.native_failure_claimed===false&&a.current_source_correction.source_or_driver_invocations===0);
 const credit=doc("short_credit"),donor=raw("parent_source_P196.CarrySwitchOriginalFinite196Certificate");
 ck("current exact proof donor",eq(credit.source,input.refs["parent_source_P196.CarrySwitchOriginalFinite196Certificate"]));
 let credited="";
 for(let i=0;i<credit.regions.length;i++){const r=credit.regions[i];ck("credited donor source span "+i,donor.slice(r.start_utf16,r.end_utf16)===r.full_text);credited+=r.transform==="identity"?r.full_text:r.full_text.split("\n").map(l=>l?l.slice(2):l).join("\n");}
 credited=credited.trimEnd();
 ck("credited extracted body exact",credited===credit.result_utf8&&byName.get("supplied_finite_dominance_nonnegative").complete_declaration.endsWith(" := by\n"+credited));
 ck("credited body identity",eq(H.textPin(credited),credit.expected_identity));ck("current credit target",eq(credit.target,a.subject.source));
 for(const p of a.current_parent_bindings){const pa=doc("parent_API_"+p.module),pr=doc("parent_peer_"+p.module);ck("current parent full API source "+p.module,eq(pa.subject.source,p.source));ck("current parent full API driver "+p.module,eq(pa.subject.driver,p.driver));ck("current parent peer source "+p.module,eq(pr.subject.source,p.source));ck("current parent peer driver "+p.module,eq(pr.subject.driver,p.driver));ck("current parent peer API "+p.module,eq(pr.subject.API,p.API));ck("current parent status "+p.module,/CLOSED/.test(pr.status));}
 const first=byName.get("supplied_finite_dominance_nonnegative"),second=byName.get("finite_dominance_requires_long_run"),third=byName.get("no_finite_dominant_period_of_short_runs");
 ck("all public statements omit infinite actuality",dd.declarations.every(x=>!x.complete_header.includes("ActualProfile")&&!x.complete_header.includes("GreatestActual")));
 ck("supplied full Candidate return remains",first.complete_header.includes("(hReturn : iterate profileSuccessor p c=c)")&&second.complete_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
 ck("same-n reserve remains in all statements",dd.declarations.every(x=>x.complete_header.includes("Realizes q L threshold c (2*p+3) n")));
 ck("finite dominance indexed by actual supplied stocks",dd.declarations.every(x=>x.complete_header.includes("i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length")));
 ck("complete supplied prefix endpoint",first.complete_declaration.includes("supplied_reserve_forward_window q L threshold ha c 3 p n")&&first.complete_declaration.includes("n p hWindow\n      0 1"));
 ck("outside-coordinate default zero handled",first.complete_declaration.includes("dif_neg hi] <;> rfl")&&first.complete_declaration.includes("exact Int.ofNat_nonneg _"));
 ck("general growth theorem reused without rank bound",second.complete_declaration.includes("supplied_nondepleting_period_growth")&&!second.complete_header.includes("rank"));
 ck("positive rank exposes original none coordinate",second.complete_declaration.includes("(infiniteRank_positive_iff _ _).mp hRank"));
 ck("original realization supplies reserve at same index",second.complete_declaration.includes("have hLower := hStart.2 i")&&second.complete_declaration.includes("rw [hiNone] at hLower"));
 ck("actual index transported by exact label length",second.complete_declaration.includes("congrArg List.length hStart.1.2.1")&&second.complete_declaration.includes("exact i.isLt"));
 ck("long run and p bound remain full conclusion",second.complete_header.includes("4≤p ∧ ∃ i : Fin (actualRuns q L n).length")&&second.complete_header.includes("11≤((actualRuns q L n).getD i.val (0,0)).2"));
 ck("all-period obstruction retains actual run bound",third.complete_header.includes("((actualRuns q L n).getD i (0,0)).2≤10")&&third.complete_header.includes("iterate profileSuccessor p c≠c")&&!third.complete_header.includes("p≤"));
 ck("short contradiction uses same exact actual coordinate",third.complete_declaration.includes("have hSmall := hShort i.val i.isLt"));
 const ev=doc("evidence_result"),cfg=doc("evidence_config");
 ck("same saved cloud result pin",eq(a.separate_finite_evidence.result,input.refs.evidence_result));ck("same saved cloud code pin",eq(a.separate_finite_evidence.code,input.refs.evidence_code));ck("same saved cloud config pin",eq(a.separate_finite_evidence.config,input.refs.evidence_config));
 ck("cloud max8 retained as unevaluated Lean premise",ev.stats.maxHalfRunLength===8&&a.separate_finite_evidence.Lean_checked_bound===false&&a.separate_finite_evidence.source_declares_concrete_bound===false);
 ck("cloud range distinct from abstract all-period theorem",eq(a.separate_finite_evidence.claimed_excluded_start_range,[12,20000])&&a.separate_finite_evidence.through_time===20064&&cfg.maxP===64);
 ck("cloud comparisons unchanged",ev.stats.testedStartPeriodPairs===1279296&&ev.stats.controlMismatch===1279296&&ev.stats.controlMatches===0);
 ck("native1 actual qualification deferred additively",a.current_dependency_rebind.actual_native1_authority_scope.includes("additively")&&a.current_dependency_rebind.original37_authority_preserved===true);
 return {schema:"P196_SHORT_RUN_DISTINCT_PEER_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{Lean:0,native:0,source:0,driver:0,cloud_search_replay:0,original_endpoints:0,archives:0,refs:0},scope:"Complete current source/type/contract/graph and exact preventive delta. Original37 provider scopes remain literal; later actual Native1 admission is a separate Root authority. The concrete max8 bound remains cloud evidence."};

}