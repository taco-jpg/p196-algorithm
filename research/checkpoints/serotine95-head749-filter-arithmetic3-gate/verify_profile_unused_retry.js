function verifyProfileUnusedRetry(x,U){
 const checks=[],ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const b=x.input.controller,n=x.built.controller,p=x.built.patch,s=x.built.scope,old=x.input.scope;
 ok("unique original controller literal",b.indexOf(p.old)===p.sequential_offset&&b.indexOf(p.old)===b.lastIndexOf(p.old));
 ok("whole controller forward",b.slice(0,p.sequential_offset)+p.new+b.slice(p.sequential_offset+p.old.length)===n);
 ok("whole controller inverse",n.slice(0,p.sequential_offset)+p.old+n.slice(p.sequential_offset+p.new.length)===b);
 ok("UTF8 controller patch offset",U.utf8encode(b.slice(0,p.sequential_offset)).length===p.sequential_offset_utf8);
 ok("controller byte size unchanged",U.utf8encode(b).length===U.utf8encode(n).length);
 const spans=(v,re)=>{const m=[...v.matchAll(re)];return Object.fromEntries(m.map((a,i)=>[a[1],v.slice(a.index,i+1<m.length?m[i+1].index:v.length)]));};
 const bt=spans(b,/^(?:def|class) (\w+)/gm),nt=spans(n,/^(?:def|class) (\w+)/gm);
 ok("same ordered declarations",eq(Object.keys(bt),Object.keys(nt)));
 for(const k in bt)ok("unchanged complete declaration "+k,bt[k]===nt[k]);
 const bm=spans(bt.NativeGate,/^    def (\w+)/gm),nm=spans(nt.NativeGate,/^    def (\w+)/gm);
 ok("same native method order",eq(Object.keys(bm),Object.keys(nm)));
 for(const k in bm)ok("unchanged NativeGate."+k,bm[k]===nm[k]);
 ok("complete workflow unchanged",x.workflow===x.oldWorkflow);
 ok("original descriptor binding",U.sha256(U.utf8encode(JSON.stringify(canon(old.targets))))===p.old.match(/[0-9a-f]{64}/)[0]);
 ok("current canonical target descriptor",U.sha256(U.utf8encode(JSON.stringify(canon(s.targets))))===x.built.target_descriptor_sha256);
 ok("finite16 entire descriptor unchanged",eq(old.targets[1],s.targets[1]));
 ok("same target module and endpoint order",eq(old.targets.map(t=>[t.module,t.endpoints]),s.targets.map(t=>[t.module,t.endpoints])));
 ok("fixed2modules2endpoints6stages7old",s.targets.length===2&&s.new_module_count===2&&s.new_endpoint_count===2&&s.new_native_stages===6&&s.old_module_count===7);
 ok("zero old native commands",s.old_builds===0&&s.old_replays===0&&s.new_tool_builds===0);
 ok("unfrozen all actual root/parent bindings null",s.status==="UNFROZEN"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 const a=s.targets[0],r=x.input.review.parsed;
 ok("genuine standard source review",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ok("genuine source reviewed commit",r.reviewed_commit===a.source_origin_commit&&r.reviewed_commit===x.input.newPair);
 ok("genuine module endpoint binding",r.module===a.module&&eq(r.endpoints,a.endpoints));
 ok("genuine zero blockers no native acceptance",r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
 ok("genuine complete expanded type flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"]){const e=r[role],z=x.input[role];ok("review "+role+" origin",e.commit===a[role+"_origin_commit"]&&e.path===a[role+"_origin_path"]);ok("review "+role+" complete pins",e.bytes===z.pin.bytes&&e.sha256===z.pin.sha256&&e.git_blob_sha1===z.pin.git_blob);}
 const pub={};for(const match of x.built.source.matchAll(/^theorem\s+(\w+)\b/gm)){const end=x.built.source.indexOf(":=",match.index+match[0].length);pub[a.module+"."+match[1]]=x.built.source.slice(match.index+match[0].length,end).trim();}
 const ex=[...x.built.audit.matchAll(/^example\b/gm)],expanded={};for(let i=0;i<ex.length;i++){const end=x.built.audit.indexOf(":=",ex[i].index+ex[i][0].length);expanded[a.endpoints[i]]=x.built.audit.slice(ex[i].index+ex[i][0].length,end).trim();}
 ok("current complete public types equal review maps",eq(pub,r.full_public_types));
 ok("current complete audit types equal review maps",eq(expanded,r.full_expanded_types));
 ok("source and imported types exact",eq(pub,expanded));
 ok("actual trimmed public type947B",Object.values(pub).length===1&&U.utf8encode(Object.values(pub)[0]).length===947);
 ok("whole audit unchanged",x.built.audit===x.oldAudit);
 ok("one private underscore insertion exact",x.oldSource.replace(x.repair.patch.before,x.repair.patch.after)===x.built.source&&x.built.source.replace(x.repair.patch.after,x.repair.patch.before)===x.oldSource);
 ok("no linter/options/import change",eq(x.oldSource.split("\n").filter(v=>/^(import|set_option)/.test(v)),x.built.source.split("\n").filter(v=>/^(import|set_option)/.test(v))));
 ok("actual imports Foundation and Std retained",eq(s.targets.map(t=>t.imports),[["P196.Foundations.LychrelDigitSums"],["Std"]]));
 ok("old source review preserved as provenance",r.original_source_review_reused.commit==="4071af52326fed9ca277dba09901e27599812323");
 const f=r.original_failure;
 ok("saved failed original run is exact",f.run_id===51824040129&&f.job_id===160217377606&&f.head==="9c9d7c8bd22be459aa986beb75c79cffac0fae8f"&&f.accepted_modules.length===0);
 ok("both original objects absent",f.profile_object===null&&f.finite16_object===null);
 ok("finite16 never attempted in failed run",f.unattempted.includes("finite16 compilation")&&f.unattempted.includes("finite16 official replay")&&f.unattempted.includes("finite16 imported audit"));
 ok("genuine failure record preserved in base",f.record.commit===x.input.newPair&&f.record.git_blob===x.failureMetadata.sha&&f.record.bytes===x.failureMetadata.size);
 for(const flag of ["-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","-j1"])ok("strict flag retained "+flag,b.includes(flag)&&n.includes(flag));
 ok("Std direct object pin retained",n.includes("7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"));
 return{schema:"p196-profile-unused-retry-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,controller_literal_changes:1,workflow_changes:0,unchanged_top_level_spans:Object.keys(bt).length,unchanged_native_methods:Object.keys(bm).length,source_mathematics_reproved:false,native_invocations:0,original_payload_reads:0,original_validator_invocations:0};
}
