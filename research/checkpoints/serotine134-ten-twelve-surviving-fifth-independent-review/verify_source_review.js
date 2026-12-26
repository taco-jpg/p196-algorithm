#!/usr/bin/env node
"use strict";
// Static text/API/provenance verification only; no network or Lean execution.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
function H(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function verifySurviving(I,H){
 const checks=[],add=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=r=>JSON.parse(r.content);
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.git_blob_sha1)===(b.git_blob||b.git_blob_sha1);
 const rec=I.records,s=rec.source.content,a=rec.audit.content,api=P(rec.api),reuse=P(rec.reuse),diag=P(rec.diagnostics),old=P(rec.provider_peer),receipt=P(rec.receipt);
 for(const [name,r]of Object.entries(rec))add("authenticated_record_"+name,pin(H(r.content),r.pin)&&/^[0-9a-f]{40}$/.test(r.commit));
 add("pair_origins",rec.source.commit===I.identity.pair&&rec.audit.commit===I.identity.pair&&api.source.commit===I.identity.pair&&api.audit.commit===I.identity.pair);
 add("source_literal_pin",rec.source.pin.git_blob==="bb7ed23b6d9bd8770ca197b0d2975af8c7bd50b4"&&rec.source.pin.bytes===48012&&rec.source.pin.sha256==="05f0e8fa9bfffab6cd617e4b3d90b692e38c8d2628dfa2d08930dcc4bf18922f");
 add("audit_literal_pin",rec.audit.pin.git_blob==="3c83b8ed7f59350ef7df4ec29572fd0275a4302e"&&rec.audit.pin.bytes===5806&&rec.audit.pin.sha256==="3f75556fe8cbb318b3aab26bf22ee8281b0db20bf6784a861ed1d00a9490944c");
 for(const [key,b]of [["source",api.source],["audit",api.audit]])add("api_origin_"+key,b.path===rec[key].path&&b.commit===rec[key].commit&&pin(b,rec[key].pin));
 const imports=[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 add("direct_imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile"]));
 const module="P196.Actual196NongrowthAdjacency.TenTwelveSurvivingFifthArms",short="actual196_ten_twelve_surviving_fifth_arms",fqn=module+"."+short;
 const publics=[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),decl=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)].map(x=>({name:x[3],private:!!x[1],kind:x[2]}));
 add("one_public_endpoint",eq(publics,[short])&&api.module===module&&eq(api.endpoints,[fqn]));
 add("declaration_inventory",decl.length===51&&decl.filter(x=>x.private).length===50&&reuse.reused_private_declarations===16&&reuse.new_private_declarations===34);
 add("namespace",s.includes("namespace "+module+"\n")&&s.includes("end "+module+"\n"));
 const options=[...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),auditOptions=[...a.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 add("resource_options",eq(options,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])&&eq(options,auditOptions));
 for(const [label,text]of [["source",s],["audit",a]])add("no_holes_or_escape_"+label,!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra|implemented_by)\b/.test(text.replace(/^#print axioms .*$/gm,""))&&!/^set_option (?:linter|warningAsError|debug)/m.test(text));
 const sm=s.match(new RegExp("^theorem "+short+"([\\s\\S]*?) := by","m")),am=a.match(/^example([\s\S]*?) := by/m),raw=sm[1],expanded=am[1],trim=raw.trim();
 add("whole_raw_audit_equality",raw===expanded&&H(raw).bytes===5301&&H(trim).bytes===5296);
 for(const [name,value]of [["full_public_types",trim],["full_expanded_types",expanded.trim()],["raw_public_types",raw],["raw_expanded_types",expanded]])add("api_"+name,eq(Object.keys(api[name]),[fqn])&&api[name][fqn]===value);
 add("api_flag_true",api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("type_hashes",pin(H(raw),api.type_pins.raw)&&pin(H(trim),api.type_pins.trimmed));
 const header=raw.slice(0,raw.indexOf(" :\n")),args=[];
 let depth=0,start=-1;
 for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth++===0)start=i+1;}else if(header[i]===")"&&--depth===0)args.push(...header.slice(start,i).split(":")[0].trim().split(/\s+/));}
 add("ten_exact_callers",eq(args,["k","W","d","hk","hc","hW","h0","h1","h2","h3"])&&api.arguments===10&&api.public_callers.trim()===header.trim());
 add("only_documented_time_guard_strengthening",header.includes("(hk : 8 ≤ k)")&&header.includes("(hW : 5 ≤ W)")&&!header.includes("Admissible"));
 const priorFqn="P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile.actual196_ten_twelve_eleven_nine_fifth_predecessor_profile";
 const priorRaw=old.full_public_types[priorFqn],priorHeader=priorRaw.slice(0,priorRaw.indexOf(" :\n"));
 add("prior_callers_reused",header.trim().replace("(hk : 8 ≤ k)","(hk : 6 ≤ k)")===priorHeader.trim());
 const auditUse=a.match(/^\s+exact (.+)$/m)?.[1];
 add("audit_application_exact",auditUse===fqn+" "+args.join(" ")&&[...a.matchAll(/^example/gm)].length===1&&eq([...a.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[module]));
 const sp=[...s.matchAll(/^#print axioms (.+)$/gm)],ap=[...a.matchAll(/^#print axioms (.+)$/gm)];
 add("full_axiom_commands",eq(sp.map(m=>m[1]),[fqn])&&eq(ap.map(m=>m[1]),[fqn]));
 add("source_print_inside_namespace",sp.length===1&&s.indexOf("namespace "+module)<sp[0].index&&sp[0].index<s.indexOf("end "+module));
 add("source_peer_genuine_prior",old.schema==="p196-independent-source-api-review-v1"&&old.status==="SOURCE_API_PASS_NATIVE_PENDING"&&old.reviewed_commit===rec.provider_source.commit&&old.checks_failed===0&&eq(old.blockers,[])&&old.native_acceptance===false);
 add("prior_source_audit_pins",pin(old.source,rec.provider_source.pin)&&pin(old.audit,rec.provider_audit.pin)&&old.source.commit===rec.provider_source.commit&&old.audit.commit===rec.provider_audit.commit);
 add("provider_is_current_2d95",rec.provider_source.commit==="2d95ddf4f6ce05a52414ec4e890de29e79a218ed"&&reuse.selected_pending_supplier.paired_commit===rec.provider_source.commit&&pin(reuse.selected_pending_supplier.source,rec.provider_source.pin)&&pin(reuse.selected_pending_supplier.audit,rec.provider_audit.pin));
 add("provider_endpoint_called_once",s.split(priorFqn).length-1===1&&s.includes("k W d (by omega) hc hW h0 h1 h2 h3"));
 add("sixteen_exact_reuses",reuse.reused_private_bodies.length===16);
 for(const r of reuse.reused_private_bodies){
  add("donor_body_"+r.name,r.source_commit===rec.provider_source.commit&&r.source_path===rec.provider_source.path&&rec.provider_source.content.split(r.body).length-1===1);
  add("current_body_"+r.name,s.split(r.body).length-1===1&&pin(H(r.body),r)&&decl.some(x=>x.private&&x.name===r.name));
 }
 const global=P(rec.global_intake),g=global.modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
 add("accepted_global_saved_report",global.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&global.checks_failed===0&&eq(global.blockers,[])&&global.checks_passed===518);
 add("accepted_global_exact_used_type",g.full_public_types[reuse.accepted_outer_one.public_supplier]===reuse.accepted_outer_one.full_used_type||g.full_public_types["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail"]===reuse.accepted_outer_one.full_used_type);
 add("same_actual_global_call",s.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n          (k-1) a L hca hp0).1"));
 add("no_private_branch_alias_public",!/\b(?:ZeroBranch|OneBranch)\b/.test(raw));
 add("corrected_fourth_current_body",s.includes(diag.correction.after)&&!s.includes(diag.correction.before));
 add("corrected_fourth_delta_only",diag.correction.after.replace("    (hrel : h ≤ lo)\n","")===diag.correction.before&&diag.correction.new_caller_premise===false&&diag.correction.new_public_premise===false);
 const ce=diag.correction.counterexample,{x,lo,h,f}=ce,alo=ce.a;
 add("preserved_counterexample",x===9&&alo===0&&lo===0&&h===1&&f===1&&alo===Math.floor((x+lo)/10)&&h===Math.floor((x+f)/10)&&(x+lo)%10+(9+9*lo+h)%10===9&&(x!==9*h||alo!==h||h>lo||h>f)&&!(h<=lo));
 add("same_cut_correction_supplied",s.includes("hh2 hh3 hh4 hec htLow htHigh he.symm")&&s.includes("carry p (L-3) ≤ carry p (L-2)"));
 add("required_correlated_conclusion",raw.includes("a ≤ c ∧ e ≤ c ∧ e ≤ f")&&raw.includes("fU ≤ b"));
 add("actual_row_times",["Canonical (orbit 196 (k-5)) u (W-2)","Canonical (orbit 196 (k-6)) v (W-2)","Canonical (orbit 196 (k-7)) r (W-2)","Canonical (orbit 196 (k-8)) z (W-3)","Canonical (orbit 196 (k-7)) r (W-3)"].every(t=>raw.includes(t)));
 add("exact_new_profile_words",["[6, 9, 5*b, 9]","[3, 4, 10, 9]","[12, 1+9*a, 9+9*c, 9*e]","[15, 3+9*a, 2+9*c, 7+9*e]"].every(t=>raw.includes(t)));
 add("both_clock_cases_explicit",raw.includes("((b = 0 ∧ (")&&raw.includes(")) ∨ (b = 1 ∧ (")&&raw.includes("carry (columnSum v (W-2)) (W-2) = 0"));
 add("width_margin_explicit",raw.includes("8 ≤ W")&&raw.split("5 ≤ W-3").length-1===2);
 add("reflection_width_proofs",s.includes("columnSum_symmetric r W 1")&&s.includes("columnSum_symmetric r (W-1) 0"));
 add("full_column_joins",raw.split("nextColumns").length-1===4&&raw.includes("nextColumns (columnSum v (W-2)) (W-2) i = columnSum u (W-2) i"));
 add("author_diagnostics_attributed",diag.native_acceptance===false&&diag.initial_assignments===2204&&diag.corrected_additional_assignments===304&&diag.current_failed_cases===0);
 add("source_packet_pending",api.native_acceptance===false&&api.current_cohort_change===false&&P(rec.checkpoint).native_acceptance!==true);
 for(const row of [...receipt.source_and_audit_readbacks,...receipt.documentary_readbacks]){
  const found=Object.values(rec).find(r=>r.commit===row.commit&&r.path===row.path);add("author_readback_binding_"+row.path.split("/").at(-1),!!found&&row.pass===true&&pin(found.pin,row));
 }
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,module,endpoints:[fqn],full_public_types:{[fqn]:trim},full_expanded_types:{[fqn]:expanded.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:expanded},arguments:{[fqn]:args},audit_applications:{[fqn]:auditUse},source_axiom_commands:sp.map(m=>m[1]),audit_axiom_commands:ap.map(m=>m[1]),type_pins:{[fqn]:H(trim)},raw_type_pins:{[fqn]:H(raw)},imports,declarations:decl};
}
function verifySourceReport(report,result,I){
 const checks=[],add=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("schema",report.schema==="p196-independent-source-api-review-v1");
 add("status",report.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("reviewed_pair",report.reviewed_commit===I.identity.pair);
 add("module",report.module===result.module);
 add("endpoints",eq(report.endpoints,result.endpoints));
 for(const role of ["source","audit"])add(role+"_pin_alias_origin",report[role].commit===I.identity.pair&&report[role].path===I.records[role].path&&["bytes","sha256","git_blob"].every(k=>report[role][k]===I.records[role].pin[k])&&report[role].git_blob_sha1===report[role].git_blob);
 add("imports",eq(report.imports,result.imports));
 add("full_public_types",eq(report.full_public_types,result.full_public_types));
 add("full_expanded_types",eq(report.full_expanded_types,result.full_expanded_types));
 add("raw_public_types",eq(report.raw_public_types,result.raw_public_types));
 add("raw_expanded_types",eq(report.raw_expanded_types,result.raw_expanded_types));
 add("expanded_flag",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("full_audit",report.full_audit===true);
 add("native_pending",report.native_acceptance===false);
 add("blockers",eq(report.blockers,[])&&report.checks_failed===0);
 add("source_commands",eq(report.source_axiom_commands,result.source_axiom_commands)&&report.source_axiom_commands_inside_namespace===true);
 add("audit_commands",eq(report.audit_axiom_commands,result.audit_axiom_commands));
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length};
}
const base=path.resolve(process.argv[2]||__dirname),read=n=>fs.readFileSync(path.join(base,n),"utf8");
const I=JSON.parse(read("REVIEW_INPUTS.json")),report=JSON.parse(read("COMBINED_REVIEW.json"));
const result=verifySurviving(I,H),contract=verifySourceReport(report,result,I);
const failures=[...result.checks,...contract.checks].filter(x=>x.status==="FAIL");
if(failures.length||result.checks_passed!==report.checks_passed)throw Error(JSON.stringify({failures,checks:result.checks_passed}));
process.stdout.write(JSON.stringify({source_static_checks:result.checks_passed,contract_checks:contract.checks_passed,failures:0,native_acceptance:false,reviewed_commit:report.reviewed_commit},null,2)+"\n");
