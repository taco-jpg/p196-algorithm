"use strict";
const {H}=require("./hash_runtime.cjs");
const {declarations,extract}=require("./source_helpers.cjs");
const M="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction";
const S="fc0768763f6e6286855c2af11ca79b1e28ce167b",A="f29f68e27175b4a3fd823970faae2830ba448ec4";
const FOUR=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
const CHANGED=["incoming_ten_thirteen_eight_one_or_ten_profile","incoming_five_six_fourteen_zero_or_four_profile","incoming_two_thirteen_six_ten_or_twelve_profile","actual196_one_five_twelve_nine_high_second_selection"];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,x)=>s.split(x).length-1;
function collector(){const checks=[];return{checks,check:(id,pass)=>checks.push({id,pass:!!pass}),result:()=>({checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks})};}
function run(input){
 const C=collector(),check=C.check,R=Object.fromEntries(input.records.map(x=>[x.name,x]));
 for(const r of input.records)check("whole-input:"+r.name,r.complete===true&&eq(H(r.content),r.pin));
 const s=R.source.content,o=R["old-source"].content,a=R.audit.content,delta=JSON.parse(R.delta.content),prov=JSON.parse(R.provenance.content);
 const api=JSON.parse(R.api.content),binding=JSON.parse(R.binding.content),oldApi=JSON.parse(R["old-api"].content),g=JSON.parse(R["old-genuine"].content);
 const cur=declarations(s),prev=declarations(o),pm=Object.fromEntries(prev.map(x=>[x.name,x]));
 const ex=extract(s,a,M),old=extract(o,a,M);
 check("source-original-audit-authority",R.source.ref===S&&R.audit.ref===A&&input.reviewed_commit===S);
 check("whole-source-pins",eq(H(o),delta.before_pin)&&eq(H(s),delta.after_pin));
 check("exact-byte-delta",H(s).bytes-H(o).bytes===205&&delta.byte_delta===205);
 check("original-audit-copy-literal",a===R["audit-copy"].content&&R.audit.pin.git_blob==="edd9eb22704517bf4a62e1634d7bae54f13c558d");
 check("four-whole-frames",delta.frames.length===4&&eq(delta.frames.map(x=>x.declaration),CHANGED));
 let forward=o,inverse=s;
 for(const f of delta.frames){
  check("before-frame-pin:"+f.id,eq(H(f.before),f.before_pin));
  check("after-frame-pin:"+f.id,eq(H(f.after),f.after_pin));
  check("single-frame-location:"+f.id,count(o,f.before)===1&&count(s,f.after)===1&&f.count===1);
  forward=forward.replace(f.before,f.after);
 }
 for(const f of [...delta.frames].reverse())inverse=inverse.replace(f.after,f.before);
 check("complete-forward-source",forward===s);check("complete-inverse-source",inverse===o);
 check("all-declaration-identities",cur.length===31&&prev.length===31&&eq(cur.map(x=>[x.name,x.private,x.kind]),prev.map(x=>[x.name,x.private,x.kind])));
 check("only-four-changed-bodies",eq(cur.filter(x=>x.text!==pm[x.name].text).map(x=>x.name),CHANGED));
 for(const d of cur){
  const p=pm[d.name],beforeHeader=p.text.slice(0,p.text.indexOf(":=")),afterHeader=d.text.slice(0,d.text.indexOf(":="));
  check("literal-header:"+d.name,beforeHeader===afterHeader);
  if(!CHANGED.includes(d.name))check("literal-unrelated-body:"+d.name,d.text===p.text);
 }
 const cm=Object.fromEntries(cur.map(x=>[x.name,x]));
 for(const name of CHANGED.slice(0,3)){
  const f=delta.frames.find(x=>x.declaration===name);
  check("private-true-equality-branch:"+name,f.after.includes("by_cases hnot : carry p L = 0\n    · exact hnot\n    apply False.elim"));
  check("private-negative-tail-identical:"+name,f.after.replace("    by_cases hnot : carry p L = 0\n    · exact hnot\n    apply False.elim\n","    by_contra hnot\n")===f.before);
  check("private-unchanged-remainder:"+name,cm[name].text.replace(f.after,f.before)===pm[name].text);
 }
 const sf=delta.frames[3];
 check("public-positive-branch",sf.after==="  intro ha1\n  by_cases hbnot : b = 1\n  · exact hbnot\n  apply False.elim\n");
 check("public-complete-proof-inverse",cm[CHANGED[3]].text.replace(sf.after,sf.before)===pm[CHANGED[3]].text);
 check("public-negative-arithmetic-tail",cm[CHANGED[3]].text.slice(cm[CHANGED[3]].text.indexOf("  have hb0"))===pm[CHANGED[3]].text.slice(pm[CHANGED[3]].text.indexOf("  have hb0")));
 check("four-by-contra-sites-removed",(o.match(/\bby_contra\b/g)||[]).length===4&&!/\bby_contra\b/.test(s));
 check("no-placeholder-or-unavailable-tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|norm_num)\b/.test(s.replace(/#print axioms[^\n]*/g,"")));
 check("imports-literal",eq([...s.matchAll(/^import .+$/gm)].map(x=>x[0]),[...o.matchAll(/^import .+$/gm)].map(x=>x[0])));
 check("options-literal",eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...o.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 check("source-prints-literal",eq([...s.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]),[...o.matchAll(/^#print axioms .+$/gm)].map(x=>x[0])));
 check("historical-genuine-source-binding",g.source.commit===R["old-source"].ref&&g.source.path===R["old-source"].path&&["bytes","sha256","git_blob"].every(k=>g.source[k]===R["old-source"].pin[k]));
 check("historical-genuine-audit-binding",g.audit.commit===A&&g.audit.path===R.audit.path&&["bytes","sha256","git_blob"].every(k=>g.audit[k]===R.audit.pin[k]));
 check("historical-genuine-not-upgraded",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&prov.previous_genuine.applies_to_new_source===false);
 for(const key of FOUR){
  check("complete-type-invariance:"+key,eq(ex[key],old[key]));
  check("current-api-map:"+key,eq(ex[key],api[key]));
  check("current-binding-map:"+key,eq(ex[key],binding[key]));
  check("historical-genuine-map:"+key,eq(ex[key],g[key])&&eq(ex[key],oldApi[key]));
 }
 for(const [label,v] of [["api",api],["binding",binding]]){
  check(label+":source-origin",v.source_origin===S&&v.source.commit===S&&v.source.path===R.source.path&&["bytes","sha256","git_blob"].every(k=>v.source[k]===R.source.pin[k]));
  check(label+":original-audit",v.audit_origin===A&&v.audit.commit===A&&v.audit.path===R.audit.path&&["bytes","sha256","git_blob"].every(k=>v.audit[k]===R.audit.pin[k]));
  check(label+":count",typeof v.explicit_imported_types==="number"&&v.explicit_imported_types===4);
  check(label+":endpoints",eq(v.endpoints,ex.endpoints));
  check(label+":callers",eq(v.argument_order,ex.argument_order)&&eq(v.explicit_argument_counts,ex.explicit_argument_counts));
  check(label+":native-pending",v.native_acceptance===false);
 }
 ex.endpoints.forEach((name,i)=>{
  check("raw-size:"+name,H(ex.raw_public_types[name]).bytes===[197,211,244,1225][i]);
  check("full-audit-exact:"+name,ex.raw_public_types[name]===ex.raw_expanded_types[name]);
  check("imported-call:"+name,ex.calls[name]?.name===name&&eq(ex.calls[name]?.args,ex.argument_order[name]));
  check("caller-count:"+name,ex.explicit_argument_counts[name]===[7,8,11,9][i]);
 });
 check("same-selection-witness-unmodified",ex.raw_public_types[ex.endpoints[3]].includes("Canonical (orbit 196 (k-1)) p (W-1)")&&ex.raw_public_types[ex.endpoints[3]].includes("[1,a,b,c,t] ∧ (a = 1 → b = 1)"));
 check("source-review-strict-origin-contract",R["strict-adapter"].content.includes('all(value == expected_commit for value in values)')&&R["strict-adapter"].content.includes('entry["path"]'));
 check("current-compatibility-sites-zero",api.known_by_contra_sites_remaining===0);
 return {...C.result(),interfaces:ex,changed_declarations:CHANGED,unchanged_headers:31,unchanged_declarations:27,unchanged_public_proofs:3,raw_type_lengths:ex.endpoints.map(x=>H(ex.raw_public_types[x]).bytes),native_acceptance:false};
}
function reportContract(report,input){
 const C=collector(),check=C.check,R=Object.fromEntries(input.records.map(x=>[x.name,x])),ex=extract(R.source.content,R.audit.content,M);
 check("standard-schema",report.schema==="p196-independent-source-api-review-v1");
 check("pending-status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0);
 check("current-snapshot",report.reviewed_commit===S);
 check("module-endpoints",report.module===M&&eq(report.endpoints,ex.endpoints));
 check("no-blockers",eq(report.blockers,[])&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const [role,origin] of [["source",S],["audit",A]]){
  for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"])check("string-alias:"+alias,report[alias]===origin&&typeof report[alias]==="string");
  check("nested-origin:"+role,report[role].commit===origin);
  check("nested-path:"+role,report[role].path===R[role].path);
  for(const key of ["bytes","sha256","git_blob"])check("nested-pin:"+role+":"+key,report[role][key]===R[role].pin[key]);
 }
 for(const key of FOUR)check("all-type-map:"+key,eq(report[key],ex[key]));
 check("numeric-imported-four",report.explicit_imported_types===4&&typeof report.explicit_imported_types==="number");
 check("complete-counts",report.full_type_count===4&&report.full_endpoint_count===4);
 check("argument-vectors",eq(report.argument_order,ex.argument_order));
 check("argument-counts",eq(report.explicit_argument_counts,ex.explicit_argument_counts));
 check("independent-current-delta",report.independence.current_repair_author==="/root/verification_access"&&report.independence.reviewer==="/root/v1_minimal_review"&&report.independence.current_repair_authorship===false);
 check("qualified-historical-baseline",report.review_basis.historical_whole_genuine_reused===true&&report.review_basis.historical_genuine_reexecuted===false&&report.review_basis.current_delta_reviewed_independently===true);
 check("four-sites-resolved",report.compatibility_sites_resolved===4&&report.known_by_contra_sites_remaining===0);
 check("zero-prohibited-actions",Object.values(report.action_counts).every(x=>x===0));
 check("unchanged-candidate",report.source_modified===false&&report.audit_modified===false);
 check("substantive-findings",report.findings.length===8);
 return C.result();
}
module.exports={run,reportContract};
