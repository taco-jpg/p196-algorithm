"use strict";
const {H}=require("./hash_runtime.cjs");
const MODULE="P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthLowerBound";
const ORIGIN="f2a62dfbc499e2f7972779ba728f86b2aa065954";
const NAMES=["actual196_ten_thirteen_seven_fourth_ge_twelve","actual196_ten_thirteen_seven_two_or_eleven_impossible"];
const ENDPOINTS=NAMES.map(n=>MODULE+"."+n);
const FOUR=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}
function collector(){const checks=[];return{checks,check:(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})}),result:()=>({checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks})};}
function run(input){
 const C=collector(),check=C.check,R=Object.fromEntries(input.records.map(r=>[r.name,r]));
 for(const r of input.records)check("whole-input:"+r.name,r.complete===true&&eq(H(r.content),r.pin));
 check("distinct-input-names",Object.keys(R).length===14&&input.records.length===14);
 const s=R.source.content,a=R.audit.content,api=JSON.parse(R.api.content),binding=JSON.parse(R.binding.content);
 const prov=JSON.parse(R.provenance.content),frames=JSON.parse(R.construction.content),ex=extract(s,a,MODULE);
 const d=Object.fromEntries(declarations(s).map(x=>[x.name,x])),donor=Object.fromEntries(declarations(R.donor.content).map(x=>[x.name,x])),partial=Object.fromEntries(declarations(R.partial.content).map(x=>[x.name,x]));
 check("exact-source-origin",R.source.ref===ORIGIN&&R.audit.ref===ORIGIN&&input.reviewed_commit===ORIGIN);
 check("source-pin",eq(R.source.pin,{bytes:20515,sha256:"9bdca9be00fe3b27e32a6e09b89e233cf47b02f32c56ee50b9553229ca09ba59",git_blob:"a8c778ef5968cb5da0966d7224a63f1edbba1b01"}));
 check("original-audit-pin",eq(R.audit.pin,{bytes:1236,sha256:"4f7e9ba7f5946ddb5bbcda665b482963bd499d85f1a60b6cd98a33410662e6a6",git_blob:"07e281cc68701f36d0eff5b1022e0351b01ecd32"}));
 check("declaration-inventory",Object.keys(d).length===27&&Object.values(d).filter(x=>x.private).length===25);
 check("exact-imports",eq([...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction"]));
 check("explicit-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 check("no-proof-placeholder-or-new-axiom",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/#print axioms[^\n]*/g,"")));
 check("current-compatibility-patterns",!/\b(by_contra|norm_num)\b/.test(s));
 check("only-two-public-types",eq(ex.endpoints,ENDPOINTS));
 for(const [label,record] of [["api",api],["binding",binding]]){
  check(label+":module",record.module===MODULE);
  check(label+":endpoints",eq(record.endpoints,ENDPOINTS));
  check(label+":explicit-imported-count",record.explicit_imported_types===2&&typeof record.explicit_imported_types==="number");
  check(label+":pending-dependency",record.dependency_compatibility_pending===true&&record.native_acceptance===false);
  for(const role of ["source","audit"]){
   check(label+":"+role+":origin",record[role+"_origin"]===ORIGIN&&record[role].commit===ORIGIN);
   check(label+":"+role+":full-file",record[role].path===R[role].path&&Object.keys(R[role].pin).every(k=>record[role][k]===R[role].pin[k]));
  }
  for(const key of FOUR)check(label+":"+key,eq(record[key],ex[key]));
  check(label+":argument-order",eq(record.argument_order,ex.argument_order));
  check(label+":argument-counts",eq(record.explicit_argument_counts,ex.explicit_argument_counts));
 }
 ENDPOINTS.forEach((n,i)=>{
  check("full-type-equality:"+n,ex.full_public_types[n]===ex.full_expanded_types[n]&&ex.raw_public_types[n]===ex.raw_expanded_types[n]);
  check("exact-raw-size:"+n,H(ex.raw_public_types[n]).bytes===[213,252][i]);
  check("explicit-caller-vector:"+n,eq(ex.argument_order[n],i===0?["k","W","d","hcanon","hW","h0","h1","h2"]:["k","W","d","c","hcanon","hW","hc","h0","h1","h2","h3"]));
  check("audit-application:"+n,ex.calls[n]?.name===n&&eq(ex.calls[n]?.args,ex.argument_order[n]));
  check("source-print:"+n,[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]).filter(x=>x===n).length===1);
  check("audit-print:"+n,[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]).filter(x=>x===n).length===1);
 });
 check("nineteen-literal-utilities",prov.literal_declarations.length===19);
 for(const p of prov.literal_declarations){
  check("literal-donor:"+p.name,d[p.name]?.text===donor[p.name]?.text);
  check("declaration-pin:"+p.name,eq(H(d[p.name].text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 }
 check("three-original-inequalities",prov.new_scalar_checkpoint.declarations.length===3);
 for(const p of prov.new_scalar_checkpoint.declarations){
  check("literal-partial:"+p.name,d[p.name]?.text===partial[p.name]?.text);
  check("scalar-declaration-pin:"+p.name,eq(H(d[p.name].text),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 }
 check("first-bound-entire-statement",d.first_small_fourth.text.includes("(hy : y ≤ 11) (h : NgCell x 1 1 y a b)")&&d.first_small_fourth.text.includes("x ≤ 15"));
 check("second-bound-entire-statement",d.second_small_fourth.text.includes("(hy : y ≤ 15) (h : NgCell x 0 0 y a b)")&&d.second_small_fourth.text.includes("x ≤ 7"));
 check("third-bound-entire-statement",d.third_small_fourth.text.includes("(hy : y ≤ 7) (h : NgCell x 1 0 y a b)")&&d.third_small_fourth.text.includes("x ≤ 3"));
 check("third-bound-keeps-named-bit-cases",d.third_small_fourth.text.includes("rcases ha01 with ha0 | ha1")&&d.third_small_fourth.text.includes("rw [ha0] at hl he")&&d.third_small_fourth.text.includes("rw [ha1] at hl he"));
 const expectedProfiles=[
  {input:[10,13,7],output:[5,6,13],upper:11,next:15,low:1,high:1,lo:"[0,0,0,1]",hi:"[0,0,1,1]",exclude:"growing_ten_thirteen_impossible",scalar:"first_small_fourth"},
  {input:[5,6,13],output:[2,13,6],upper:15,next:7,low:0,high:0,lo:"[0,0,1,0]",hi:"[0,1,0,0]",exclude:"growing_five_six_high_third_impossible",scalar:"second_small_fourth"},
  {input:[2,13,6],output:[1,6,13],upper:7,next:3,low:1,high:0,lo:"[0,0,0,1]",hi:"[0,0,1,0]",exclude:"growing_two_thirteen_impossible",scalar:"third_small_fourth"}
 ];
 check("three-profile-count",frames.profiles.length===3);
 frames.profiles.forEach((f,i)=>{
  const p=d[f.name].text,e=expectedProfiles[i];
  check("profile-whole:"+f.name,p===f.complete_new_declaration&&eq(H(p),f.complete_new_declaration_pin));
  check("profile-prefix-pin:"+f.name,eq(H(f.retained_prefix),f.retained_prefix_pin));
  check("profile-prefix-donor-current:"+f.name,donor[f.donor_name].text.includes(f.retained_prefix)&&p.includes(f.retained_prefix));
  check("profile-mathematical-map:"+f.name,eq(f.input_prefix,e.input)&&eq(f.output_prefix,e.output)&&f.input_fourth_upper===e.upper&&f.output_fourth_upper===e.next&&f.fourth_cell.low===e.low&&f.fourth_cell.high===e.high);
  check("profile-fourth-cell:"+f.name,p.includes("NgCell (p 3) "+e.low+" "+e.high+" (nextColumns p L 3)")&&p.includes(e.scalar+" _ _ _ _ h3 hcell3"));
  check("profile-retained-ports:"+f.name,p.includes("= "+e.lo)&&p.includes("= "+e.hi));
  check("profile-growing-alternative-excluded:"+f.name,p.includes(e.exclude+" p L ha _hL hg h0 h1"));
  check("profile-width-boundary:"+f.name,p.includes("(_hL : 4 ≤ L)")&&p.includes("ng_cell p L 3 "));
 });
 const main=d[NAMES[0]].text;
 check("all-three-actual-predecessor-calls",(main.match(/\bactual_predecessor\b/g)||[]).length===3);
 check("positive-clock-each-step",(main.match(/\bactual_positive_clock\b/g)||[]).length===3);
 for(const [w,clock,canon] of [["P","k","hcanon"],["Q","(k-1)","hcanP"],["R","((k-1)-1)","hcanQ"]]){
  check("same-actual-clock:"+w,main.includes("actual_predecessor "+clock+" W "));
  check("same-full-join-four-coordinates:"+w,[0,1,2,3].every(j=>main.includes("hjoin"+w+" "+j+" hfit"+j)));
  check("same-width-substitution:"+w,main.includes("simpa only [nextWidth,if_pos hng"+w+"] using hnext"+w));
 }
 check("terminal-same-R-exact-call",main.includes("(((k-1)-1)-1) W r hcanR hW hr0 hr1 hr2"));
 check("terminal-bound-contradiction",main.includes("(Nat.le_trans hbound hr3)")&&main.includes("¬ (7 : Nat) ≤ 3"));
 check("caller-width-five-only",ex.full_public_types[ENDPOINTS[0]].includes("(hW : 5 ≤ W)")&&!/\(hk/.test(ex.full_public_types[ENDPOINTS[0]]));
 check("no-chosen-width-or-clock",!main.includes("canonical_exists")&&!main.includes("orbit 196 0"));
 check("small-fourth-composition-map",eq(frames.actual_composition.fourth_upper_sequence,[11,15,7,3])&&frames.actual_composition.terminal_existing_lower===7&&frames.actual_composition.terminal_witness==="r");
 check("corollary-two-correlated-values",ex.full_public_types[ENDPOINTS[1]].includes("(hc : c ≤ 1)")&&ex.full_public_types[ENDPOINTS[1]].includes("columnSum d W 3 = 2+9*c")&&d[NAMES[1]].text.includes("k W d hcanon hW h0 h1 h2"));
 const lm="P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction",lower=extract(R["lower-source"].content,R["lower-audit"].content,lm),lr=JSON.parse(R["lower-genuine"].content),la=JSON.parse(R["lower-api"].content),ln=lm+".actual196_one_six_thirteen_fourth_ge_seven";
 check("lower-genuine-exact-source",lr.source.commit===R["lower-source"].ref&&lr.source.path===R["lower-source"].path&&Object.keys(R["lower-source"].pin).every(k=>lr.source[k]===R["lower-source"].pin[k]));
 check("lower-genuine-original-audit",lr.audit.commit===R["lower-audit"].ref&&lr.audit.path===R["lower-audit"].path&&Object.keys(R["lower-audit"].pin).every(k=>lr.audit[k]===R["lower-audit"].pin[k]));
 check("lower-genuine-status-qualified",lr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&lr.native_acceptance===false);
 for(const key of FOUR)check("consumed-lower-type:"+key,lower[key][ln]===lr[key][ln]&&lower[key][ln]===la[key][ln]);
 check("lower-callers-exact",eq(lower.argument_order[ln],["k","W","d","hcanon","hW","h0","h1","h2"])&&eq(lower.calls[ln]?.args,lower.argument_order[ln]));
 check("lower-matches-SAME-terminal",lower.full_public_types[ln].includes("(hW : 5 ≤ W)")&&lower.full_public_types[ln].includes("7 ≤ columnSum d W 3")&&lower.full_public_types[ln].includes("columnSum d W 2 = 13"));
 const lowerDecl=declarations(R["lower-source"].content);
 const sites=lowerDecl.filter(x=>/\bby_contra\b/.test(x.text)).map(x=>x.name);
 check("four-known-compatibility-sites",eq(sites,["incoming_ten_thirteen_eight_one_or_ten_profile","incoming_five_six_fourteen_zero_or_four_profile","incoming_two_thirteen_six_ten_or_twelve_profile","actual196_one_five_twelve_nine_high_second_selection"]));
 check("dependency-warning-retained",prov.imported_lower_bound.known_compatibility_obligations.length===4&&api.dependency_compatibility_pending&&binding.dependency_compatibility_pending&&s.includes("four separately recorded Std compatibility obligations"));
 const adapter=R["strict-adapter"].content;
 check("strict-adapter-source-origin-contract",adapter.includes('entry["path"]')&&adapter.includes('all(value == expected_commit for value in values)'));
 check("strict-adapter-all-types-contract",FOUR.every(k=>adapter.includes(k))&&adapter.includes('"SOURCE_API_PASS_NATIVE_PENDING"'));
 return {...C.result(),interfaces:ex,dependency_compatibility_sites:sites,action_counts:{lean:0,scalar_census:0,old_suite_replays:0,original_reads:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0}};
}
function reportContract(report,input){
 const C=collector(),check=C.check,R=Object.fromEntries(input.records.map(r=>[r.name,r])),ex=extract(R.source.content,R.audit.content,MODULE);
 check("standard-schema",report.schema==="p196-independent-source-api-review-v1");
 check("current-pending-status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_failed===0&&report.native_acceptance===false);
 check("snapshot-exact",report.reviewed_commit===ORIGIN);
 check("module-endpoints",report.module===MODULE&&eq(report.endpoints,ENDPOINTS));
 check("no-current-candidate-blocker",eq(report.blockers,[])&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("not-native-ready",report.native_ready===false&&report.dependency_compatibility_pending===true);
 for(const role of ["source","audit"]){
  for(const alias of [role+"_origin",role+"_origin_commit",role+"_snapshot"])check("string-alias:"+alias,typeof report[alias]==="string"&&report[alias]===ORIGIN);
  check("nested-origin:"+role,report[role].commit===ORIGIN);
  check("nested-path:"+role,report[role].path===R[role].path);
  for(const key of ["bytes","sha256","git_blob"])check("nested-pin:"+role+":"+key,report[role][key]===R[role].pin[key]);
 }
 for(const key of FOUR)check("complete-map:"+key,eq(report[key],ex[key]));
 check("numeric-imported-types",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===2);
 check("full-counts",report.full_type_count===2&&report.full_endpoint_count===2);
 check("all-caller-vectors",eq(report.argument_order,ex.argument_order));
 check("all-caller-counts",eq(report.explicit_argument_counts,ex.explicit_argument_counts));
 check("declared-four-sites",report.dependency_compatibility_obligations[0].sites.length===4&&report.dependency_compatibility_obligations[0].owner==="/root/verification_access");
 check("prior-author-review-disclosure",report.independence.source_author==="/root/verification_access"&&report.independence.current_source_authorship===false&&report.independence.reviewer==="/root/v1_minimal_review");
 check("whole-source-review",report.scope.whole_current_source===true&&report.scope.public_endpoints===2&&report.scope.private_declarations===25);
 check("zero-prohibited-actions",Object.values(report.action_counts).every(v=>v===0));
 check("substantive-findings",report.findings.length===14);
 check("original-source-audit-unchanged",report.source_modified===false&&report.audit_modified===false);
 return C.result();
}
module.exports={run,reportContract,extract,declarations};
