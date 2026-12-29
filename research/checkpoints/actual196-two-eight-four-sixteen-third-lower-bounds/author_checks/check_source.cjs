"use strict";
const {H}=require("./hash_runtime.cjs");
function delimiters(s){
 const stack=[],errors=[];let block=0,line=false,string=false,escape=false;
 const pairs={")":"(","]":"[","}":"{"};
 for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;continue;}
  if(block){if(c==="/"&&n==="-"){block++;i++;}else if(c==="-"&&n==="/"){block--;i++;}continue;}
  if(string){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')string=false;continue;}
  if(c==="-"&&n==="-"){line=true;i++;continue;}
  if(c==="/"&&n==="-"){block=1;i++;continue;}
  if(c==='"'){string=true;continue;}
  if("([{".includes(c))stack.push({char:c,index:i,line:s.slice(0,i).split("\n").length});
  else if(pairs[c]){const last=stack.pop();if(!last||last.char!==pairs[c])errors.push({char:c,index:i});}
 }
 return {unmatched:stack,errors,unterminated_block:block,unterminated_string:string};
}
function run(input){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const refs=Object.fromEntries(input.refs.map(r=>[r.id,r])),txt=id=>refs[id].text,js=id=>JSON.parse(txt(id));
 for(const r of input.refs){ck("whole-pin/"+r.id,eq(H(r.text),r.pin));ck("ordinary-origin/"+r.id,(/^[a-f0-9]{40}$/.test(r.origin.commit||"")||/^[a-f0-9]{40}$/.test(r.origin.git_blob||""))&&r.actual_git_blob===r.pin.git_blob);}
 const s=txt("current/sources/TwoEightFourSixteenThirdLowerBounds.lean.txt"),a=txt("current/sources/ImportedAudit.lean.txt"),inv=js("current/TYPE_INVENTORY.json"),api=js("current/API_BINDINGS.json"),binding=js("current/ACTUAL_SOURCE_BINDING.json"),status=js("current/SOURCE_STATUS.json"),dep=js("current/DEPENDENCY_BINDINGS.json"),prov=js("current/HELPER_PROVENANCE.json");
 for(const [name,t]of [["source",s],["audit",a]]){const d=delimiters(t);ck("complete-delimiters/"+name,!d.unmatched.length&&!d.errors.length&&!d.unterminated_block&&!d.unterminated_string);ck("no-placeholder/"+name,!/(^|\s)(sorry|admit)\b|^axiom\b/m.test(t));ck("safe-elaboration/"+name,t.includes("set_option autoImplicit false")&&t.includes("set_option Elab.async false")&&!/set_option\s+(linter|warningAsError)/.test(t));}
 const declarations=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_']+)/gm)];ck("all18-declarations",declarations.length===18);ck("two-public-declarations",declarations.filter(x=>!x[1]).length===2);ck("twelve-literal-helpers",prov.literal_helpers.length===12);
 for(const d of prov.literal_helpers){const original=d.name==="growing_two_second"?txt("donor/two-eight-source"):txt("donor/c189-source");ck("helper-current-literal/"+d.name,s.includes(d.body));ck("helper-original-position/"+d.name,original.slice(d.start_utf16,d.end_utf16)===d.body);ck("helper-pin/"+d.name,eq(H(d.body),d.pin));ck("helper-unique/"+d.name,s.split(d.body).length===2);}
 const eps=inv.endpoints;ck("two-full-interfaces",eps.length===2&&api.explicit_imported_types===2&&api.full_type_count===2);
 for(let i=0;i<eps.length;i++){const e=eps[i],short=e.split(".").pop(),start=s.indexOf("theorem "+short)+("theorem "+short).length,raw=s.slice(start,s.indexOf(":=",start)),ex=[...a.matchAll(/^example\b/gm)][i],ar=a.slice(ex.index+"example".length,a.indexOf(":=",ex.index));ck("source-and-audit-type/"+e,raw===inv.raw_public_types[e]&&ar===raw);for(const obj of [api,inv])for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])ck((obj===api?"api/":"inventory/")+key+"/"+e,obj[key][e]=== (key.startsWith("raw_")?raw:raw.trim()));ck("width-and-head-only/"+e,raw.includes("(hW : 5 ≤ W)")&&!/\bh[23]\b/.test(raw));ck("seven-caller-order/"+e,eq(api.argument_order[e],["k","W","d","hcanon","hW","h0","h1"])&&api.explicit_argument_counts[e]===7);ck("audit-call/"+e,a.includes("exact "+e+" "+api.argument_order[e].join(" ")));ck("print-commands/"+e,s.split("#print axioms "+e).length===2&&a.split("#print axioms "+e).length===2);ck("raw-bytes/"+e,H(raw).bytes===[179,180][i]);const d=delimiters(raw);ck("type-balanced/"+e,!d.unmatched.length&&!d.errors.length);}
 ck("first-conclusion",inv.raw_public_types[eps[0]].endsWith("4 ≤ columnSum d W 2 "));ck("second-conclusion",inv.raw_public_types[eps[1]].endsWith("8 ≤ columnSum d W 2 "));
 const imports=s.match(/^import .+$/gm).map(x=>x.slice(7));ck("exact-imports",eq(imports,dep.direct_imports)&&eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));ck("no-unaccepted-import",dep.unaccepted_lean_imports.length===0);
 const union=js("accepted/union139");ck("accepted-inventory-count",union.providers.length===139);
 for(const p of dep.direct_accepted_providers){ck("literal-provider-row/"+p.module,eq(p,union.providers.find(x=>x.module===p.module)));const id=p.module.endsWith("Actual196OuterOneGlobal")?"accepted/outer-one":"accepted/foundation";ck("accepted-source/"+p.module,refs[id].pin.bytes===p.source.bytes&&refs[id].pin.sha256===p.source.sha256&&refs[id].pin.git_blob===p.source.git_blob);}
 const outer=txt("accepted/outer-one"),os=outer.indexOf("theorem actual196_outer_one_tail")+"theorem actual196_outer_one_tail".length,oraw=outer.slice(os,outer.indexOf(":=",os));ck("complete-accepted-tail-type",oraw===dep.consumed_actual_api.raw_type&&oraw.trim()===dep.consumed_actual_api.full_type);ck("accepted-tail-caller-order",eq(dep.consumed_actual_api.argument_order,["t","d","W","hc","hzero"])&&dep.consumed_actual_api.explicit_argument_count===5);
 const patterns={
 "same-actual-outer-tail":"Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) p W hp hp0'",
 "positive-second-tail-projection":"have hlower := (htail.2.2.2 hpos).1",
 "same-current-row-recursion":"actual196_two_eight_third_ge_four (k-1) W p hp hW hp0' hp1'",
 "even-first-high-carry":"have hh1z : carry p (L-1) = 0 := hh1.trans hy0",
 "even-second-high-carry":"have hh2z : carry p (L-2) = 0 := hh2.trans hy1",
 "third-nongrowing-cell":"ng_cell p L 2 0 0 (nextColumns p L 2)",
 "growing-head-eleven":"have hp0 : p 0 = 11 := by omega",
 "high-first-index":"let a := carry p (L-1)",
 "high-second-index":"let b := carry p (L-2)",
 "high-transition-first":"high_transition p L 1 ha",
 "literal-second-call":"growing_two_second (p 1) a b\n    (ha.2.2.1 1 (by omega)) hab hbb ht1 he1",
 "low-second-definition":"change (p 1+carry p 1)/10 = a\n    rw [hl1]\n    exact hl2raw",
 "growing-third-emission":"nextColumns p L 2 = (p 2+a)%10+(6+9*a+b)%10",
 "bit-split-Lean-proof-text":"rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;> decide",
 "growing-third-current-join":"have he2 := hpjoin 2 (by omega)",
 "head-four-source-thirteen":"have hp0 : p 0 = 13 := by omega",
 "second-sixteen-correct-reflection":"16 = (p 1+1)%10+(13+carry p (L-1))%10",
 "high-bit-split":"carry p (L-1) = 0 ∨ carry p (L-1) = 1",
 "first-remainder-bound":"Nat.mod_lt (p 1+1) (by decide : 0 < 10)"
 };for(const[k,v]of Object.entries(patterns))ck("construction/"+k,s.includes(v));
 for(const[k,p]of [["two-actual-predecessors","actual_predecessor k W d hkpos hcanon hW"],["two-positive-clocks","have hkpos := actual_positive_clock k W d hcanon hW"],["two-third-joins","rw [hpjoin 2 (by omega)] at hp2"],["two-equal-width-identifications","simpa only [nextWidth,if_pos hng] using hpnext"]])ck(k,s.split(p).length===3);
 ck("source-origin",api.source_origin===input.candidate.core&&binding.source_origin===input.candidate.core);ck("audit-origin",api.audit_origin===input.candidate.core&&binding.audit_origin===input.candidate.core);for(const[k,t]of [["source",s],["audit",a]])ck(k+"-actual-pin",eq(H(t),{bytes:api[k].bytes,sha256:api[k].sha256,git_blob:api[k].git_blob}));
 ck("core-parent",input.metadata.core_commit.parents.length===1&&input.metadata.core_commit.parents[0].sha===input.candidate.parent);ck("core-tree",input.metadata.core_commit.tree.sha===input.candidate.tree&&binding.source_tree===input.candidate.tree);ck("core-subtree",binding.source_subtree===input.candidate.subtree);
 for(const r of input.refs.filter(r=>r.id.startsWith("current/")&&r.origin.commit===input.candidate.core)){const p=r.origin.path.slice(input.candidate.prefix.length+1),e=input.metadata.core_prefix_tree.tree.find(x=>x.path===p);ck("actual-leaf/"+p,e&&e.sha===r.pin.git_blob&&e.size===r.pin.bytes);}
 ck("native-and-review-pending",!status.native_acceptance&&!binding.native_acceptance&&status.independent_review==="PENDING"&&binding.independent_review==="PENDING");ck("fixed-six-unchanged",status.fixed_six_scope_changed===false);ck("all-operation-zero",Object.values(status.operations).every(x=>x===0));ck("no-diagnostics",prov.old_scalar_suite_replays===0&&prov.new_scalar_diagnostics===0);ck("composition-owner-disjoint",js("current/CONSTRUCTION.json").scope.includes("V1")&&js("current/OWNERSHIP_AND_DEDUP.json").scope.includes("V1-owned"));
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-general-third-lower-bound-author-checks-v1",task:"M192",status:failures.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,qualification:"Current complete source/API/provenance and same-history construction checks only. No Lean elaboration, scalar diagnostic, accepted proof, old suite, native, parser, original or archive execution."};
}
module.exports={run};
