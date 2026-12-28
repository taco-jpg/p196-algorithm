function checkSource(I,B,A,H) {
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),count=(s,t)=>s.split(t).length-1;
 const check=(id,passed,evidence)=>rows.push({id,passed:!!passed,...(evidence===undefined?{}:{evidence})});
 function pin(id,s,p){const h=H(s);for(const k of ["bytes","sha256","git_blob"])check(id+"/"+k,h[k]===p[k]);}
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error("Missing declaration "+n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const doc=d.lastIndexOf("\n/--");if(doc>=0)d=d.slice(0,doc);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n),a=d.indexOf(n)+n.length,b=d.indexOf(":= by");if(b<a)throw Error("Type separator");return d.slice(a,b);}
 function args(t){const out=[];let i=0;while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Explicit parameter start");let j=i+1,depth=1;while(j<t.length&&depth){if(t[j]==="(")depth++;if(t[j]===")")depth--;j++;}if(depth)throw Error("Parameter end");const b=t.slice(i+1,j-1),c=b.indexOf(":");if(c<0)throw Error("Parameter type");out.push(...b.slice(0,c).trim().split(/\s+/));i=j;}return out;}
 function examples(s){const starts=[...s.matchAll(/^example(?=\s)/gm)];return starts.map((m,i)=>{let b=s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length);const p=b.indexOf("\n#print ");if(p>=0)b=b.slice(0,p);const e=b.indexOf(":= by"),c=/^exact\s+(\S+)\s+([\s\S]+)$/.exec(b.slice(e+5).trim());if(e<7||!c)throw Error("Audit example");return {type:b.slice(7,e),endpoint:c[1],args:c[2].trim().split(/\s+/)};});}
 function balanced(s){let d=0;for(const c of s){if(c==="(")d++;if(c===")")d--;if(d<0)return false;}return d===0;}
 for(const [k,r]of Object.entries(I.references)){check("input/ordinary/"+k,!/\.(?:olean|trace|zip|tar)(?:\.|$)|(?:^|\/)(?:ORIGINAL_LOG|FAILED_COMPILE_EXCERPT)\.txt$/.test(r.path));pin("input/"+k,B[k],r);}
 for(const [k,m]of Object.entries(I.actual_metadata))pin("actual-metadata/"+k,m.body,m.pin);
 const M=Object.fromEntries(Object.entries(I.actual_metadata).map(([k,m])=>[k,JSON.parse(m.body)])),S=B.source,U=B.audit,St=JSON.parse(B.status),D=JSON.parse(B.donors),E=JSON.parse(B.extension),O=JSON.parse(B.obligations),PD=JSON.parse(B["parent-api"]),DD=JSON.parse(B.dedup);
 check("core/actual-sha",M["core-meta"].sha===I.source_core);check("core/actual-tree",M["core-meta"].tree.sha===I.source_tree);
 check("core/sole-partial-parent",eq(M["core-meta"].parents.map(x=>x.sha),[I.source_parent]));
 check("core/previous-eight-additions",M["previous-core-diff"].files.length===8&&M["previous-core-diff"].files.every(x=>x.status==="added"&&x.filename.startsWith(I.source_prefix+"/")));
 check("core/current-exact-nine-delta",M["core-diff"].files.length===9&&M["core-diff"].files.filter(x=>x.status==="modified").length===4&&M["core-diff"].files.filter(x=>x.status==="added").length===5);
 check("core/previous-actual-parent",M["previous-core-meta"].sha===I.source_parent&&M["previous-core-diff"].sha===I.source_parent);
 for(const k of ["source","audit","status","donors","extension","obligations","dedup","math",...I.current_added_core_references]){const r=I.references[k],f=M["core-diff"].files.find(x=>x.filename===r.path)||M["previous-core-diff"].files.find(x=>x.filename===r.path);check("actual-core-leaf/"+k,!!f&&f.sha===H(B[k]).git_blob);}
 check("source/namespace",S.includes("\nnamespace "+I.module+"\n")&&S.includes("\nend "+I.module+"\n"));
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 check("source/exact-three-imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourSevenFourteenFifteenClosedReturn"]));
 check("source/api-import-equality",eq(imports,A.direct_imports));
 check("audit/sole-target-import",eq([...U.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("strict-source-audit-option/"+x,S.includes(x)&&U.includes(x));
 check("source/no-hole",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^axiom /m.test(S));
 check("source/std-compatible-cases",!/\bby_contra\b/.test(S));
 const ds=[...S.matchAll(/^(private )?(theorem|def) (\w+)/gm)];
 check("source/65-whole-declarations",ds.length===65);
 check("source/public-exact-five",eq(ds.filter(x=>!x[1]).map(x=>I.module+"."+x[3]),A.endpoints));
 check("source/private-sixty",ds.filter(x=>x[1]).length===60);
 for(const k of ["source_origin","source_origin_commit","reviewed_commit"])check("api/strict-origin-alias/"+k,typeof A[k]==="string"&&A[k]===I.source_core);
 for(const k of ["audit_origin","audit_origin_commit"])check("api/strict-origin-alias/"+k,typeof A[k]==="string"&&A[k]===I.references.audit.commit);
 check("api/exact-source-path",A.source_origin_path===I.references.source.path&&A.source.path===I.references.source.path);
 check("api/exact-audit-path",A.audit_origin_path===I.references.audit.path&&A.audit.path===I.references.audit.path);
 pin("api/source",S,A.source);pin("api/audit",U,A.audit);
 check("api/numeric-five",A.explicit_imported_types===5&&typeof A.explicit_imported_types==="number"&&A.full_endpoint_count===5&&A.full_type_count===5);
 for(const f of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts","raw_type_pins","full_type_pins"])check("api/full-keyset/"+f,eq(Object.keys(A[f]).sort(),A.endpoints.slice().sort()));
 const ex=examples(U);check("audit/five-whole-examples",ex.length===5);
 for(let i=0;i<A.endpoints.length;i++){const ep=A.endpoints[i],n=ep.split(".").pop(),r=raw(S,n),ar=args(r),au=ex[i];
  check("api/source-raw/"+n,A.raw_public_types[ep]===r);
  check("api/audit-raw/"+n,A.raw_expanded_types[ep]===au.type&&au.type===r);
  check("api/source-full/"+n,A.full_public_types[ep]===r.trim());
  check("api/audit-full/"+n,A.full_expanded_types[ep]===au.type.trim());
  check("api/exact-caller/"+n,au.endpoint===ep&&eq(au.args,ar));
  check("api/declared-caller-order/"+n,eq(A.argument_order[ep],ar));
  check("api/caller-count/"+n,A.explicit_argument_counts[ep]===ar.length&&ar.length===[13,11,11,9,9][i]);
  check("api/raw-bytes/"+n,H(r).bytes===[277,1345,4534,3716,29738][i]);
  pin("api/raw-pin/"+n,r,A.raw_type_pins[ep]);pin("api/full-pin/"+n,r.trim(),A.full_type_pins[ep]);
  check("api/parentheses/"+n,balanced(r));check("source/print/"+n,count(S,"#print axioms "+ep)===1);check("audit/print/"+n,count(U,"#print axioms "+ep)===1);
 }
 check("donors/exact37-plus-one-repaired",D.literal_count===37&&D.literal_declarations.length===37&&D.modified_donor_declarations.length===1);
 const repairDonor=D.modified_donor_declarations[0];
 check("donor/modified-exact-before",decl(B[repairDonor.origin],repairDonor.name)===repairDonor.before);
 check("donor/modified-exact-after",decl(S,repairDonor.name)===repairDonor.after);
 pin("donor/modified-before-pin",repairDonor.before,repairDonor.before_pin);pin("donor/modified-after-pin",repairDonor.after,repairDonor.after_pin);
 check("donor/modified-scalar-only",repairDonor.name==="two_eleven_growing_second_scalar"&&repairDonor.before.slice(0,repairDonor.before.indexOf(":= by"))===repairDonor.after.slice(0,repairDonor.after.indexOf(":= by")));
 check("donors/three-whole-origins",eq(Object.keys(D.whole_source_origins).sort(),["parent44","parentC","rootLowCut"]));
 for(const [k,r]of Object.entries(D.whole_source_origins)){check("donor-origin/"+k,eq(r,I.references[k]));pin("donor-whole-source/"+k,B[k],r);}
 for(const d of D.literal_declarations){check("donor/complete-original/"+d.name,decl(B[d.origin],d.name)===d.text);check("donor/complete-current/"+d.name,decl(S,d.name)===d.text);pin("donor/declaration-pin/"+d.name,d.text,d.pin);}
 check("cut/seven-complete-adaptations",D.cut_adaptations.length===7);
 for(const d of D.cut_adaptations){check("cut/full-before/"+d.old_name,decl(B.rootLowCut,d.old_name)===d.before);check("cut/full-after/"+d.new_name,decl(S,d.new_name)===d.after);check("cut/unique-current-frame/"+d.new_name,count(S,d.after)===1);check("cut/reversible-frame/"+d.new_name,S.replace(d.after,d.before).replace(d.before,d.after)===S);}
 const pt=raw(B.parentC,E.parent_endpoint),nt=raw(S,E.current_endpoint),f=E.frame;
 check("full-parent/type-equal",E.parent_raw===pt&&PD.raw_public_types[PD.module+"."+E.parent_endpoint]===pt);
 check("full-parent/current-type-equal",E.extended_raw===nt);
 check("full-parent/one-insertion",f.before===""&&f.occurrences===1&&nt===pt.slice(0,f.offset)+f.after+pt.slice(f.offset));
 check("full-parent/inverse-exact",nt.slice(0,f.offset)+nt.slice(f.offset+f.after.length)===pt);
 check("full-parent/complete18676",H(pt).bytes===18676);
 check("full-parent/current29738",H(nt).bytes===29738);
 check("full-parent/insertion11062",H(f.after).bytes===11062);
 pin("full-parent/parent-pin",pt,E.parent_pin);pin("full-parent/current-pin",nt,E.extended_pin);pin("full-parent/insertion-pin",f.after,E.insertion_pin);
 const wd=decl(S,E.current_endpoint),wp=wd.slice(wd.indexOf(":= by")+5);
 check("full-parent/uses-current-exact-parent",wp.includes(PD.module+"."+E.parent_endpoint));
 check("full-parent/old-guard-preserved-as-term",wp.includes("hhighS2,ha30,hOldGuard⟩ := hB1 hb1")&&wp.includes("hhighS2,ha30,hOldGuard,?_,?_⟩"));
 check("full-parent/current-small-guard",nt.includes("(u3 = 0 → v3 = 0 →"));
 check("full-parent/current-sixteen-guard",nt.includes("(u3 = 0 → v3 = 1 → e*c = 1 →"));
 check("full-parent/original-product-retained",f.after.includes("(c+e*c)")&&!f.after.includes("e*c5")&&!f.after.includes("e*c6"));
 check("full-parent/same-s2-clock",wp.includes("((((((((k-1)-1)-1)-1)-1)-1)-1)-1) ((W-1)-1) s2"));
 check("full-parent/no-new-full-wrapper-caller",args(nt).length===args(pt).length&&eq(args(nt),args(pt)));
 const cut=decl(S,"actual196_ten_thirteen_six_even_fourth_impossible"),nc=norm(cut);
 for(const name of ["incoming_ten_thirteen_six_fourth_profile","incoming_five_six_six_fourth_profile","incoming_two_thirteen_six_fourth_profile","actual196_one_six_thirteen_fourth_ge_seven","actual196_one_six_fourteen_fourth_ge_eight"])check("cut/current-consumer/"+name,cut.includes(name));
 check("cut/exact-three-actual-predecessors",count(cut,"actual_predecessor ")===3);
 check("cut/same-width-at-every-step",["subst L","subst J","subst M"].every(x=>cut.includes(x)));
 check("cut/new-fourth-six-family",nc.includes("h3:columnSumdW3=6+9*c"));
 const cutCells=[
 ["ng_one_bit_six_fourth","NgCellx1b(6+9*c)ad","x=2+10*b+5*c∧a=b∧d=1-c"],
 ["ng_zero_zero_six_fourth","NgCellx00(2+10*b+5*c)ad","x=1+5*b+2*c∧a=0∧d=c"],
 ["ng_one_zero_six_fourth","NgCellx10(1+5*b+2*c)ad","x=2*b+c∧a=0∧d=b"]];
 for(const [n,p,c]of cutCells){const d=norm(decl(S,n));check("cut-cell/premise/"+n,d.includes(p));check("cut-cell/conclusion/"+n,d.includes(c));check("cut-cell/both-bit-cases/"+n,d.includes("rcaseshbCaseswithrfl|rfl<;>rcaseshcCaseswithrfl|rfl"));}
 const even=raw(S,"actual196_one_five_ten_even_incoming");
 for(const f of ["7 ≤ W","[10,4+9*a,6+9*b,6+2*z+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","W = 7 → z = 0 ∧ b = c","W = 8 → c = 0","z = 1 → 8 ≤ W","z = 0 → a = 0"])check("even-incoming/full-field/"+f,even.includes(f));
 const sp=raw(S,"actual196_ten_four_seven_small_fourth_frontier");
 for(const f of ["[5,2,3,12+(delta+1)/2]","[0,0,0,1,(delta+1)%2]","[2,11,1,6]","[0,1,0,0,(delta+1)/2]","[1,5,10,12]","[10,4+9*a,6+9*b,6+9*c]","[9,14,2+9*a,3+delta+9*b]","5 ≤ L ∧ L ≠ 6","L = 5 → delta = 2 ∧ a = 0 ∧ b = 1"])check("small/full-field/"+f,sp.includes(f));
 check("small/both-first-alternatives",sp.includes(") ∨\n         (L+1 = W")&&sp.includes("L = W ∧ carry")&&sp.includes("L+1 = W ∧ carry"));
 const q=raw(S,"actual196_ten_four_seven_sixteen_frontier");
 for(const f of ["8 ≤ W","[5,2,3,18]","[2,11,1,9]","[1,5,10,14]","[10,4+9*a,6+9*b,8+9*c]","(W = 8 → c = 0)"])check("sixteen/full-field/"+f,q.includes(f));
 check("sixteen/both-a-bits-retained",q.includes("a ≤ 1")&&!q.includes("a = 0"));
 check("sixteen/no-initial-growth-overclaim",decl(S,"incoming_ten_four_seven_sixteen_ng_profile").includes("growing_ten_four_seven_high_fourth_impossible"));
 check("scalar-nine/current-declarations",O.scalars.length===9&&O.scalars.every(x=>S.includes("private theorem "+x.name+"\n")));
 check("no-census/zero-counters",O.new_scalar_enumerations===0&&O.old_scalar_enumerations===0&&D.old_mathematical_suite_executions===0&&D.donor_census_executions===0);
 check("scope/explicit-u3-one-residual",O.residuals.some(x=>x.guard==="u3=1"&&x.status.startsWith("OPEN")));
 check("dedup/no-Task38-reproof",DD.task38.invoked_in_current_source===false&&!imports.some(x=>x.includes("TenThirteenSixFifteenSelection")));
 const T38=JSON.parse(B["task38-api"]);check("dedup/whole-Task38-scope",Object.values(T38.raw_public_types).some(x=>x.includes("h3 : columnSum d W 3 = 8+9*c")&&x.includes("b = 1 ∧ c = 1")));
 check("dedup/distinct-new-cut-fourth",DD.new_cut.includes("6+9*c"));
 const R44=JSON.parse(B["task44-review"]),R52=JSON.parse(B["task52-review"]),RL=JSON.parse(B["lowcut-current-review"]);
 for(const [n,r]of [["Task44",R44],["Task52",R52],["LowFourth",RL]])check("earlier-genuine/qualified-"+n,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
 check("earlier-genuine/Task44-source",R44.source.git_blob===H(B.parent44).git_blob);
 check("earlier-genuine/lowcut-source",RL.source.git_blob===H(B.rootLowCut).git_blob);
 check("earlier-genuine/lowcut-strict-aliases",typeof RL.source_origin==="string"&&typeof RL.audit_origin==="string");
 check("dependency/Task52c-pending",A.source_only_parent.genuine_review===null&&A.source_only_parent.native_acceptance===false&&A.source_only_parent.source.git_blob===H(B.parentC).git_blob);
 check("dependency/parent-public-type-authority",PD.source_origin_commit===I.references.parentC.commit&&PD.source.git_blob===H(B.parentC).git_blob);
 check("status/source-only",St.status==="SOURCE_ONLY_UNCOMPILED"&&A.status==="SOURCE_ONLY_UNCOMPILED");
 check("status/no-native-or-independent-credit",St.independent_review_pending===true&&A.independent_review_pending===true&&St.native_acceptance===false&&A.native_acceptance===false&&St.observed_axioms===null&&A.observed_axioms===null);
 for(const k of ["native_processes","old_scalar_enumerations","new_scalar_enumerations","original_requests","archive_requests","opaque_body_reads","workflow_changes","ref_updates"])check("status/zero-"+k,St[k]===0);
 return {schema:"p196-task52d-author-source-api-static-checks-v1",source_core:I.source_core,checks_total:rows.length,checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,scope:"Current source/API/custody/parent-extension checks only; no Lean, old suite or scalar enumeration."};
}
