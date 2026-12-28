"use strict";
function checkSource(texts,H,evidence){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const raw=k=>{if(typeof texts[k]!=="string")throw Error("Missing whole source "+k);return texts[k];};
 const json=k=>JSON.parse(raw(k));const api=json("api"),source=raw("source"),audit=raw("audit"),parent=raw("parent-source"),template=raw("template-source"),donor=json("donors"),ext=json("extension"),deps=json("dependencies");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 function declarations(s){const ms=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return[m[3],{private:!!m[1],kind:m[2],text:s.slice(m.index,end<0?s.length:end).trim()}];}));}
 function publics(s,module){return Object.fromEntries([...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>{const start=m.index+m[0].length,end=s.indexOf(":=",start);return[module+"."+m[1],s.slice(start,end)];}));}
 function binders(type){let i=0,names=[];while(i<type.length){while(/\s/.test(type[i]||"")&&i<type.length)i++;if(type[i]!=="(")break;let j=i+1,depth=1;for(;j<type.length&&depth;j++){if(type[j]==="(")depth++;if(type[j]===")")depth--;}if(depth)throw Error("Unclosed binder");const group=type.slice(i+1,j-1),colon=group.indexOf(":");if(colon<0)throw Error("Untyped binder");names.push(...group.slice(0,colon).trim().split(/\s+/));i=j;}return names;}
 const module="P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming",endpoints=["actual196_one_four_six_three_incoming","actual196_one_four_six_three_retained_incoming","actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier"].map(n=>module+"."+n);
 const ds=declarations(source),td=declarations(template),pub=publics(source,module),examples=[...audit.matchAll(/^example\b/gm)],expanded=Object.fromEntries(endpoints.map((e,i)=>[e,audit.slice(examples[i].index+examples[i][0].length,audit.indexOf(":=",examples[i].index))]));
 ck("whole current source pin",samePin(H(source),api.source_pin)&&H(source).bytes===24373);
 ck("whole current audit pin",samePin(H(audit),api.audit_pin)&&H(audit).bytes===8388);
 ck("complete22 declarations",Object.keys(ds).length===22);
 ck("19 private3 public",Object.values(ds).filter(d=>d.private).length===19&&Object.values(ds).filter(d=>!d.private).length===3);
 ck("exact actual module",api.module===module&&source.includes("namespace "+module)&&source.includes("end "+module));
 ck("exact public endpoints",eq(Object.keys(pub),endpoints)&&eq(api.endpoints,endpoints)&&api.endpoint_count===3);
 ck("exact full imported examples",examples.length===3);
 ck("numeric imported count",api.explicit_imported_types===3&&Number.isInteger(api.explicit_imported_types));
 const imports=[...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 ck("exact current imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier"])&&eq(imports,deps.imports));
 ck("only current audit import",eq([...audit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]));
 for(const flag of ["set_option autoImplicit false","set_option Elab.async false"])ck("source audit strict option "+flag,source.includes(flag)&&audit.includes(flag));
 for(const pattern of [/\bsorry\b/,/\badmit\b/,/\bsorryAx\b/,/\bnative_decide\b/,/\bby_contra\b/,/\bnorm_num\b/,/\bunsafe\b/,/^\s*(?:private\s+)?(?:axiom|opaque)\s/m,/set_option\s+linter[^\n]*false/])ck("no executable escape "+pattern,!pattern.test(strip(source))&&!pattern.test(strip(audit)));
 const sourcePrints=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),auditPrints=[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck("three complete source prints",eq(sourcePrints,endpoints));
 ck("three complete imported prints",eq(auditPrints,endpoints));
 const rawSizes=[1157,1230,4935],fullSizes=[1151,1224,4929],counts=[9,10,9],orders=[["k","W","d","hcanon","hW","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3","hhigh4"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]];
 for(let i=0;i<endpoints.length;i++){const e=endpoints[i],type=pub[e],auditType=expanded[e],order=binders(type);
  ck("public raw bytes "+e,H(type).bytes===rawSizes[i]);
  ck("audit raw bytes "+e,H(auditType).bytes===rawSizes[i]);
  ck("trimmed bytes "+e,H(type.trim()).bytes===fullSizes[i]);
  ck("entire raw source audit equality "+e,type===auditType);
  ck("raw public map "+e,api.raw_public_types[e]===type);
  ck("raw expanded map "+e,api.raw_expanded_types[e]===auditType);
  ck("full public map "+e,api.full_public_types[e]===type.trim());
  ck("full expanded map "+e,api.full_expanded_types[e]===auditType.trim());
  ck("argument order "+e,eq(order,orders[i])&&eq(order,api.argument_order[e]));
  ck("explicit caller count "+e,order.length===counts[i]&&api.explicit_argument_counts[e]===counts[i]);
  const start=audit.indexOf(":=",examples[i].index)+2,end=i+1<examples.length?examples[i+1].index:audit.indexOf("\n#print",start);
  const body=audit.slice(start,end).trim().replace(/\s+/g," ");
  ck("complete audit call "+e,body==="by exact "+e+" "+order.join(" ")&&api.audit_callers[e]===e+" "+order.join(" "));
 }
 ck("exact15 literal helpers",donor.declarations.length===15&&donor.whole_literal_declarations===15);
 for(const entry of donor.declarations){ck("literal helper body "+entry.name,ds[entry.name].text===td[entry.name].text);ck("literal helper pin "+entry.name,samePin(H(ds[entry.name].text),entry));}
 ck("exact four new private declarations",eq(Object.entries(ds).filter(([n,d])=>d.private&&!donor.declarations.some(x=>x.name===n)).map(([n])=>n),["three_after_affine_three_scalar","growing_one_four_six_three_profile","one_four_six_three_low_four","growing_eight_affine_center_zero"]));
 const shared=donor.new_profile_prefix.literal_prefix;
 ck("entire shared profile prefix",ds.growing_one_four_six_three_profile.text.includes(shared)&&td.growing_one_four_six_two_profile.text.includes(shared));
 ck("shared prefix pin",samePin(H(shared),donor.new_profile_prefix)&&H(shared).bytes===1755);
 ck("template not a Lean import",donor.not_an_import===true&&!imports.some(n=>n.includes("NineFourteenTenThree")));
 ck("old fourth2 public API not invoked",!source.includes("actual196_one_four_six_two")&&!source.includes("NineFourteenTenThreeReturnFrontier."));
 const parentModule="P196.Actual196NongrowthAdjacency.NineFourteenTenTwelveReturnFrontier",parentTypes=publics(parent,parentModule),parentApi=json("parent-api"),parentReview=json("parent-genuine"),templateReview=json("template-genuine");
 ck("parent exact source authority",parentReview.source_origin===deps.mathematical_parent.commit&&parentReview.reviewed_commit===deps.mathematical_parent.commit&&parentReview.source.path===deps.mathematical_parent.path&&samePin(H(parent),deps.mathematical_parent));
 ck("parent genuine source-only pass",parentReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&parentReview.checks_failed===0&&parentReview.native_acceptance===false&&parentReview.blockers.length===0);
 for(const [name,type]of Object.entries(parentTypes)){ck("parent complete API "+name,parentApi.raw_public_types[name]===type&&parentApi.full_public_types[name]===type.trim());ck("parent complete genuine "+name,parentReview.raw_public_types[name]===type&&parentReview.full_public_types[name]===type.trim());}
 ck("template exact source authority",templateReview.source_origin===donor.source.commit&&templateReview.reviewed_commit===donor.source.commit&&samePin(H(template),donor.source));
 ck("template genuine source-only pass",templateReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&templateReview.checks_failed===0&&templateReview.native_acceptance===false&&templateReview.blockers.length===0);
 const before=parentTypes[ext.parent_endpoint],after=pub[ext.current_endpoint];
 ck("whole parent type3921",before===ext.complete_before&&samePin(H(before),ext.before_pin)&&H(before).bytes===3921);
 ck("whole current type4935",after===ext.complete_after&&samePin(H(after),ext.after_pin)&&H(after).bytes===4935);
 ck("one forward frame",before.split(ext.forward.before).length===2&&before.replace(ext.forward.before,ext.forward.after)===after&&ext.forward.occurrences===1);
 ck("one exact inverse",after.split(ext.inverse.before).length===2&&after.replace(ext.inverse.before,ext.inverse.after)===before&&ext.inverse.occurrences===1);
 ck("exact1014 insertion",ext.forward.after.startsWith(ext.forward.before)&&samePin(H(ext.forward.after.slice(ext.forward.before.length)),ext.insertion_pin)&&ext.insertion_pin.bytes===1014);
 const scalar=ds.three_after_affine_three_scalar.text,profile=ds.growing_one_four_six_three_profile.text,low=ds.one_four_six_three_low_four.text,center=ds.growing_eight_affine_center_zero.text;
 for(const [label,snippet]of Object.entries({bounded_source:"(_hx : x ≤ 18)",same_reflected_quotient:"(_hback : e = (x+f)/10)",full_emission:"(_hout : (x+c)%10+(3+9*c+e)%10 = 3)",coupled_conclusion:"x = 9*e ∧ e ≤ c ∧ e ≤ f ∧ (x+c)/10 = e",binary_c:"have hcCases : c = 0 ∨ c = 1 := by omega",binary_e:"have heCases : e = 0 ∨ e = 1 := by omega",binary_f:"have hfCases : f = 0 ∨ f = 1 := by omega",all_four_goals:"all_goals refine ⟨?_,?_,?_,?_⟩"}))ck("new scalar "+label,scalar.includes(snippet));
 for(const [label,snippet]of Object.entries({same_fourth_source:"(p 3) (carry p (L-2)) (carry p (L-3)) (carry p (L-4))",same_high_transition:"(high_transition p L 3 ha (by omega)) he3.symm",same_low_transition:"exact ht.trans hl4scalar",full_low:"[0,1,b,c,e]",full_high:"[1,b,c,e,f]",overlap:"have hindex : L-4 = 4 := by omega",overlap_same_carry:"exact hl4",actual_bits:"refine ⟨carry p (L-1),carry p (L-2),carry p (L-3),carry p (L-4),"}))ck("profile "+label,profile.includes(snippet));
 ck("current prefix low carry4",low.includes("change (p 3+(p 2+(p 1+(p 0+0)/10)/10)/10)/10 = 0")&&low.includes("simp only [h0,h1,h2,h3,Nat.reduceAdd,Nat.reduceDiv]"));
 for(const [label,snippet]of Object.entries({actual_even_symmetry:"have hs := ha.2.2.2.1 3 (by decide)",central_equal_columns:"change p 3 = p 4 at hs",center_same_carry:"(p 4+carry p 4)%10+(p 3+carry p 4)%10",source9e:"rw [hp4,hp3,hl4] at hem",both_actual_bit_values:"rcases heCases with he0 | he1"}))ck("center "+label,center.includes(snippet));
 const incoming=ds.actual196_one_four_six_three_incoming.text,retained=ds.actual196_one_four_six_three_retained_incoming.text,joined=ds.actual196_nine_fourteen_ten_twelve_deeper_nongrowing_frontier.text;
 for(const [label,snippet]of Object.entries({actual_predecessor:"actual_predecessor k W d hk hcanon (by omega)",headNGcell:"(ng_cell (columnSum p L) L 0 0 0 1 ha (by omega) hng hl0 hh0 ho0)",outer_zero:"have hzero : columnSum p L 0 = 0",admissible_positive:"have hpositive := ha.2.1",actual_G:"have hg : carry (columnSum p L) L = 1 := by omega",exact_width:"have hplus : L+1 = W",same_profile:"growing_one_four_six_three_profile (columnSum p L) L ha hL hg ho0 ho1 ho2 ho3",same_join_returned:"hplus,hg,hnext,hjoin,"}))ck("standalone "+label,incoming.includes(snippet));
 ck("general theorem does not assert W10",!pub[endpoints[0]].includes("10 ≤ W")&&!pub[endpoints[0]].includes("13 ≤ k"));
 for(const [label,snippet]of Object.entries({same_extra_hypothesis:"(hhigh4 : carry (columnSum d W) (W-4) = 1)",same_predecessor_call:"actual196_one_four_six_three_incoming k W d hcanon hW h0 h1 h2 h3",boundary_W9:"have hW9 : W = 9 := by omega",boundary_L8:"have hL : L = 8 := by omega",same_center_column:"have hd4 : columnSum d 9 4 = 0 := (hjoin 4 (by decide)).symm.trans hzero",same_low4:"one_four_six_three_low_four (columnSum d 9) h0 h1 h2 h3",same_low5:"change (columnSum d 9 4+carry (columnSum d 9) 4)/10 = 0",actual_reflected_port:"change carry (columnSum d 9) 5 = 1 at hhigh4",clock_bound:"canonical_clock_width_upper k W d hcanon",same_payload_returned:"hplus,hg,hnext,hjoin,"}))ck("retained "+label,retained.includes(snippet));
 for(const [label,snippet]of Object.entries({parent_same_actual:"NineFourteenTenTwelveReturnFrontier.actual196_nine_fourteen_ten_twelve_return_frontier\n      k W d hcanon hW h0 h1 h2 h3",same_existing_r:"(k-3) M r hcanR hM9 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hh.2.2.2.2",natural_clock:"have hclock4 : (k-3)-1 = k-4 := by omega",rewrite_same_canonical:"rw [hclock4] at hcanS hstrictS",preserve_nested_G:"exact Or.inr hRG",preserve_initial_G:"Or.inr hPG",same_old_low_high:"hpreR,hlowR,hhighR,hM10",same_new_join:"hplusS,hgS,hnextS,hjoinS"}))ck("same-history extension "+label,joined.includes(snippet));
 ck("only retained branch strengthened",ext.forward.before.includes("carry (columnSum r M) (M-4)] = [0,0,0,0,1]")&&ext.forward.after.includes("Canonical (orbit 196 (k-4)) s N"));
 ck("current strict descent and clock16",ext.forward.after.includes("16 ≤ k ∧ (k-4) < (k-3)")&&joined.includes("hM10,by omega,hstrictS"));
 ck("parent G width7 parity retained",after.split("(M = 7 → e = 1 ∧ f = c)").length===2&&after.split("(L = 7 → e = 1 ∧ f = c)").length===2);
 ck("parent G width8 overlaps retained",after.split("(M = 8 → f = e)").length===2&&after.split("(L = 8 → f = e)").length===2);
 ck("source core exact identity",evidence.source_metadata.sha==="e5178b0bb24f28cd2aa0376d715c7c251f118151"&&evidence.source_metadata.parents.length===1&&evidence.source_metadata.parents[0].sha==="551dfd2de8c5e667dfd8e0bbf20d7de666462532");
 ck("source final actual ancestry",evidence.author_metadata.parents.length===1&&evidence.author_metadata.parents[0].sha===evidence.source_metadata.sha&&evidence.author_final_metadata.parents.length===1&&evidence.author_final_metadata.parents[0].sha===evidence.author_metadata.sha);
 for(const leaf of evidence.source_leaves){const name=leaf.path.split("/").slice(3).join("/");ck("actual current leaf "+name,leaf.actual_leaf.type==="blob"&&leaf.actual_leaf.mode==="100644"&&leaf.actual_leaf.sha===leaf.git_blob&&leaf.actual_leaf.size===leaf.bytes&&samePin(H(raw("core:"+name)),leaf));}
 const status=json("status"),receipt=json("author-receipt");
 ck("author counters separately attributed",receipt.actual_returned_runner.total===293&&receipt.actual_returned_runner.failures===0&&receipt.source_changed_after_core===false);
 ck("no native acceptance inferred",status.native_acceptance===false&&status.lean_compiler_executions===0&&deps.native_pending===true);
 return{schema:"p196-one-four-six-three-independent-source-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,raw_public_types:pub,raw_expanded_types:expanded,full_public_types:Object.fromEntries(Object.entries(pub).map(([k,v])=>[k,v.trim()])),full_expanded_types:Object.fromEntries(Object.entries(expanded).map(([k,v])=>[k,v.trim()])),explicit_argument_counts:Object.fromEntries(endpoints.map((e,i)=>[e,counts[i]])),argument_order:Object.fromEntries(endpoints.map((e,i)=>[e,orders[i]])),native_acceptance:false,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,author_checker_executions:0,scalar_census_executions:0,ref_mutations:0};
}
module.exports={check:checkSource};
