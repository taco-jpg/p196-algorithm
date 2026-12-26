function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function selectorScalarChecks(){
 const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const specs=[
 {name:"ng_0_0_zero",bits:1,cell:(x,a,h,r)=>cell(x,0,0,0,a,h),claim:(x,a,h,r)=>x===0&&a===0&&h===0},
 {name:"ng_0_1_nine_two_arms",bits:1,cell:(x,a,h,r)=>cell(x,0,1,9,a,h),claim:(x,a,h,r)=>x===9+5*a&&h===1},
 {name:"ng_bit_one_zero",bits:2,cell:(x,a,h,r)=>cell(x,r,1,0,a,h),claim:(x,a,h,r)=>x===10-r&&a===1&&h===r},
 {name:"ng_zero_complement_ten_minus",bits:2,cell:(x,a,h,r)=>cell(x,0,1-r,10-r,a,h),claim:(x,a,h,r)=>x===15-11*r&&a===1-r&&h===r},
 {name:"ng_one_zero_four_seven",bits:2,cell:(x,a,h,r)=>cell(x,1,0,4+3*r,a,h),claim:(x,a,h,r)=>x===1+2*r&&a===0&&h===1-r},
 {name:"ng_zero_zero_nine_bit",bits:2,cell:(x,a,h,r)=>cell(x,0,0,9*r,a,h),claim:(x,a,h,r)=>x===4*r&&a===0&&h===r}
 ];
 const results=[];
 for(const spec of specs){
  let checked=0;const satisfying=[],counterexamples=[];
  for(let r=0;r<spec.bits;r++)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++){
   checked++;if(spec.cell(x,a,h,r)){const row={x,a,h,...(spec.bits===2?{r}:{})};satisfying.push(row);if(!spec.claim(x,a,h,r))counterexamples.push(row);}
  }
  results.push({name:spec.name,checked_assignments:checked,satisfying,counterexamples,pass:counterexamples.length===0});
 }
 return results;
}

function selectorBindingChecks(I,U,G) {
 const checks=[],C=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 for(const [role,text]of Object.entries(I.texts)){
  const a=pin(text),e=I.pins[role];C(role+"_full_pin",!!e&&a.bytes===e.bytes&&a.sha256===e.sha256&&a.git_blob===e.git_blob);
 }
 const S=I.texts.source,A=I.texts.audit,ds=declarations(S),pub=ds.filter(d=>!d.private),map=Object.fromEntries(ds.map(d=>[d.name,d]));
 const module="P196.Actual196NongrowthAdjacency.TwelveAffineZeroArmBitSelection",names=["actual196_twelve_one_nine_zero_impossible","actual196_twelve_affine_zero_arm_bit_selection"],fqn=names.map(n=>module+"."+n);
 C("exact_two_imports",eq([...S.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 C("exact_module_namespace",S.includes("namespace "+module+"\n")&&S.trimEnd().endsWith("end "+module));
 C("exact_public_inventory",eq(pub.map(d=>d.name),names));
 C("all_other_declarations_private",ds.length===36&&ds.filter(d=>d.private).length===34);
 C("no_unjustified_axioms_or_placeholders",!/\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern)\b/.test(S)&&!/^(?:axiom|constant)\s/m.test(S));
 C("no_linter_or_warning_suppression",!/set_option\s+(?:linter\.\S+|warningAsError|kernel\.\S+)\s+false/.test(S));
 for(const [o,v]of[["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","100000"],["maxHeartbeats","4000000"]])for(const [role,t]of[["source",S],["audit",A]])C(role+"_option_"+o,t.includes("set_option "+o+" "+v+"\n"));
 C("audit_exact_import",eq([...A.matchAll(/^import\s+(\S+)$/gm)].map(m=>m[1]),[module]));
 const sp=[...S.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),ap=[...A.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 C("source_exact_prints",eq(sp,fqn));C("audit_exact_prints",eq(ap,fqn));
 C("source_print_placement",S.indexOf("#print axioms")>S.lastIndexOf("theorem "+names[1])&&S.lastIndexOf("#print axioms")<S.lastIndexOf("\nend "+module));
 const am=[...A.matchAll(/^example\b/gm)],ats=am.map((m,i)=>{const e=i+1<am.length?am[i+1].index:A.indexOf("#print",m.index),b=A.slice(m.index,e<0?A.length:e);return b.slice(7,b.indexOf(":="));});
 C("exact_two_expanded_examples",am.length===2);
 const types=[],api=JSON.parse(I.texts.author_api);
 for(let i=0;i<pub.length;i++){
  const d=pub[i],args=binderNames(d.raw_type),apply=A.match(new RegExp("^  exact "+fqn[i].replace(/\./g,"\\.")+" (.*)$","m"))?.[1];
  C(names[i]+"_raw_type_equal",d.raw_type===ats[i]);
  C(names[i]+"_argument_order",eq(args,I.argumentOrders[i]));
  C(names[i]+"_audit_application",apply===args.join(" "));
  C(names[i]+"_canonical_guards",d.raw_type.includes("Canonical (orbit 196 k) d W")&&d.raw_type.includes("(hk : 3 ≤ k)")&&d.raw_type.includes("(hW : 5 ≤ W)"));
  C(names[i]+"_author_api_type",api.full_public_types[fqn[i]]===d.raw_type.trim()&&api.full_expanded_types[fqn[i]]===ats[i].trim());
  types.push({endpoint:fqn[i],raw_public:d.raw_type,raw_expanded:ats[i],public_type:d.raw_type.trim(),expanded_type:ats[i].trim(),argument_order:args,raw_bytes:U.utf8encode(d.raw_type).length,trim_bytes:U.utf8encode(d.raw_type.trim()).length});
 }
 const reuse=JSON.parse(I.texts.author_reuse),donors={};
 for(const [commit,role]of Object.entries(I.donorRoles))donors[commit]=Object.fromEntries(declarations(I.texts[role]).map(d=>[d.name,d]));
 C("nineteen_disclosed_reused_declarations",reuse.private_text_reuse.length===19);
 for(const r of reuse.private_text_reuse){
  const body=(map[r.name]?.text||"")+"\n",d=donors[r.commit]?.[r.name];
  C("exact_reused_"+r.name,!!d&&body===d.text+"\n"&&body===r.body&&pin(body).bytes===r.bytes&&pin(body).sha256===r.sha256&&pin(body).git_blob===r.git_blob_sha1);
 }
 const peer=JSON.parse(I.texts.donor_peer);
 C("genuine_2d95_review",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit===I.donor2d95&&peer.source.sha256===I.pins.donor.sha256&&peer.source.git_blob_sha1===I.pins.donor.git_blob&&peer.reviewer==="R134");
 C("source_only_donors_not_promoted",peer.native_acceptance===false&&reuse.donor_statuses.some(x=>x.pair===I.donor2ab1&&x.status.includes("SOURCE_ONLY_NATIVE_PENDING")));
 const ga=JSON.parse(I.texts.global_acceptance),ge="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail";
 C("accepted_global_status",ga.status==="STANDALONE_ACCEPTED_MODULE"&&ga.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
 C("accepted_global_source_pin",ga.source_bytes===I.pins.global_source.bytes&&ga.source_sha256===I.pins.global_source.sha256);
 C("accepted_global_object_pin",ga.object.bytes===133256&&ga.object.sha256==="aa92855fcc6c9edbcefa2694396ba6b89add412703854735ba6e8d44a744fe13");
 C("accepted_global_endpoint",ga.endpoints.includes(ge)&&Object.keys(ga.observed_axioms).includes(ge));
 C("accepted_global_receipts",eq(ga.stage_receipts.map(x=>x.name),["02-compile","02-replay","02-audit"])&&ga.stage_receipts.every(x=>x.status==="PASS"));
 C("global_exact_interface",I.texts.global_source.includes("theorem actual196_outer_one_tail "+reuse.used_global_interface+" := by"));
 return{I,U,G,C,checks,eq,pin,S,A,map,names,fqn,types,reuse};
}

function selectorMathematicalChecks(R) {
 const{I,C,map,S,names,eq}=R;
 C("retained_scalar_counterexample",map.retained_zero_arm_counterexample.text.includes("NgCell 14 0 1 9 1 1 ∧ NgCell 9 1 1 0 1 1")&&map.retained_zero_arm_counterexample.text.endsWith("unfold NgCell\n  decide"));
 C("first_edge_actual_cut_bit",map.incoming_twelve_one_nine_zero.raw_type.includes("r = carry p 3")&&map.incoming_twelve_one_nine_zero.raw_type.includes("p 2 = 9+5*r ∧ p 3 = 10-r"));
 C("first_edge_low_cuts",map.incoming_twelve_one_nine_zero.raw_type.includes("[0,0,0,r,1]"));
 C("first_edge_high_cuts",map.incoming_twelve_one_nine_zero.raw_type.includes("[0,0,1,1,r]"));
 C("second_edge_both_arms",map.incoming_six_zero_nine_fourteen.raw_type.includes("p 2 = 4+3*r ∧ p 3 = 15-11*r"));
 C("third_edge_exact_prefix",map.incoming_three_zero_four_seven.raw_type.includes("p 0 = 1 ∧ p 1 = 10 ∧ p 2 = 1+2*r"));
 C("global_same_actual_predecessor",map.actual_three_zero_four_seven_impossible.text.includes("(k-1) a W hca hp0")&&map.actual_three_zero_four_seven_impossible.text.includes("(hglobal.2.2.2 hpositive).1"));
 C("global_positive_second_bound",I.texts.global_source.includes("(0 < columnSum d W 1 →\n        columnSum d W 1 ≤ columnSum d W 2 + 2 ∧"));
 C("three_actual_predecessor_calls",map[names[0]].text.includes("actual_nongrowing_pullback k W d")&&map[names[0]].text.includes("actual_nongrowing_pullback (k-1) W p")&&map[names[0]].text.includes("(k-1-1) W r q (by omega) hcq hW hr hq0 hq1 hq2"));
 C("positive_guards_before_predecessors",map.actual_predecessor.raw_type.includes("(hk : 0 < k)")&&map.actual_three_zero_four_seven_impossible.raw_type.includes("(hk : 0 < k)"));
 C("width_guard_enables_all_four_cells",map.actual_predecessor.text.includes("have hL : 4 ≤ L := by omega")&&map.actual_nongrowing_pullback.text.includes("simpa only [nextWidth, if_pos hng] using hstep"));
 C("affine_all_bit_correlations_retained",map[names[1]].raw_type.includes("(haBit : a ≤ 1) (hcBit : c ≤ 1) (heBit : e ≤ 1)")&&map[names[1]].raw_type.includes("(hac : a ≤ c) (hec : e ≤ c)"));
 C("third_cell_equality_a_c",map.ng_affine_third_equal.raw_type.includes(": c = a")&&map.ng_affine_third_equal.text.includes("ng_0_1_eighteen_impossible"));
 C("zero_case_uses_full_actual_exclusion",map[names[1]].text.includes("actual196_twelve_one_nine_zero_impossible\n        k W d hk hcanon hW h0 h1zero h2zero h3zero"));
 C("same_selected_witness",map[names[1]].text.includes("actual_predecessor k W d (by omega) hcanon hW")&&map[names[1]].text.includes("⟨ha1, hc1, p, hprev, hp, hng, hwidth, hcols"));
 C("selected_actual_time_width",map[names[1]].raw_type.includes("Canonical (orbit 196 (k-1)) p W"));
 C("selected_full_column_join",map[names[1]].raw_type.includes("nextColumns (columnSum p W) W i = columnSum d W i"));
 C("selected_exact_prefix",map[names[1]].raw_type.includes("[6,5,9,4*e]"));
 C("selected_low_cuts",map[names[1]].raw_type.includes("[0,0,0,0,0]"));
 C("selected_high_cuts",map[names[1]].raw_type.includes("[0,0,0,0,e]"));
 const scalar=selectorScalarChecks();
 for(const x of scalar)C("new_scalar_"+x.name,x.pass,{assignments:x.checked_assignments,satisfying_count:x.satisfying.length});
 const paths=[0,1].map(r=>({r,parent:[6,0,9+5*r,10-r],grandparent:[3,0,4+3*r,15-11*r],greatGrandparent:[1,10,1+2*r],necessaryGlobalBound:[10,1+2*r+2],contradiction:10>1+2*r+2}));
 C("both_zero_arm_paths",eq(paths.map(x=>x.parent),[[6,0,9,10],[6,0,14,9]]));
 C("both_global_contradictions",paths.every(x=>x.contradiction));
 C("no_unwarranted_two_column_ban",S.includes("No assumption that the two-column prefix [1,10] is itself forbidden")&&map.actual_three_zero_four_seven_impossible.text.includes("have hpositive"));
 const bad=R.checks.filter(x=>!x.pass);
 return{schema:"p196-twelve-zero-selector-independent-source-checks-v1",status:bad.length?"BLOCKED":"PASS",checks:R.checks,checks_passed:R.checks.length-bad.length,checks_failed:bad.length,blockers:bad.map(x=>x.name),types:R.types,scalar_checks:scalar,scalar_assignments:scalar.reduce((n,x)=>n+x.checked_assignments,0),zero_arm_paths:paths,native_execution:false,original_endpoint_requests:0,new_Lean_acceptance:false};
}

function verifySelectorSource(input,evidenceUtilities,streamingDigests){ return selectorMathematicalChecks(selectorBindingChecks(input,evidenceUtilities,streamingDigests)); }
