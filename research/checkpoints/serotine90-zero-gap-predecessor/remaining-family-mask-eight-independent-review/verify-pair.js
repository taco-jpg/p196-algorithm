"use strict";
function verifyRemainingFamilyActual266Independent(parts, U) {
 const result=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const pin=o=>({bytes:o.bytes,computed_git_blob:o.computed_git_blob,sha256:o.sha256});
 const exact=(s,p)=>typeof s==="string"&&same(id(s),pin(p));
 const add=(name,ok)=>{result.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const G=JSON.parse(parts.generic),A=JSON.parse(parts.actual),C=JSON.parse(parts.context);
 add("generic complete input",id(parts.generic).computed_git_blob==="213b9de9bac661d9cccdb3ad86c4c9eae9d641cf");
 add("actual complete input",id(parts.actual).computed_git_blob==="76eae0339da7636e0e8beb9df5e55779377a7bc1");
 add("independent context",id(parts.context).computed_git_blob==="e5ebdff320133b7c0fd509a5af7975f7bf6bb9a8");
 add("same exact byte utility",G.utility.body===A.utility.body&&exact(G.utility.body,G.utility.identity)&&G.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const gf=k=>G.files.find(x=>x.kind===k),af=k=>A.files.find(x=>x.kind===k);
 const gs=gf("source").body,ga=gf("audit").body,as=af("lean_source").body,aa=af("full_imported_audit").body;
 const gp=JSON.parse(gf("api").body),gt=JSON.parse(gf("types").body),gc=JSON.parse(gf("closure").body);
 const ap=JSON.parse(af("full_api").body),at=JSON.parse(af("full_types").body),ac=JSON.parse(af("source_closure").body);
 const all=new Map(A.sources.map(x=>[x.module,x]));
 const gm=gp.target.module,am=ap.target.module,pm=A.parent.module,ps=all.get(pm).body;
 const imports=s=>[...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const occurrence=(s,t)=>s.split(t).length-1;
 const flat=s=>s.replace(/\s+/g," ").trim();
 function header(h) {
  const m=/^(?:theorem\s+\S+|example)/.exec(h);if(!m)throw Error("header declaration");
  let i=m[0].length;const start=i,args=[],groups=[];
  while(i<h.length) {
   while(/\s/.test(h[i]||""))i++;
   if(h[i]===":")return {caller:h.slice(start,i+1),args,groups,result:h.slice(i+1)};
   if(h[i]!=="(")throw Error("explicit binder");
   const p=i;let d=0;
   do{if(h[i]==="(")d++;if(h[i]===")")d--;i++;}while(d&&i<h.length);
   if(d)throw Error("balanced binder");
   const group=h.slice(p,i),inner=group.slice(1,-1);let dep=0,c=-1;
   for(let j=0;j<inner.length;j++){if("([{".includes(inner[j]))dep++;if(")]}".includes(inner[j]))dep--;if(inner[j]===":"&&dep===0){c=j;break;}}
   if(c<0)throw Error("binder type");
   args.push(...inner.slice(0,c).trim().split(/\s+/));groups.push(group);
  }
  throw Error("result colon");
 }
 function clean(s) {
  let o="",d=0,l=false,q=false,e=false;
  for(let i=0;i<s.length;i++){const x=s[i],n=s[i+1];
   if(l){if(x==="\n"){l=false;o+="\n";}continue;}
   if(d){if(x==="/"&&n==="-"){d++;i++;}else if(x==="-"&&n==="/"){d--;i++;}else if(x==="\n")o+="\n";continue;}
   if(q){if(e)e=false;else if(x==="\\")e=true;else if(x==='"')q=false;continue;}
   if(x==="-"&&n==="-"){l=true;i++;}else if(x==="/"&&n==="-"){d=1;i++;}else if(x==='"')q=true;else o+=x;
  }
  if(d||q)throw Error("Lean lexical boundary");
  return o;
 }
 const gh=gt.full_header,ah=ap.target.full_header,ph=A.parent.full_header;
 const ghp=header(gh),ahp=header(ah),php=header(ph),gcode=clean(gs),acode=clean(as);
 add("complete generic artifacts",G.files.length===8&&G.files.every(x=>exact(x.body,x)));
 add("complete actual artifacts",A.files.length===6&&A.files.every(x=>exact(x.body,x.identity)));
 add("exact selected generic source and audit",id(gs).computed_git_blob===C.reviewed_sources.generic&&id(ga).computed_git_blob==="d436cc6258d199a8c4b57a577ebdc79eb47d42c3");
 add("exact selected actual source and audit",id(as).computed_git_blob===C.reviewed_sources.actual&&id(aa).computed_git_blob==="a25f75e4ac555498d82980d4fa2d39228d32bcf8");
 add("generic source shared literally with consumer",all.get(gm).body===gs&&A.supplier.audit.body===ga);
 add("unchanged actual265 source",id(ps).computed_git_blob===C.reviewed_sources.parent265&&id(ps).computed_git_blob==="7b4f417937f35180cdda6575376bad942e0e53a4");
 add("exact Foundation",all.get("P196.Foundations.LychrelDigitSums").computed_git_blob===C.reviewed_sources.foundation&&C.reviewed_sources.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
 add("full19 explicit argument order",same(ghp.args,["q","t","Q","T","e","f","hq","hQT","hqt","hT","he","hf","h0","h1","h2","h3","h4","h5","h6"]));
 add("generic caller only physical edge and bounded target bits",!/\b(?:orbit|Canonical|carry)\b/.test(ghp.caller)&&ghp.caller.includes("(hT : 8 ≤ T)")&&ghp.caller.includes("(he : e ≤ 1)")&&ghp.caller.includes("(hf : f ≤ 1)"));
 add("full19 source and imported example exact",occurrence(gs,gh+" := by")===1&&occurrence(ga,gt.full_imported_header+" := by")===1&&gt.full_imported_header===gh.replace(/^theorem\s+\S+/,"example"));
 add("full19 application explicit",flat(ga).includes(flat("exact @"+gp.target.endpoint+" "+ghp.args.join(" "))));
 add("generic complete result metadata",gt.full_result===gh.slice(gh.indexOf(" :\n")+3)&&gp.target.full_header===gh&&gt.arity===19);
 add("Foundation-only actual import cone for generic",same(imports(gs),["P196.Foundations.LychrelDigitSums"])&&gc.project_nodes===2&&gc.project_edges===1);
 add("five private helpers and single public generic",occurrence(gcode,"\nprivate theorem ")===5&&occurrence(gcode,"\ntheorem ")===1);
 add("no source escape in either new proof",![gcode,acode].some(s=>/\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by)\b/.test(s)));
 add("Std-compatible tactics",![gcode,acode].some(s=>/\b(?:by_contra|linarith|nlinarith|norm_num|interval_cases|aesop)\b/.test(s)));
 const boundDerivation=gs.slice(gs.indexOf("  have hQMin"),gs.indexOf("  have hClock"));
 add("Q room from exact nextWidth",boundDerivation.includes("7 ≤ Q")&&boundDerivation.includes("unfold nextWidth at hWidth")&&boundDerivation.includes("split at hWidth <;> omega"));
 add("clock split uses actual bounded carry",gs.includes("carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)")&&gs.includes("by_cases hNG : carry q Q = 0")&&gs.includes("have hG : carry q Q = 1 := by omega"));
 add("both actual width equations",gh.includes("carry q Q = 0 ∧ Q = T")&&gh.includes("carry q Q = 1 ∧ Q+1 = T"));
 for(let j=0;j<7;j++){
  add("finite output join "+j,gs.includes("(hqt "+j+" (by omega)).trans h"+j));
  add("normalized nongrowing cell "+j,gs.includes("folded_step q Q "+j+" ")&&gs.includes("simp only [Nat.reduceAdd] at q"+j+"LoB q"+j+"HiB q"+j+"Low q"+j+"High q"+j+"Emit"));
 }
 for(const formula of [
  "[5,2,3,3,6,13+5*e,13+5*f-10*e]",
  "[0,0,0,0,0,0,1,1-e]",
  "[0,0,0,0,0,1,1-e,1-f]"
 ])add("nongrowing full profile "+formula,gh.includes(formula));
 add("nongrowing Nat subtraction closed under bit splits",gs.includes("rcases hECases with he0 | he1 <;> rcases hFCases with hf0 | hf1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega"));
 add("growing actual prefix coefficient formula",gs.includes("q 2 = 1+9*carry q (Q-2)")&&gs.includes("q 3 = 5+9*carry q (Q-3)")&&gs.includes("q 4 = 8+9*carry q (Q-4)"));
 add("growing delayed emission",gs.includes("(q (i+1) + carry q (i+1)) % 10 +")&&gs.includes("(q i + carry q (L-(i+1))) % 10")&&gs.includes("folded_delay_update q L i")&&gs.includes("folded_emission_overflow q L (i+1) hi hG"));
 for(const i of [3,4,5,6])add("normalized growing cell "+i,gs.includes("simp only [Nat.reduceAdd] at hEmit"+i));
 add("six witnesses are exact reflected carry cuts",flat(gs).includes(flat("refine ⟨carry q (Q-2), carry q (Q-3), carry q (Q-4), carry q (Q-5), carry q (Q-6), carry q (Q-7), hHi2B, hHi3B, hHi4B, hHi5B, hHi6B, hHi7B, ?_, ?_⟩")));
 add("actual growing reflected array retained",gh.includes("[1,1,a,b,c,d,z,r]")&&gt.growing_witness_count===6);
 add("e0 physical forced ports",gs.includes("have hCuts : carry q (Q-4) = 1 ∧ carry q (Q-5) = 0")&&gs.includes("have hZ : carry q (Q-6) = 0 := by omega"));
 add("e0 forced last target bit and coefficients",gs.includes("have hfOne : f = 1 := by omega")&&gs.includes("have hq5 : q 5 = 9 := by omega")&&gs.includes("have hq6 : q 6 = 7 := by omega"));
 add("e0 finite boundary derived internally",gs.includes("have hLo7 : carry q 7 = 0 := by omega")&&gs.includes("by_cases hSeven : Q = 7")&&gs.includes("have hBad : carry q 7 = 1 := by simpa only [hSeven] using hG"));
 add("e0 complete strengthened arm",gh.includes("e = 0 ∧ f = 1 ∧ c = 1 ∧ d = 0 ∧ z = 0 ∧ 8 ≤ Q")&&gh.includes("[9,14,1+9*a,5+9*b,17,9,7]")&&gh.includes("[0,0,1,a,b,1,1,0]"));
 add("e1 actual low cuts",gs.includes("q 5 = 8+9*carry q (Q-5) ∧ carry q 6 = carry q (Q-5)")&&gs.includes("q 6 = 9*f+9*carry q (Q-6) ∧ carry q 7 = carry q (Q-6)"));
 add("e1 complete coefficient and low arrays",gh.includes("[9,14,1+9*a,5+9*b,8+9*c,8+9*d,9*f+9*z]")&&gh.includes("[0,0,1,a,b,c,d,z]"));
 add("e1 final correlations kept",gh.includes("(f = 0 → z ≤ d ∧ z ≤ r)")&&gh.includes("(f = 1 → d ≤ z ∧ r ≤ z)"));
 add("last forward and reflected quotient remain physical",gs.includes("carry q (Q-6) = (q 6 + carry q (Q-7)) / 10")&&gs.includes("carry q 7 = (q 6 + carry q 6) / 10 := rfl"));
 add("full18 caller literal",ahp.caller===php.caller&&ahp.args.length===18&&same(ahp.args,ap.target.arguments));
 const renamed=ph.replace(/^theorem\s+\S+/,"theorem "+ap.target.endpoint);
 add("only one guarded SAME result added",ah===renamed.slice(0,-3)+at.same_witness_extension+renamed.slice(-3));
 add("full18 source and imported type exact",occurrence(as,ah+" := by\n")===1&&occurrence(aa,at.types[0].full_imported_header+" := by\n")===1&&at.types[0].full_imported_header===ah.replace(/^theorem\s+\S+/,"example"));
 add("full18 imported call explicit",flat(aa).includes(flat("exact @"+ap.target.qualified_endpoint+" "+ahp.args.join(" "))));
 const pterms=A.parent.constructor_terms,newConstructor=ap.retention.new_constructor,newTerms=newConstructor.slice(1,-1).split(",").map(s=>s.trim());
 const proof=as.slice(as.indexOf(ah+" := by\n")+ah.length+7,as.indexOf("\n#print axioms"));
 const match=/obtain ⟨([^⟨⟩]+)⟩ := hSelected/.exec(proof),obtained=match[1].split(",").map(s=>s.trim());
 add("literal parent265 decomposition",pterms.length===268&&obtained.length===265&&same(obtained,pterms.slice(3)));
 add("literal265 retained constructor prefix",newTerms.length===269&&same(newTerms.slice(0,-1),pterms)&&newTerms.at(-1)==="hMaskEightNongrowth"&&as.includes("  exact "+newConstructor+"\n"));
 add("same35 witnesses no new rows",ap.retention.same_witness_names.length===35&&same(ap.retention.same_witness_names,A.derivation.witnesses)&&ap.retention.new_canonical_rows===0&&ap.retention.new_caller_premises===0);
 add("same physical edge from existing parent",ph.includes("Admissible S1 (columnSum s1 S1)")&&ph.includes("nextWidth (columnSum s1 S1) S1 = S")&&ph.includes("j < S → nextColumns (columnSum s1 S1) S1 j = columnSum s S j"));
 add("same canonical times",ph.includes("Canonical (orbit 196 (t-25)) s S")&&ph.includes("Canonical (orbit 196 (t-26)) s1 S1"));
 add("same returned bit coefficients",ph.includes("[10,4+9*sa,6+9*sb,6+9*sc,4+9*sd,7+9*se,8+9*sf]"));
 for(let j=0;j<7;j++)add("actual coefficient list projection "+j,occurrence(proof,"congrArg (fun xs : List Nat => xs.getD "+j+" 0) hSCoefficients")===1);
 add("no new caller clock or time",ahp.caller===php.caller&&!/\b(?:canonical_predecessor|canonical_same_physical_row|canonical_orbit_predecessor)\b/.test(proof));
 add("actual mask guard exact",proof.includes("intro hbZero hcZero hdOne heZero hfZero")&&at.same_witness_extension.includes("sb = 0 → sc = 0 → sd = 1 → se = 0 → sf = 0"));
 add("sa0 supplied by previous result",proof.includes("simpa only [hFirstBitZero,Nat.mul_zero,Nat.add_zero] using hS1Raw"));
 add("same target prefix and derived room",same(ap.actual_application.target_prefix,[10,4,6,6,13,7,8])&&proof.includes("have hSRoom : 8 ≤ S := Nat.le_trans (by decide : 8 ≤ 22) hSLarge"));
 add("one full19 public call on same rows",occurrence(proof,gm+"."+gp.target.endpoint.split(".").at(-1))===1&&flat(proof).includes(flat("(columnSum s1 S1) (columnSum s S) S1 S 0 0 hs1Adm hs1Width hs1Join hSRoom (by decide) (by decide) hS0 hS1 hS2 hS3 hS4 hS5 hS6")));
 add("NG projection exact",proof.includes("exact hNongrowing.1"));
 add("e0 arm conflicts with f0",proof.includes("have hImpossible : (0 : Nat) = 1 := hZero.2.1"));
 add("e1 arm conflicts with e0",proof.includes("have hImpossible : (0 : Nat) = 1 := hOne.1"));
 add("actual source does not repeat arithmetic supplier proof",!/\b(?:folded_step|folded_carry_transition|growing_successor_emission)\b/.test(clean(proof)));
 add("complete new audit axiom queries",ga.includes("#print axioms "+gp.target.endpoint)&&aa.includes("#print axioms "+ap.target.qualified_endpoint));
 add("only two actual direct imports",same(imports(as),[pm,gm]));
 add("unchanged parent options",same(as.match(/^set_option .*$/gm),ps.match(/^set_option .*$/gm)));
 add("all complete72 source bodies authenticated",A.sources.length===72&&all.size===72&&A.sources.every(x=>exact(x.body,x)&&same(imports(x.body),x.imports)));
 const edges=A.sources.flatMap(x=>x.imports.filter(d=>all.has(d)).map(to=>({from:x.module,to})));
 const ekey=e=>e.from+"->"+e.to,rank=new Map(ac.topological_build_order.map((x,i)=>[x,i]));
 add("exact112 dependency edges",edges.length===112&&ac.project_edges===112&&same(edges.map(ekey).sort(),ac.edges.map(ekey).sort()));
 add("complete dependency order",rank.size===72&&edges.every(e=>rank.get(e.to)<rank.get(e.from)));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of all.get(m).imports)if(all.has(d))visit(d);}visit(am);
 add("no packet-union-only sources in actual cone",seen.size===72);
 const pc=JSON.parse(A.parent.files.find(x=>x.kind==="source_closure").body);
 add("all70 old sources and109 edges literal",same(ac.nodes.slice(0,70),pc.nodes)&&same(ac.edges.slice(0,109),pc.edges));
 add("historical selection overlays unchanged",same(ac.inherited_source_selection_overlays,pc.source_selection_overlays)&&same(ac.inherited_selected_RowIdentification,pc.selected_RowIdentification));
 add("no new native authority",gp.native===null&&ap.native===null&&ap.target.native===null&&ap.target.object===null&&ap.runtime===null&&ap.base_commit===null&&ac.native===null);
 const gi=JSON.parse(G.inverse.body);
 add("complete generic inverse authenticated",exact(G.inverse.body,G.inverse.identity)&&gi.creation_pairs.length===8&&gi.literal_copies.length===4);
 for(const p of gi.creation_pairs)add("generic whole creation "+p.kind,p.before===""&&exact(p.before,p.before_identity)&&exact(p.after,p.after_identity)&&p.after===gf(p.kind).body);
 const ht=gi.header_transform;
 add("generic header inverse both directions",ht.before===gh&&ht.after===gt.full_imported_header&&ht.before.slice(ht.position,ht.position+ht.old.length)===ht.old&&ht.before.slice(0,ht.position)+ht.new+ht.before.slice(ht.position+ht.old.length)===ht.after&&ht.after.slice(0,ht.position)+ht.old+ht.after.slice(ht.position+ht.new.length)===ht.before);
 const donors=new Map([...G.sources,...G.donors].map(x=>[x.computed_git_blob,x]));
 for(const p of gi.literal_copies){const d=donors.get(p.donor_identity.computed_git_blob);add("generic complete helper correspondence "+p.name,!!d&&exact(d.body,p.donor_identity)&&d.body.slice(p.donor_start,p.donor_start+p.text.length)===p.text&&gs.slice(p.target_start,p.target_start+p.text.length)===p.text);}
 for(const p of gi.proof_correspondences){const d=donors.get(p.donor_identity.computed_git_blob);add("generic copied prefix proof correspondence",!!d&&exact(d.body,p.donor_identity)&&d.body.slice(p.donor_start,p.donor_start+p.before.length)===p.before&&gs.slice(p.target_start,p.target_start+p.after.length)===p.after&&p.before.split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n")===p.after&&p.after.split("\n").map(l=>l?"  "+l:l).join("\n")===p.before);}
 const ai=A.inverse;
 add("actual complete inverse shape",ai.creation_pairs.length===6&&ai.interface_transforms.length===4&&ai.counts.complete_stages===10&&ai.counts.complete_positions===10);
 for(const p of [...ai.creation_pairs,...ai.interface_transforms]){
  let s=p.before,ok=exact(s,p.before_identity)&&exact(p.after,p.after_identity);
  for(const e of p.stages){ok=ok&&s.slice(e.position,e.position+e.before.length)===e.before;s=s.slice(0,e.position)+e.after+s.slice(e.position+e.before.length);}
  ok=ok&&s===p.after;
  for(const e of [...p.stages].reverse()){ok=ok&&s.slice(e.position,e.position+e.after.length)===e.after;s=s.slice(0,e.position)+e.before+s.slice(e.position+e.after.length);}
  add("actual complete inverse "+p.label,ok&&s===p.before);
 }
 const cc=ai.literal_correspondences[0];
 add("actual inherited namespace context literal",exact(cc.body,cc.identity)&&ps.slice(cc.donor_start,cc.donor_start+cc.body.length)===cc.body&&as.slice(cc.source_start,cc.source_start+cc.body.length)===cc.body);
 for(const r of C.author_records){
  add("author raw records authenticated "+r.label,[r.index,r.verifier,r.checks].every(x=>exact(x.body,x.identity)));
  add("author saved single exact reproduction "+r.label,r.reproduction.executions===1&&r.reproduction.exact===true&&r.reproduction.result_body===r.checks.body);
 }
 const gr=JSON.parse(C.author_records[0].checks.body),ar=JSON.parse(C.author_records[1].checks.body);
 add("author136 and179 counts",gr.check_count===136&&gr.failed_count===0&&ar.passed===179&&ar.failed===0);
 add("review scope exact",same(C.scope,{new_modules:2,full_endpoints:2,explicit_arguments:[19,18],total_explicit_arguments:37,retained_selected_terms:265,current_selected_terms:266,same_witnesses:35,union_project_nodes:72,union_project_edges:112}));
 add("no graph or native execution in review",C.execution.source_review_only&&C.execution.lean_executed===false&&C.execution.graph_algorithm_executions===0&&C.execution.provider_requests===0&&C.execution.ref_actions===0&&C.execution.native_acceptance===null);
 add("historical authorship overlap disclosed",C.reviewer_overlap.includes("historical parent/helper")&&C.reviewer_overlap.includes("Strip-authored"));
 return {schema:"p196-remaining-family-actual266-independent-checks-v1",status:"PASS_SOURCE_ONLY",passed:result.length,failed:0,scope:C.scope,selected_sources:C.reviewed_sources,author_reproductions:{generic136:"EXACT_ONCE_SAVED",actual179:"EXACT_ONCE_SAVED"},checks:result,qualification:"Independent complete new-proof and interface read, bounded literal source/inverse/closure checks and two separately completed author reproductions. No Lean or accepted proof replay, graph algorithm, provider intake, native run, ref mutation or occurrence claim."};
}
