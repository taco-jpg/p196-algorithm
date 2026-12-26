function verifyTwoFourSevenSourceReview(I,U,G){
 const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const declarations=new Function(I.extractor+"\nreturn declarations;")(),binderNames=new Function(I.binder_extractor+"\nreturn binderNames;")();
 const S=I.source,A=I.audit,ds=declarations(S),by=Object.fromEntries(ds.map(x=>[x.name,x])),db=Object.fromEntries(declarations(I.donor).map(x=>[x.name,x]));
 for(const k of["source","audit","donor","global"])for(const f of["bytes","sha256","git_blob"])add("input."+k+"."+f,pin(I[k])[f]===I.input_pins[k][f],pin(I[k])[f]);
 add("imports.exact",JSON.stringify([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 add("audit.import_exact",JSON.stringify([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify([I.config.module]));
 for(const t of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("option."+t,S.includes(t));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("source.no_proof_bypass",!/\b(?:sorry|admit|axiom|unsafe|opaque|native_decide)\b/.test(code));
 add("source.no_suppression",!/set_option\s+(?:linter\.\S+|warningAsError)\s+false/.test(code));
 add("source.no_global_assumptions",!/\b(?:variable|constant)\b/.test(code));
 const name="actual196_two_four_seven_affine_incoming_profile",fqn=I.config.module+"."+name,pubs=ds.filter(x=>!x.private);
 add("source.only_expected_public",pubs.length===1&&pubs[0].name===name&&pubs[0].kind==="theorem");
 add("source.exact18_declarations",ds.length===18);
 add("source.unique_declarations",new Set(ds.map(x=>x.name)).size===ds.length);
 const raw=by[name].raw_type,ar=A.slice(A.indexOf("example")+7,A.indexOf(":=")),type=raw.trim(),args=binderNames(raw);
 add("audit.one_example",(A.match(/^example\b/gm)||[]).length===1);
 add("audit.complete_type_equal",type===ar.trim());
 add("audit.exact_application",A.includes(fqn+" "+args.join(" ")));
 add("public.13_callers",JSON.stringify(args)===JSON.stringify(["k","W","b","v","d","hk","hc","hW","hb","hv","h0","h1","h2"]));
 const prints=[...S.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),aprints=[...A.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 add("source.axiom_print",JSON.stringify(prints)===JSON.stringify([fqn]));
 add("audit.axiom_print",JSON.stringify(aprints)===JSON.stringify([fqn]));
 add("source.print_inside_namespace",S.indexOf("#print axioms ")<S.lastIndexOf("\nend "+I.config.module));
 const donorNames=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","same_canonical_columns","actual_predecessor","ng_0_0_2","growing_head_small","affine_low_carry"];
 for(const n of donorNames)add("reuse."+n+".exact_whole",by[n].text===db[n].text);
 const DP=JSON.parse(I.donor_peer_text); const dpp=pin(I.donor_peer_text); for(const f of ["bytes","sha256","git_blob"])add("donor_peer."+f,dpp[f]===I.input_pins.donor_peer[f]);
 add("donor_peer.schema",DP.schema==="p196-independent-source-api-review-v1");add("donor_peer.status",DP.status==="SOURCE_API_PASS_NATIVE_PENDING");add("donor_peer.source",DP.source?.commit===I.donor_origin.commit&&(DP.source.git_blob||DP.source.git_blob_sha1)===I.input_pins.donor.git_blob);
 const F=I.foundation_signatures;
 for(const[n,parts]of Object.entries({
  folded_carry_transition:["carry q (i + 1) = (q i + carry q i) / 10 ∧","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
  next_column_no_overflow:["2 * q i + carry q i + carry q (L - 1 - i)"],
  next_column_overflow_outer:["nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],
  folded_delay_update:["(q i + carry q (L - 1 - i)) % 10"],
  folded_emission_overflow:["(q i + carry q i) % 10 + extended q L (L - i)"],
  carry_bounded:["∀ i, i ≤ L → carry q i ≤ 1"],
  canonical_exists:["(hn : 0 < n)"],
  orbit_positive:["0 < Lychrel196.orbit n k"],
  representation_next:["∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"],
  decimalLength_of_canonical:["decimalLength n = L"],
  value_injective:["∀ i, i < L → a i = b i"],
  columnSum_symmetric:["columnSum d L i = columnSum d L (L - 1 - i)"]
 }))add("foundation."+n,parts.every(p=>F[n].includes(p)));
 const gt=declarations(I.global).find(x=>x.name==="actual196_outer_one_tail").raw_type;
 add("global.same_actual_signature",gt.includes("(hc : Canonical (orbit 196 t) d W)")&&gt.includes("(hzero : columnSum d W 0 = 1)"));
 add("global.upper_tail_bound",gt.includes("0 < columnSum d W 1 →")&&gt.includes("columnSum d W 2 ≤ columnSum d W 1 + 9"));
 add("global.no_positive_time_premise",!gt.includes("0 < t")&&!gt.includes("1 ≤ t"));
 const tests=I.source_fragment_checks;
 for(const t of tests){const scope=t.declaration?by[t.declaration][t.part||"text"]:type;add(t.id,t.includes.every(v=>scope.includes(v)));}
 for(const[n,caseNames]of[["ng_four_seven",["hbCases"]],["ng_four_seven_third",["hbCases","hvCases"]],["growing_four_seven_second",["hzCases","hhCases","hbCases"]],["growing_four_seven_third",["hzCases","hhCases","hrCases","hbCases","hvCases"]]])add("scalar."+n+".bit_cases",caseNames.every(c=>by[n].text.includes("rcases "+c+" with rfl | rfl")));
 for(const i of[0,1,2])add("public.join."+i,by[name].text.includes("(hcols "+i+" (by omega)).trans h"+i));
 add("public.width5_precedes_predecessor",by[name].text.indexOf("have hW5 : 5 ≤ W")<by[name].text.indexOf("actual_predecessor k W d hk hc hW5"));
 add("scope.no_false_or_palindrome_conclusion",!type.includes("False")&&!type.includes("IsPalindrome"));
 if(I.author_api){
  const P=I.author_api,B=P.bindings?.[0],R=I.author_reuse;
  add("author.sole_binding",P.bindings?.length===1&&B.endpoint===fqn);
  add("author.trimmed_type_exact",B.type_trimmed===type);
  add("author.raw_display_trim_exact",B.type_raw.trim()===type);
  for(const f of ["bytes","sha256","git_blob"])add("author.raw_display_pin."+f,pin(B.type_raw)[f]===B.type_utf8_pin[f]);
  add("author.caller_order",JSON.stringify(B.explicit_callers)===JSON.stringify(args));
  add("author.application",B.application===fqn+" "+args.join(" "));
  add("author.source_pair",P.source_pair===I.config.source_commit);
  for(const k of ["source","audit"]){const path=I.config.prefix+"/sources/"+(k==="source"?"TwoFourSevenAffineIncomingProfile.lean.txt":"ImportedAudit.lean.txt");for(const f of ["bytes","sha256","git_blob"])add("author."+k+"."+f,P.source_pins?.[path]?.[f]===I.input_pins[k][f]);}
  add("author.native_pending",P.native_acceptance===false);
  add("author.reuse.exact11",R.utilities.length===11);
  for(const n of donorNames){const u=R.utilities.find(x=>x.name===n);add("author.reuse."+n,u?.origin===I.donor_origin.commit&&u?.source_path===I.donor_origin.path&&u?.literal_body===by[n].text&&["bytes","sha256","git_blob"].every(f=>pin(u.literal_body)[f]===u.body_pin[f]));}
  add("author.global_source_bound",["bytes","sha256","git_blob"].every(f=>R.accepted_global.source_pin[f]===I.input_pins.global[f]));
  add("author.global_same_row_application",R.accepted_global.application==="Actual196OuterOneGlobal.actual196_outer_one_tail (k-1) a L hprev hp0");

 }

 return {schema:"p196-two-four-seven-independent-static-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,public_type:type,raw_public_type:raw,raw_expanded_type:ar,type_pins:{source_raw:pin(raw),audit_raw:pin(ar),trimmed:pin(type)},argument_order:args,donor_names:donorNames,global_public_type:gt.trim(),axiom_commands:{source:prints,audit:aprints},native_actions:0,old_scalar_census_reruns:0};
}
