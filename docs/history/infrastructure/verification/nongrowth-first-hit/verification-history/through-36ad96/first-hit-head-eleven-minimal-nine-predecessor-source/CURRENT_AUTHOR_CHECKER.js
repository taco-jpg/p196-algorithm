return function checkCurrent(I,H){
 const checks=[]; const add=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const T=JSON.parse(I.types), P=JSON.parse(I.parent_types), api=JSON.parse(I.api);
 const R=new Function(T.reader.text+";return makeTypeReader();")();
 const nat=new Function(T.explicit_nat_binders.text+";return nat;")();
 const aliases=new Function(T.zero_argument_alias.text+";return aliases;")();
 const N=R.normalizer(Object.fromEntries(Object.entries(T.definitions).map(([n,d])=>[n,{params:d.params,ast:nat(aliases(d.ast))}])));
 const C=a=>N(nat(aliases(a)));
 for(const key of ["source","audit","types","generator","api","dedup"])add("whole current "+key+" fingerprint",eq(H.fingerprint(I[key]),I.pins[key]));
 add("whole retained parent type-map fingerprint",eq(H.fingerprint(I.parent_types),I.pins.parent_types));
 add("exact two direct imports",eq(I.source.split("\n").filter(x=>x.startsWith("import ")),["import OneEightLow111FirstHitHeadElevenMinimalTerminalCore","import OneEightLow111FirstHitHeadElevenZeroRunStrictWidthCore"]));
 add("current source/audit pins in type authority",eq(T.source,I.pins.source)&&eq(T.audit,I.pins.audit));
 add("complete original 47 templates preserved",Object.keys(P.definitions).length===47);
 for(const name of Object.keys(P.definitions))add("complete inherited template unchanged: "+name,eq(T.definitions[name],P.definitions[name]));
 add("50 complete templates and 47 reached",T.map_entry_count===50&&T.reached_count===47&&T.unused.length===3);
 add("three exact new definition names",eq(T.new_definition_names,["NineFlatPredecessor","MinimalNinePredecessorData","FullHeadElevenMinimalNinePredecessorCases"]));
 for(const name of T.new_definition_names){
  const d=R.defFrom(I.source,name);
  add("complete current definition template: "+name,eq(d.params,T.definitions[name].params)&&eq(d.ast,T.definitions[name].ast));
  add("current definition source authority: "+name,T.definition_origins[name].pin.git_blob_sha1===I.pins.source.git_blob_sha1);
 }
 add("complete public arities 8/7/0",eq(T.interfaces.map(x=>x.arity),[8,7,0]));
 for(const spec of T.interfaces){
  const s=R.declaration(I.source,spec.name), a=R.declaration(I.audit,spec.literal);
  add("complete current source header: "+spec.name,s.header===spec.header);
  add("literal binder count: "+spec.name,s.groups.length===a.groups.length);
  for(let k=0;k<s.groups.length;k++)add("literal input "+spec.name+"."+s.groups[k].name,s.groups[k].name===a.groups[k].name&&eq(C(s.groups[k].ast),C(a.groups[k].ast)));
  add("entire literal result: "+spec.name,eq(C(s.resultAst),C(a.resultAst)));
  add("literal proof is exact full application: "+spec.name,a.body==="by\n  exact P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessor."+spec.name+(s.groups.length?" "+s.groups.map(x=>x.name).join(" "):""));
 }
 const publicNames=[...I.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 const literalNames=[...I.audit.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 add("three current public endpoints",eq(publicNames,T.interfaces.map(x=>x.name)));
 add("three complete literal endpoints",eq(literalNames,T.interfaces.map(x=>x.literal)));
 const qs=x=>x.split("\n").filter(l=>/^#(check|print axioms) /.test(l));
 add("six exact fully qualified source outputs",qs(I.source).length===6&&T.interfaces.every(x=>qs(I.source).includes("#check P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessor."+x.name)&&qs(I.source).includes("#print axioms P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessor."+x.name)));
 add("six exact fully qualified literal outputs",qs(I.audit).length===6&&T.interfaces.every(x=>qs(I.audit).includes("#check P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessorLiteralAudit."+x.literal)&&qs(I.audit).includes("#print axioms P196.Research.OneEightLow111FirstHitHeadElevenMinimalNinePredecessorLiteralAudit."+x.literal)));
 function appendLast(a,factor){if(a[0]==="op"&&a[1]==="∧")return["op","∧",a[2],appendLast(a[3],factor)];if(a[0]==="bind"&&a[1]==="∃")return["bind",a[1],a[2],a[3],appendLast(a[4],factor)];return["op","∧",a,factor];}
 const factor=R.parse("NineFlatPredecessor t W b f");
 add("SAME entire MinimalTerminalLateData payload retained before added factor",eq(T.definitions.MinimalNinePredecessorData.ast,appendLast(P.definitions.MinimalTerminalLateData.ast,factor)));
 const full=T.definitions.FullHeadElevenMinimalNinePredecessorCases.ast;
 add("whole original global parent remains first conjunct",full[0]==="op"&&full[1]==="∧"&&eq(full[2],R.parse("FullHeadElevenMinimalTerminalCases t L d")));
 add("original nominal structures remain exact",eq(T.nominal_structures,P.nominal_structures));
 add("original zero-argument conjecture alias retained",eq(T.zero_argument_alias,P.zero_argument_alias));
 const copied=api.copied_private_helpers[0];
 add("one exact zero-credit earlier-even helper retained",copied.name==="earlier_zero_prefix_even"&&copied.new_mathematical_credit===0&&I.source.includes(copied.whole_text)&&I.sources.minimal.raw.includes(copied.whole_text));
 function header(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(raw);return m?raw.slice(m.index,raw.indexOf(":=",m.index)).trimEnd():null;}
 for(const row of api.rows){
  const v=I.sources[row.source_key];
  add("whole API-source pin: "+row.name,eq(H.fingerprint(v.raw),row.pin));
  add("complete existing API header: "+row.name,header(v.raw,row.name)===row.header);
 }
 for(const d of api.computational_definitions)add("exact original computational definition: "+d.name,I.sources.foundation.raw.includes(d.raw));
 const body=name=>R.declaration(I.source,name).body;
 const strip=body("nine_strip_first_fourteen"), current=body("same_minimal_terminal_nine_predecessor"), actual=body("actual_flat_nine_middle_predecessor");
 add("interval proof uses actual finite fuel induction",strip.includes("induction fuel with")&&strip.includes("i+1")&&strip.includes("flat_eighteen_blocks_zero_one"));
 add("nine strip carries both original coupled boundary bits",I.source.includes("carry q i=0 → carry q (N-i)=1 →")&&strip.includes("stay.2.1 nextHigh"));
 add("terminal strip is blocked by actual middle18",strip.includes("admissible flat physical bInside low high middle"));
 add("first high retains selected interval",actual.includes("FirstHigh q N h")&&actual.includes("interval i")&&actual.includes("nine_strip_first_fourteen"));
 add("actual predecessor extracted before physical use",actual.indexOf("previous_columns")>=0&&actual.indexOf("previous_columns")<actual.indexOf("flat_fourteen_zero_step"));
 add("actual predecessor retains exact full map and width",actual.includes("have sameWidth : K=N")&&actual.includes("p,h,previous,flat,imageWidth,physical"));
 add("zero-filled SAME f excluded by accepted-form actual helper",current.includes("actual_even_half_prefix_high_head_palindrome")&&current.includes("fCanonical")&&current.includes("first (t-2)"));
 add("nine middle is derived from original grow and physical map",current.includes("nine_filled_middle_pair F P W b admissible")&&current.includes("fGrow firstMap five minimal ninePattern pMiddle pair symmetric"));
 add("original e/f witnesses repacked unchanged",current.includes("time,room,e,f,eCanonical,fCanonical,eFlat,fGrow,eHead,fHead")&&current.includes("pMiddle,pair,symmetric,zeroNine,?_"));
 add("new predecessor clock normalized exactly",current.includes("have clock : (t-2)-1=t-3 := by omega")&&current.includes("rw [clock] at pCanonical"));
 add("global caller keeps seven original inputs",T.interfaces[1].arity===7);
 add("global implication invokes retained MinimalTerminal source once",body(T.interfaces[1].name).split("first_hit_full_head_eleven_minimal_terminal_cases").length===2);
 add("global conditional attachment preserves same b/c/j guards",body(T.interfaces[1].name).includes("b c j firstB firstC before core terminal minimal"));
 add("global first-hit history restricts to same earlier time",body(T.interfaces[1].name).includes("first s (Nat.le_trans beforeTime (Nat.sub_le _ _)) hp"));
 add("global iff uses existing canonical first-hit supplier",body(T.interfaces[2].name).includes("exists_first_hit_canonical_of_not_conjecture"));
 add("all 20 declarations and 14 private proof helpers", [...I.source.matchAll(/^(private )?(theorem|def) /gm)].length===20&&[...I.source.matchAll(/^private theorem /gm)].length===14);
 add("resource and strict elaboration settings remain inherited",I.source.includes("set_option maxRecDepth 10000")&&I.source.includes("set_option maxHeartbeats 8000000")&&I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 add("no source proof bypass or evaluation command",!/\b(sorry|admit|native_decide|unsafe|axiom)\b|^#eval /m.test(I.source));
 add("no direct inverse-table or orbit-computation tactic",!/\b(noPred2|ovPred2|pred2|prefixPredecessors)\b/.test(I.source));
 const D=JSON.parse(I.dedup);
 add("old complete-A contract remains scoped distinctly",D.existing[0].source.git_blob_sha1==="3df03987eb9af38b65b65ace91fa8400e2f9081c"&&D.existing[0].required.includes("Complete nineFourteen"));
 add("pending failed parent status retained",D.parent_status.strict_width.native.includes("ORIGINAL_FAILED")&&D.parent_status.least_departure.original_native==="FAILED");
 return {schema:"p196-current-mathematical-source-author-comparisons-v1",author:"/root/cap_continuation",reviewer:null,status:"SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING",checks,current_comparisons:checks.length,passed:checks.every(x=>x.pass),targets:{source:I.pins.source,audit:I.pins.audit},inventory:{public:3,literal:3,arities:[8,7,0],source_outputs:6,audit_outputs:6,templates:50,reached:47,private_helpers:14,exact_old_helper_copies:1,new_finite_screen_cells:0},qualification:"Static current source/full-type/API and preservation checks; no old source suite, inverse enumeration, provider payload or native execution."};
};