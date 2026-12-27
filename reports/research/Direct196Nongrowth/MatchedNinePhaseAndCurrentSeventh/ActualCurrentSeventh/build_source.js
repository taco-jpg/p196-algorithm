return function buildActualGroupThreeCurrentSeventh(i){
  const {H,U,T}=new Function(i.engine+i.parser+"return {H,U,T};")();
  const module="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeCurrentSeventh";
  const name="actual196_older_third_group3_current_seventh",full=module+"."+name;
  const parentName="actual196_older_third_group3_eight_finite_frontier";
  const ps=U.signature(i.parent_source,parentName),pa=U.signature(i.parent_audit,"audit","example");
  const point=U.signature(i.point_source,"physical_forward_seventh_one_two");
  const new66=U.signature(i.new66_source,"residual_third_f6_three_twelve_next");
  const old66=U.signature(i.old66_source,"residual_third_f6_three_twelve");
  if(new66.binderText!==old66.binderText)throw Error("The exact66 caller changed");
  const pointMap={b:"(columnSum b B)",f:"(columnSum f U)",a:"(columnSum a V)",e:"(columnSum e W)",d:"(columnSum d L)",P:"U"};
  const pointApplied=U.replaceNames(point.returnType,pointMap);
  const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    (columnSum f U 5 = 6 →\n                      columnSum m N 6 = 3 ∨ columnSum m N 6 = 12) ∧\n                    ("+pointApplied+"))";
  const oldTail=T.split(ps.returnType,"∧").at(-1),oldAuditTail=T.split(pa.returnType,"∧").at(-1);
  const nextTail=U.one(oldTail,i.retained_fifteen_leaf,i.retained_fifteen_leaf+extra,"complete source finite frontier");
  const nextAuditTail=U.one(oldAuditTail,i.retained_fifteen_leaf,i.retained_fifteen_leaf+extra,"complete expanded finite frontier");
  const queries={
    FIFTH:"ElevenFifthSamePredecessors.FifthHistory a e V W L r",
    VU:"V = U+1",UB:"U = B",BC:"B = C",
    F_GROW:"carry (columnSum f U) U = 1",
    B_ZERO:"carry (columnSum b B) B = 0",
    C_ZERO:"carry (columnSum c C) C = 0",
    CLOCK:"[carry (columnSum b B) B,carry (columnSum f U) U,\n        carry (columnSum a V) V,carry (columnSum e W) W] = [0,1,1,1]"
  };
  const projections={};let proof=i.proof_template;
  for(const [key,type] of Object.entries(queries)){
    const path=T.path(ps.returnType,type);if(!path)throw Error("Missing inherited field "+key);
    const term="hCurrent."+path.join(".");projections[key]={type,path,term};
    proof=U.one(proof,"@@"+key+"@@",term,key);
  }
  const fifth=T.at(pa.returnType,projections.FIFTH.path);
  const fifthQueries={
    WV:"W = V+1",A_GROW:"carry (columnSum a V) V = 1",
    E_LOW5:"carry (columnSum e W) 5 = 0",E_BACK4:"carry (columnSum e W) (W-4) = 0",
    E_PREFIX:"[columnSum e W 0,columnSum e W 1,columnSum e W 2,\n    columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2]"
  };
  for(const[key,type]of Object.entries(fifthQueries)){
    const path=T.path(fifth,type);if(!path)throw Error("Missing FifthHistory field "+key);
    const term="hFifth."+path.join(".");projections[key]={type,path,term,parent:"FIFTH"};
    proof=U.one(proof,"@@"+key+"@@",term,key);
  }
  if(/@@/.test(proof))throw Error("Unfilled proof marker");
  const helperNames=["fourth_quadruple","fourth_x_last","same_canonical_next_columns","growing_emission_at","same_actual_adjacent_columns","growing_four_nine_to_fourteen_back"];
  const helpers=helperNames.map(name=>({name,body:U.decl(i.f6_source,name),origin:H.textPin(i.f6_source)}));
  const imports=[
    "P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier",
    "P196.Direct196Nongrowth.ResidualThirdThreeTwelveContinuation",
    "P196.Direct196Nongrowth.CurrentSixForwardSeventhOneTwo"
  ];
  const opens=i.parent_source.split("\n").filter(s=>s.startsWith("open ")||s.startsWith("set_option ")).join("\n");
  const head=imports.map(s=>"import "+s).join("\n")+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The whole full24 M8 parent and complete finite frontier\nare retained with the SAME J/K/M/S/V/W/X witnesses and all original callers.\nUnder the existing group3 W-prefix, both F5 alternatives give current D6=1 or2.\nF5=6 also retains M6=3 or12. Its E-back6 is derived internally from the exact\nFifthHistory and current D5=14. No M-back6 value, new room, or caller premise\nis assumed. The Foundation point returns the full E/D/carry correlation.\n-/\nnamespace "+module+"\n"+opens+"\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeEightFiniteFrontier\n\n";
  const source=head+helpers.map(x=>x.body).join("\n")+"\n"+"theorem "+name+ps.binderText+":\n    ("+ps.returnType+") ∧\n    "+nextTail+proof;
  const auditOpens=i.parent_audit.split("\n").filter(s=>s.startsWith("open ")||s.startsWith("set_option ")).join("\n");
  const audit="import "+module+"\n"+auditOpens+"\nopen "+module+"\n\n#check @"+full+"\n#print "+full+"\n#print axioms "+full+"\n\nexample"+pa.binderText+":\n    ("+pa.returnType+") ∧\n    "+nextAuditTail+" := by\n  exact "+full+"\n    "+ps.names.join(" ")+"\n";
  const ss=U.signature(source,name),aa=U.signature(audit,"audit","example");
  const oldPublic="ResidualThirdForwardZeroExclusion.residual_third_f6_three_twelve";
  const newPublic="ResidualThirdThreeTwelveContinuation.residual_third_f6_three_twelve_next";
  const oldReturn="  exact hSixForward.2\n";
  const newReturn="  exact ⟨hSixForward.1.2, hSixForward.2.1.2.2.2.1, hFutureCuts.2.2⟩\n";
  let changed=U.one(i.old_f6_span,oldPublic,newPublic,"same66 successor");
  changed=U.one(changed,oldReturn,newReturn,"same66 B6 projection");
  if(changed!==i.new_f6_span)throw Error("F6 proof transport has another edit");
  if(!proof.includes(changed.split("\n").map(s=>s?"  "+s:s).join("\n")))throw Error("F6 proof not present literally at increased indentation");
  const inverse={schema:"p196-actual-group3-current-seventh-whole-parent-inverse-v1",
    parent_source:H.textPin(i.parent_source),parent_audit:H.textPin(i.parent_audit),
    unchanged_binders:ps.binderText,whole_source_parent:ps.returnType,whole_literal_parent:pa.returnType,
    old_source_tail:oldTail,old_literal_tail:oldAuditTail,retained_fifteen_leaf:i.retained_fifteen_leaf,
    added_current_leaf:extra,source_tail_inverse:"Delete added_current_leaf exactly once.",
    literal_tail_inverse:"Delete added_current_leaf exactly once.",
    first_conjunct_inverse:"Remove one enclosing pair of parentheses to recover the full prior return type.",
    new_public_premises:0,same_witnesses:["j","k","m","s","v","w","x"],projections,
    copied_helpers:helpers.map(x=>({name:x.name,body:H.textPin(x.body),origin:x.origin})),
    f6_transport:{original_source:H.textPin(i.f6_source),old_span:H.textPin(i.old_f6_span),new_span:H.textPin(i.new_f6_span),
      body_indent_added:2,edits:[{before:oldPublic,after:newPublic},{before:oldReturn,after:newReturn}],
      inverse:"Remove two leading spaces on each nonempty line, then reverse these two unique edits.",
      public66_binders_unchanged:true,E_back6_body_unchanged:true},
    root24:{source:H.textPin(i.point_source),argument_map:pointMap,complete_return_type:pointApplied},
    source:H.textPin(source),audit:H.textPin(audit)};
  const provenance={schema:"p196-actual-group3-current-seventh-source-provenance-v1",...i.authority,
    exact_calls:[
      {module:"P196.Direct196Nongrowth.ResidualThirdThreeTwelveContinuation",endpoint:"residual_third_f6_three_twelve_next",arguments:66,source:H.textPin(i.new66_source),audit:H.textPin(i.new66_audit)},
      {module:"P196.Direct196Nongrowth.CurrentSixForwardSeventhOneTwo",endpoint:"physical_forward_seventh_one_two",arguments:24,source:H.textPin(i.point_source),audit:H.textPin(i.point_audit)}
    ],copied_helpers:inverse.copied_helpers,canonical_transport:"Exact copied representation_next + canonical_columns_agree + LychrelCertificates.orbit_add helper",
    F15_bridge:"Retained common25 gives C output6=0 at width N+1=C; SAME canonical C→B yields B6=0.",
    F6_bridge:"Same66 input map gives M6=3 or12 and B6=9; retained F6 correlation supplies backB6=1.",
    E_bridge:"Copied ce3 proof: E4=4, E5=9, lowE5=0, backE4=0, growth and actual D5=14 imply backE5=backE6=1.",
    qualification:{source_only:true,uncompiled:true,independent_review_pending:true,native:0,host:0,provider_original:0,ref:0,new_scalar_census:false,
      whole_finite_frontier_retained:true,free_M_back6:true,new_caller_premises:0,
      new66_peer_status:"Author-checked/source-only; independent review pending at this construction freeze",
      parent_M8_peer_status:"Author-checked/source-only frozen packet; no separate completed peer pin supplied to this construction"}
  };
  const endpoints={schema:"p196-actual-group3-current-seventh-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,
    source_path:"ActualElevenOlderThirdGroupThreeCurrentSeventh.lean.txt",audit_path:"ImportedAudit.lean.txt",
    source:H.textPin(source),audit:H.textPin(audit),imports,full_endpoints:1,full_arguments:[24],
    endpoints:[{name,fully_qualified_name:full,arguments:ss.names,argument_count:ss.names.length,
      complete_public_header:ss.header,complete_literal_audit:aa.header}],
    source_authority:provenance,qualification:provenance.qualification};
  return {source,audit,delta:U.json(inverse),provenance:U.json(provenance),endpoints:U.json(endpoints)};
};