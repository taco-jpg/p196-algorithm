return function buildActualGroupThreeSix(i){
  const {H,U,T}=new Function(i.engine+i.parser+"return {H,U,T};")();
  const module="P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeSixExclusion";
  const name="actual196_older_third_group3_f6_three_twelve",full=module+"."+name;
  const ps=U.signature(i.parent_source,"actual196_older_third_group3_forward_necessity");
  const pa=U.signature(i.parent_audit,"audit","example");
  const oldTail=T.split(ps.returnType,"∧").at(-1),oldAuditTail=T.split(pa.returnType,"∧").at(-1);
  const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 6 →\n                    columnSum m N 6 = 3 ∨ columnSum m N 6 = 12)";
  const nextTail=U.one(oldTail,i.old_fifteen_extra,i.old_fifteen_extra+extra,"SAME source F15 leaf");
  const nextAuditTail=U.one(oldAuditTail,i.old_fifteen_extra,i.old_fifteen_extra+extra,"SAME literal F15 leaf");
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
    const term="hCurrent."+path.join(".");
    projections[key]={type,path,term};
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
    const term="hFifth."+path.join(".");
    projections[key]={type,path,term,parent:"FIFTH"};
    proof=U.one(proof,"@@"+key+"@@",term,key);
  }
  proof=U.one(proof,"@@PREFIX_BLOCK@@",i.prefix_block,"literal prefix extraction");
  proof=U.one(proof,"@@UPSTREAM_BLOCK@@",i.upstream_block,"literal SAME upstream transport");
  if(/@@/.test(proof))throw Error("Unfilled proof marker");
  const copied=[
    ...["fourth_quadruple","fourth_x_last","same_canonical_next_columns"].map(n=>({name:n,body:U.decl(i.parent_source,n),origin:H.textPin(i.parent_source)})),
    {name:"growing_emission_at",body:U.decl(i.zero_source,"growing_emission_at"),origin:H.textPin(i.zero_source)}
  ];
  const imports=["P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeForwardNecessity","P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion"];
  const opens=i.parent_source.split("\n").filter(s=>s.startsWith("open ")||s.startsWith("set_option ")).join("\n");
  const head=imports.map(s=>"import "+s).join("\n")+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Whole full24 parent and SAME J/K/M/S/V/W/X remain.\nThe existing group3 W-prefix and conclusion-side F5=6 yield M6=3 or12.\nThe previous F5=15 leaf stays literal. Every downstream map follows the SAME\ncanonical adjacent rows. E-back6 is derived from retained FifthHistory and D5=14.\nNo new caller premise or independent M-back6 choice is introduced.\n-/\nnamespace "+module+"\n"+opens+"\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeForwardNecessity\n\n";
  const source=head+copied.map(x=>x.body).join("\n")+"\n"+i.adjacent_helper+"\n"+i.eback_helper+"\n"+"theorem "+name+ps.binderText+":\n    ("+ps.returnType+") ∧\n    "+nextTail+proof;
  const auditOpens=i.parent_audit.split("\n").filter(s=>s.startsWith("open ")||s.startsWith("set_option ")).join("\n");
  const audit="import "+module+"\n"+auditOpens+"\nopen "+module+"\n\n#check @"+full+"\n#print "+full+"\n#print axioms "+full+"\n\nexample"+pa.binderText+":\n    ("+pa.returnType+") ∧\n    "+nextAuditTail+" := by\n  exact "+full+"\n    "+ps.names.join(" ")+"\n";
  const ss=U.signature(source,name),aa=U.signature(audit,"audit","example");
  const inverse={schema:"p196-actual-group3-f6-whole-parent-inverse-v1",
    parent_source:H.textPin(i.parent_source),parent_audit:H.textPin(i.parent_audit),
    unchanged_binders:ps.binderText,whole_source_parent:ps.returnType,whole_literal_parent:pa.returnType,
    old_source_tail:oldTail,old_literal_tail:oldAuditTail,retained_fifteen_leaf:i.old_fifteen_extra,
    added_six_leaf:extra,source_tail_inverse:"Delete only added_six_leaf, once.",
    literal_tail_inverse:"Delete only added_six_leaf, once.",
    first_conjunct_inverse:"Remove one enclosing pair of parentheses to recover the full prior return type.",
    new_public_premises:0,same_witnesses:["j","k","m","s","v","w","x"],projections,
    copied_helpers:copied.map(x=>({name:x.name,body:H.textPin(x.body),origin:x.origin})),
    literal_prefix_block:H.textPin(i.prefix_block),literal_upstream_block:H.textPin(i.upstream_block),
    new_helpers:[{name:"same_actual_adjacent_columns",body:H.textPin(i.adjacent_helper)},
      {name:"growing_four_nine_to_fourteen_back",body:H.textPin(i.eback_helper)}],
    source:H.textPin(source),audit:H.textPin(audit)};
  const provenance={schema:"p196-actual-group3-f6-source-provenance-v1",...i.authority,
    exact_common_call:{module:"P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion",
      endpoint:"residual_third_f6_three_twelve",arguments:66,source:H.textPin(i.common66_source),audit:H.textPin(i.common66_audit)},
    copied_helpers:inverse.copied_helpers,canonical_transport:"representation_next + canonical_columns_agree + LychrelCertificates.orbit_add",
    E_bridge:"E4=4, E5=9, lowE5=0, backE4=0, growth and actual D5=14 force backE5=backE6=1",
    qualification:{source_only:true,native:0,host:0,provider_original:0,ref:0,new_scalar_census:false,
      separate_full48_peer:"Separate supplier review; not credited by this author construction",
      unchanged_F15:true,free_M_back6:true,new_caller_premises:0}};
  const endpoints={schema:"p196-actual-group3-f6-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,
    source_path:"ActualElevenOlderThirdGroupThreeSixExclusion.lean.txt",audit_path:"ImportedAudit.lean.txt",
    source:H.textPin(source),audit:H.textPin(audit),imports,full_endpoints:1,full_arguments:[24],
    endpoints:[{name,fully_qualified_name:full,arguments:ss.names,argument_count:ss.names.length,
      complete_public_header:ss.header,complete_literal_audit:aa.header}],
    source_authority:provenance,qualification:provenance.qualification};
  return {source,audit,delta:U.json(inverse),provenance:U.json(provenance),endpoints:U.json(endpoints)};
};