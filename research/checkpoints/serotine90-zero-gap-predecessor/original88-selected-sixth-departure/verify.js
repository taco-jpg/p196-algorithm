function verifyOriginal88SelectedSixthDeparture(input) {
  const results=[];
  const check=(name,ok,detail)=>{results.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});};
  const equal=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const P=new Function(input.parser.raw+";return {declaration,parseExpression,flattenRight,normalized,maskComments,lex};")();
  const identity=s=>U.rawIdentity(U.utf8Encode(s));
  const fields=s=>P.flattenRight(P.parseExpression(s).root,"∧");
  const rawIdentity=(name,raw,pin)=>{
    const got=identity(raw);
    check(name+".git",got.computed_git_blob===(pin.git_blob||pin.computed_git_blob));
    check(name+".bytes",pin.bytes===undefined||got.bytes===pin.bytes);
    check(name+".sha256",pin.sha256===undefined||got.sha256===pin.sha256);
  };
  const f=input.files,source=f.source.content,audit=f.audit.content;
  const types=JSON.parse(f.types.content),api=JSON.parse(f.api.content),closure=JSON.parse(f.closure.content),contract=JSON.parse(f.contract.content);
  check("schema",input.schema==="p196-original88-selected-sixth-departure-author-input-v1");
  check("seven_artifacts",Object.keys(f).length===7);
  for(const [role,file] of Object.entries(f))rawIdentity("artifact."+role,file.content,file);
  rawIdentity("parser",input.parser.raw,input.parser);
  rawIdentity("byte_utility",input.byte_utility.raw,input.byte_utility);
  const n="original88_retained_donor_sixth_departure_of_first_bit_zero";
  const pn="original88_retained_donor_fifth_zero_of_first_bit_zero";
  const dn="actual196_five_two_seven_nine_first_departure";
  const d=P.declaration(source,n),parent=P.declaration(input.parent.source.content,pn);
  const dep=P.declaration(input.departure.actual_source,dn);
  const ex=P.declaration(audit.replace(/^example(?=\s)/m,"theorem imported_example"),"imported_example");
  check("caller.full18",d.arguments.length===18);
  equal("caller.literal_parent",d.arguments,parent.arguments);
  for(let i=0;i<18;i++)equal("caller.binder."+i,d.arguments[i],parent.arguments[i]);
  check("caller.free_u17c",d.arguments.some(x=>x.name==="u17c"&&x.type==="Nat"));
  check("caller.no_extra_time",!d.arguments.some(x=>/110/.test(x.type)));
  equal("types.arguments",types.arguments,d.arguments);
  check("types.full_header",types.full_header===d.header);
  check("types.full_result",types.full_result===d.result);
  check("types.imported_header",types.imported_example_header===ex.header.replace(/^theorem imported_example/,"example"));
  check("audit.literal_full18",ex.header.replace(/^theorem imported_example/,"theorem "+n)===d.header);
  check("audit.full_application",ex.proof.includes("exact "+n+"\n    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c\n    hK hRows he hPrefix hwOne"));
  check("audit.import",audit.startsWith("import "+types.module+"\n"));
  for(const ns of ["DecimalDigits","FoldedDecimal","Lychrel196","SevenColumnProjection","P196Research82.Source35OriginalRowIdentification","ZeroGapTwoElevenIncomingClock","ZeroGapGrowingNineCorridorFirstDeparture"])
    check("audit.namespace."+ns,audit.includes(ns));
  check("api.one_endpoint",api.endpoints.length===1);
  check("api.full_header",api.endpoints[0].full_header===d.header);
  check("api.full_result",api.endpoints[0].result===d.result);
  equal("api.caller",api.endpoints[0].arguments,d.arguments);
  check("api.arity18",api.endpoints[0].explicit_arguments===18);
  rawIdentity("api.source",source,api.source);
  rawIdentity("api.audit",audit,api.audit);
  const old=fields(parent.result),all=fields(d.result);
  check("old14_to15",old.length===14&&all.length===15);
  for(let i=0;i<14;i++)check("retained.outer."+i,old[i].raw===all[i].raw);
  equal("types.parent_fields",types.parent_result_fields,old.map(x=>x.raw));
  equal("types.current_fields",types.result_fields,all.map(x=>x.raw));
  const guard=all[14],oldGuard=old[13];
  check("guard.u0_only",guard.kind==="→"&&guard.left.raw==="u17c = 0");
  check("guard.same_d_type",guard.right.kind==="∃"&&guard.right.binder==="d : Nat → Nat");
  const oldD=P.flattenRight(oldGuard.right.body,"∧"),newD=P.flattenRight(guard.right.body,"∧");
  check("same_d.retained13",oldD.length===13&&newD.length===29);
  for(let i=0;i<13;i++)check("same_d.field."+i,oldD[i].raw===newD[i].raw);
  check("same_d.selected_from_parent",d.proof.includes("heZero, ha4nine, hx4two, hd4, hdh5⟩ := hSelected huZero"));
  check("same_d.no_new_canonical_constructor",!/\b(?:canonical_exists|canonical_representation|Nat\.choose|Classical\.choose)\b/.test(P.maskComments(d.proof)));
  check("physical_facts15",types.new_physical_fields.length===15);
  for(let i=0;i<15;i++)check("physical.field."+i,newD[13+i].raw===types.new_physical_fields[i]);
  const W="(((K-1)-1)-1)",L="((K-1)-1)";
  const expectedPhysical=[
    "f13 ≤ 1",
    "columnSum r16c "+L+" 5 = 1 + f13",
    "carry (columnSum r16c "+L+") ("+L+"-6) = 0",
    "carry (columnSum q15c "+L+") ("+L+"-6) = 0",
    "carry (columnSum p14c "+L+") ("+L+"-6) = f13",
    "columnSum q15c "+L+" 5 = 2 + 2*f13",
    "columnSum p14c "+L+" 5 = 4 + 4*f13",
    "columnSum a17c "+W+" 5 = 10 + f13",
    "carry (columnSum r16c "+L+") 6 = 0",
    "carry (columnSum q15c "+L+") 6 = 0",
    "carry (columnSum p14c "+L+") 6 = 0",
    "carry (columnSum a17c "+W+") 6 = 1",
    "columnSum d "+W+" 5 = 15",
    "carry (columnSum d "+W+") 6 = 1",
    "carry (columnSum d "+W+") ("+W+"-6) = f13"
  ];
  equal("physical.exact_actual_rows",types.new_physical_fields,expectedPhysical);
  const depExpected=dep.result.replace(/\bk\b/g,"(t-18)").replace(/\bW\b/g,W)+" ∧\n        i = 5 ∧ columnSum v V 5 = 18";
  check("departure.full_result_literal_specialization",newD[28].raw===depExpected);
  check("types.departure_old",types.retained_departure_result===dep.result);
  check("types.departure_new",types.specialized_departure_result===depExpected);
  check("departure.application_same_d",d.proof.includes(dn+"\n      (t-18) d "+W+" hd (by omega) hd0 hd1 hd2 hd3"));
  const oldNames=input.departure.old_constructor_names,mp=input.departure.local_constructor_map;
  check("departure.constructor76",oldNames.length===76&&new Set(oldNames).size===76);
  check("departure.local_names_distinct",new Set(Object.values(mp)).size===76);
  for(const name of oldNames)check("departure.local_binding."+name,mp[name]==="dep_"+name);
  const tuple=oldNames.map(x=>mp[x]).join(", ");
  check("departure.constructor_two_uses",d.proof.split(tuple).length-1===2);
  check("departure.physical_row_width_distinct",mp.v==="dep_v"&&mp.V==="dep_V"&&!/\bdepV\b/.test(d.proof));
  const final=d.proof.match(/  exact ⟨d,[\s\S]*?hOldestEighteen⟩\s*$/);
  check("constructor.complete_guarded_result",!!final);
  if(final){
    const terms=final[0].slice(final[0].indexOf("⟨")+1,final[0].lastIndexOf("⟩")).split(",").map(x=>x.trim());
    check("constructor107_terms",terms.length===107);
    equal("constructor.same_d_prefix14",terms.slice(0,14),["d","hd","hdAdm","hdNG","hdWidth","hda","hdPrefix","hdLow","hdHigh","heZero","ha4nine","hx4two","hd4","hdh5"]);
    equal("constructor.physical15",terms.slice(14,29),["hf13Bound","hX","hAlphaZero","hBetaZero","hGammaF","hq15Fifth","hp14Fifth","ha17Fifth","hr16Low6","hq15Low6","hp14Low6","ha17Low6","hdFifth","hdLow6","hdHigh6"]);
    equal("constructor.retained76",terms.slice(29,105),oldNames.map(x=>mp[x]));
    equal("constructor.fixed_departure",terms.slice(105),["hFirstFive","hOldestEighteen"]);
  }
  const helper=P.declaration(source,"nongrowing_zero_port_cell");
  const donorHelper=P.declaration(input.private_helper_donor.source,"nongrowing_zero_port_cell");
  check("helper.private_full8",helper.arguments.length===8&&/^private theorem nongrowing_zero_port_cell/m.test(source));
  check("helper.literal_complete_body",helper.body===donorHelper.body&&helper.body+"\n"===input.private_helper_donor.helper);
  rawIdentity("helper.donor_source",input.private_helper_donor.source,input.private_helper_donor.identity);
  check("helper.not_imported",input.private_helper_donor.imported===false&&!/^import .*ZeroGapSource35SelectedEzeroSixthCorrelation/m.test(source));
  check("helper.three_calls",d.proof.split("nongrowing_zero_port_cell").length-1===3);
  check("helper.NoPrivateImport",api.private_helpers[0].imported_private_name===false);
  check("helper.interface_body",api.private_helpers[0].body===helper.body+"\n");
  const sourceImports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  equal("source.two_imports",sourceImports,api.imports);
  check("source.public_one",([...P.maskComments(source).matchAll(/^theorem\s+(\w+)/gm)]).length===1);
  check("source.only_private_one",([...P.maskComments(source).matchAll(/^private theorem\s+(\w+)/gm)]).length===1);
  check("source.no_forbidden_proof_placeholders",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|norm_num)\b/.test(P.maskComments(source).replace(/^#print axioms.*$/gm,"")));
  check("source.no_new_resource_override",!/\b(?:maxRecDepth|maxHeartbeats|maxRecDepth|compiler\.extract_closed)\b/.test(P.maskComments(source)));
  check("source.axiom_print",source.includes("#print axioms "+n));
  check("source.existing_parent_once",d.proof.split(pn).length-1===1);
  check("source.accepted_departure_once",d.proof.split(dn).length-1===1);
  const proofChecks={
    widthL:"have hL7 : 7 ≤ "+L+" := by omega",
    widthW:"have hW6 : 6 ≤ "+W+" := by omega",
    actual_prefix:"have hTop5 : columnSum x13 "+L+" 5 = 8+9*f13",
    f13_bound:"have hf13Bound : f13 ≤ 1 := by omega",
    X:"have hX : columnSum r16c "+L+" 5 = 1 + f13 := by omega",
    alpha:"have hAlphaZero : carry (columnSum r16c "+L+") ("+L+"-6) = 0 := by omega",
    beta:"have hBetaZero : carry (columnSum q15c "+L+") ("+L+"-6) = 0 := by omega",
    gamma:"have hGammaF : carry (columnSum p14c "+L+") ("+L+"-6) = f13 := by omega",
    growing_high:"ha17High5 heZero",
    growing_delay:"simpa only [show 4+1=5 from rfl, hAIndex4, ha4nine, ha17High5One] using hADelay",
    growing_join:"rw [ha17Columns 5 (by omega), ha17Low5, hADelayZero, Nat.add_zero] at hAEmission",
    d_same_join:"rw [hda 5 (by omega), hdLow5, hDIndex5, Nat.add_zero] at hDEmission",
    d_fifth:"have hdFifth : columnSum d "+W+" 5 = 15 := by omega",
    d_high6:"have hdHigh6 : carry (columnSum d "+W+") ("+W+"-6) = f13 := by omega",
    d_low6:"rw [hdFifth, hdLow5]",
    same_earlier:"(dep_hEarlier 5 (by omega) hLater).2.2.2.1",
    fixed_i:"have hFirstFive : dep_i = 5 := by",
    fixed_v:"have hOldestEighteen : columnSum dep_v dep_V 5 = 18 := by",
    profile_cases:"rcases hCases with h14 | h15 | h16 | h17 | h18",
    v18_projection:"simpa only [hFirstFive] using h18.1"
  };
  for(const [name,snippet] of Object.entries(proofChecks))check("proof."+name,d.proof.includes(snippet));
  for(const row of ["r16c","q15c","p14c"]){
    const pref=row==="r16c"?"hr16":row==="q15c"?"hq15":"hp14";
    check("normalization."+row+".range",d.proof.includes("change columnSum "+row+" "+L+" 5 + carry (columnSum "+row+" "+L+") ("+L+"-6) ≤ 9 at "+pref+"Range"));
    check("normalization."+row+".low6",d.proof.includes("change carry (columnSum "+row+" "+L+") 6 = 0 at "+pref+"Low6"));
    check("normalization."+row+".output",d.proof.includes("change nextColumns (columnSum "+row+" "+L+") "+L+" 5 ="));
  }
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  const required=["canonical_admissible","folded_carry_transition","next_column_no_overflow","carry_bounded","folded_delay_update","folded_emission_overflow","folded_emission_no_overflow"];
  equal("foundation.exact_interface_names",api.foundation_interfaces.map(x=>x.name),required);
  for(const row of api.foundation_interfaces){
    const got=P.declaration(foundation,row.name);
    check("foundation."+row.name+".header",row.full_header===got.header);
    check("foundation."+row.name+".arity",row.explicit_arguments===got.arguments.length);
  }
  check("public_supplier.parent",api.public_suppliers[0].full_header===parent.header&&api.public_suppliers[0].explicit_arguments===18);
  check("public_supplier.departure",api.public_suppliers[1].full_header===dep.header&&api.public_suppliers[1].explicit_arguments===9);
  rawIdentity("parent.source",input.parent.source.content,input.parent.source);
  rawIdentity("parent.audit",input.parent.audit.content,input.parent.audit);
  rawIdentity("parent.types",input.parent.types.content,input.parent.types);
  rawIdentity("parent.api",input.parent.api.content,input.parent.api);
  rawIdentity("departure.actual",input.departure.actual_source,input.departure.actual_identity);
  rawIdentity("departure.generic",input.departure.generic_source,input.departure.generic_identity);
  const pool=input.source_closure_bodies,nodes=closure.nodes,edges=[],nodeMap=Object.fromEntries(nodes.map(x=>[x.module,x]));
  check("closure25",Object.keys(pool).length===25&&nodes.length===25);
  check("closure.root",closure.root===types.module);
  check("closure.source_body",pool[types.module]===source);
  for(const node of nodes){
    const raw=pool[node.module];
    check("closure.body_present."+node.module,typeof raw==="string");
    if(typeof raw!=="string")continue;
    rawIdentity("closure.identity."+node.module,raw,node);
    const imports=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
    equal("closure.imports."+node.module,node.imports,imports);
    for(const m of imports.filter(x=>/^P196(?:\.|Research)/.test(x))){
      check("closure.edge_exists."+node.module+"->"+m,typeof pool[m]==="string");
      edges.push({from:node.module,to:m});
    }
  }
  check("closure37",edges.length===37&&closure.project_edge_count===37);
  equal("closure.edges",edges,closure.edges);
  const order=closure.topological_order;
  check("closure.topological_members",order.length===25&&new Set(order).size===25&&Object.keys(pool).every(x=>order.includes(x)));
  for(const e of edges)check("closure.order."+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  check("closure.f2aad",nodeMap["P196Research82.Source35OriginalRowIdentification"].git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("closure.no_babc",!nodes.some(x=>x.git_blob==="babc3348d95c38e983c948a7913ece850b6a7bda"));
  check("closure.no_full13_context",!nodes.some(x=>/ZeroGapSource35SelectedDonorFifthZero|ZeroGapSource35SelectedEzeroSixthCorrelation/.test(x.module)));
  check("closure.exact_accepted_pair",nodeMap["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"].git_blob==="643057d6a4f06490c09a3438864e093ece3d9320"&&nodeMap["P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"].git_blob==="0fe57aee29e7423938d8b60a2af8adb9fea6de10");
  check("closure.root_supplied_acceptance",input.departure.accepted_by_root==="f0c83143ee5e0a677cefcaf6354b4f535e1fca8d");
  const inv=input.complete_inverse;
  rawIdentity("inverse.whole",JSON.stringify(inv,null,2)+"\n",input.complete_inverse_identity);
  const pairs=[...inv.files,...inv.header_correspondences,...inv.departure_correspondences,...inv.unpublished_history,...inv.metadata_history,...inv.source_repairs];
  check("inverse18_complete_pairs",pairs.length===18);
  let stages=0;
  for(const pair of pairs){
    rawIdentity("inverse."+pair.label+".before",pair.before,pair.before_identity);
    rawIdentity("inverse."+pair.label+".after",pair.after,pair.after_identity);
    let out=pair.before,ok=true;
    for(const step of pair.stages){ok=ok&&out.slice(step.offset,step.offset+step.before.length)===step.before;out=out.slice(0,step.offset)+step.after+out.slice(step.offset+step.before.length);stages++;}
    check("inverse."+pair.label+".forward",ok&&out===pair.after);
    for(const step of [...pair.stages].reverse()){ok=ok&&out.slice(step.offset,step.offset+step.after.length)===step.after;out=out.slice(0,step.offset)+step.before+out.slice(step.offset+step.after.length);}
    check("inverse."+pair.label+".backward",ok&&out===pair.before);
  }
  check("inverse21_stages",stages===21&&inv.counts.stages===21&&inv.counts.positions===21);
  for(const pair of inv.files)check("inverse.selected."+pair.role,pair.before===""&&pair.after===f[pair.role].content);
  check("inverse.parent_header",inv.header_correspondences[0].before===parent.header&&inv.header_correspondences[0].after===d.header);
  check("inverse.audit_header",inv.header_correspondences[1].after===types.imported_example_header);
  check("inverse.departure_result",inv.departure_correspondences[0].before===dep.result&&inv.departure_correspondences[0].after===depExpected);
  check("inverse.constructor",inv.departure_correspondences[1].after===tuple);
  for(const pair of inv.literal_correspondences)check("inverse.literal."+pair.label,pair.before===pair.after);
  check("inverse.helper_literal",inv.literal_correspondences[0].before===helper.body+"\n");
  const history=inv.unpublished_history[0],oldMap=history.correspondence.old_names;
  const oldTuple=oldNames.map(x=>oldMap[x]).join(", ");
  let rebuilt=history.before.split(oldTuple).join(tuple).replace(/columnSum depV depV 5/g,"columnSum dep_v dep_V 5");
  const rev={};for(const key of oldNames)if(key!=="v"&&key!=="V")rev[oldMap[key]]=mp[key];
  rebuilt=rebuilt.replace(/\bdep[A-Za-z0-9_]+\b/g,x=>rev[x]||x);
  check("inverse.unpublished_alpha_exact",rebuilt===history.after&&history.after===inv.source_repairs[0].before);
  check("inverse.alpha_header_literal",P.declaration(history.before,n).header===d.header);
  const commentRepair=inv.source_repairs[0];
  check("inverse.comment_selected_source",commentRepair.after===source&&commentRepair.stages.length===1);
  check("inverse.comment_exact_span",commentRepair.stages[0].before==="(t-18)-1/-2/-3"&&commentRepair.stages[0].after==="(t-18)-1, (t-18)-2, and (t-18)-3");
  check("inverse.comment_all_proof_bytes",P.declaration(commentRepair.before,n).body===d.body);
  check("source.comments_balanced",typeof P.maskComments(source)==="string");
  check("source.comment_only_failure_qualified",input.source_only_corrections.length===1&&input.source_only_corrections[0].native_diagnostic===false);
  const oldApi=JSON.parse(inv.metadata_history[0].before),newApi=JSON.parse(inv.metadata_history[0].after);
  delete oldApi.foundation_interfaces;delete newApi.foundation_interfaces;
  equal("inverse.api_change_only_interface_inventory",oldApi,newApi);
  check("contract.f2aad",contract.selected_definition==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4");
  check("contract.free_guard",contract.caller_premises_added===0&&contract.guard.includes("u17c = 0"));
  check("contract.same_d",contract.parent_preservation.same_d.includes("hSelected huZero"));
  check("contract.time_age_not_premise",contract.room_and_time.before_departure_call.includes("No positive-time premise"));
  check("contract.time_identities",contract.room_and_time.exact_successive_times.join(";")==="(t-18)-1 = t-19;(t-18)-2 = t-20;(t-18)-3 = t-21");
  check("contract.no_T110",contract.boundaries.T110_added===false);
  check("contract.no_global12",contract.boundaries.original12_projection===false);
  check("contract.no_all_four_claim",contract.boundaries.all_four_parent_claim===false);
  check("contract.native_null",contract.native_run===null&&contract.runtime_base===null&&contract.provider_carrier===null);
  for(const [name,value]of Object.entries(input.operations))check("operations."+name,value===false);
  check("mathematical_read10",input.mathematical_read.length===10);
  for(const [name,b]of Object.entries(input.necessary_symbolic_branches).filter(([k])=>k!=="qualification")){
    const f13=name==="f0"?0:1;
    check("symbolic."+name+".X",b.X===1+f13);
    check("symbolic."+name+".actual_bits",b.alpha===0&&b.beta===0&&b.gamma===f13);
    check("symbolic."+name+".three_joins",b.q15c5===2*b.X+b.alpha&&b.p14c5===2*b.q15c5+b.beta&&b.x135===2*b.p14c5+b.gamma);
    check("symbolic."+name+".original_digit",b.x135===8+9*f13);
    check("symbolic."+name+".physical_range",b.p14c5+b.gamma<=9);
    check("symbolic."+name+".growing_emission",b.X===(b.a17c5+1)%10&&b.a17c5===10+f13);
    check("symbolic."+name+".same_d_emission",b.d5%10+(b.d5+b.dh6)%10===b.a17c5&&Math.floor((b.d5+b.dh6)/10)===1&&Math.floor(b.d5/10)===1);
  }
  const failed=results.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",checks:results.length,failed,scope:{new_sources:1,public_endpoints:1,explicit_arguments:18,old_outer_terms:14,new_outer_terms:15,retained_same_d_facts:13,new_physical_facts:15,retained_departure_facts:65,retained_departure_constructor_terms:76,new_departure_facts:2,guarded_constructor_terms:107,source_nodes:25,source_edges:37},inverse:{complete_creations:7,full_pairs:18,stages,positions:stages,literal_pairs:2},native_executed:false,scalar_census:false,results};
}
