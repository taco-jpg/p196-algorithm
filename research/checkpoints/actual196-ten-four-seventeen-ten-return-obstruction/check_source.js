
function checkSource(I,H){
 const checks=[],add=(name,pass)=>{checks.push({name,pass:!!pass});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ns="P196.Actual196NongrowthAdjacency.TenFourSeventeenTenReturnObstruction";
 const names=["incoming_one_five_eleven_fourth_le_seventeen","actual196_one_five_eleven_fourth_le_seventeen","actual196_ten_four_seventeen_ten_impossible"];
 const orders=[["p","L","ha","_hL","h0","h1","h2"],["k","W","d","hcanon","hW","h0","h1","h2"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]];
 const rawBytes=[198,212,220],S=I.source,A=I.audit,P=I.api,D=I.dependencies;
 add("source.pin",["bytes","sha256","git_blob"].every(k=>H(S)[k]===P.source[k]));
 add("audit.pin",["bytes","sha256","git_blob"].every(k=>H(A)[k]===P.audit[k]));
 add("source.no.holes.or.extra.axioms",!/\b(sorry|admit)\b|^\s*(axiom|opaque|unsafe)\s/m.test(S));
 add("audit.no.holes.or.extra.axioms",!/\b(sorry|admit)\b|^\s*(axiom|opaque|unsafe)\s/m.test(A));
 add("module.exact",P.module===ns&&S.includes("namespace "+ns+"\n")&&S.includes("end "+ns+"\n"));
 add("schema.standard",P.schema==="p196-full-source-api-bindings-v1");
 add("native.pending",P.native_acceptance===false&&P.source_status==="SOURCE_ONLY_UNCOMPILED");
 add("imports.accepted.only",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 add("three.public.endpoints",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
 add("twentyseven.declarations",[...S.matchAll(/^(?:private )?(?:theorem|def) /gm)].length===27);
 add("twentyfour.private.declarations",[...S.matchAll(/^private (?:theorem|def) /gm)].length===24);
 add("three.audit.examples",[...A.matchAll(/^example/gm)].length===3);
 add("numeric.complete.counts",P.full_type_count===3&&P.full_endpoint_count===3&&P.explicit_imported_types===3);
 for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])add(key+".exact.keys",eq(Object.keys(P[key]),names.map(n=>ns+"."+n)));
 for(let i=0;i<names.length;i++){
  const n=names[i],full=ns+"."+n,start=S.indexOf("theorem "+n),raw=S.slice(start+("theorem "+n).length,S.indexOf(":= by",start));
  add(n+".raw.bytes",H(raw).bytes===rawBytes[i]);
  add(n+".public.raw",raw===P.raw_public_types[full]);
  add(n+".expanded.raw",raw===P.raw_expanded_types[full]);
  add(n+".public.full",raw.trim()===P.full_public_types[full]);
  add(n+".expanded.full",raw.trim()===P.full_expanded_types[full]);
  add(n+".actual.binders",eq([...raw.matchAll(/\(([\w\s]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),orders[i]));
  add(n+".order",eq(P.argument_order[full],orders[i])&&P.explicit_argument_counts[full]===orders[i].length);
  add(n+".full.audit",A.includes("example"+raw+":= by\n  exact "+full+" "+orders[i].join(" ")+"\n"));
  add(n+".source.print",S.split("#print axioms "+full+"\n").length-1===1);
  add(n+".audit.print",A.split("#print axioms "+full+"\n").length-1===1);
 }
 add("seventeen.literal.donors",Object.keys(I.donors).length===17&&D.literal_helper_count===17);
 for(const [name,v] of Object.entries(I.donors)){
  const b=D.literal_helpers.find(x=>x.name===name);
  add("literal."+name,S.includes(v.text.trimEnd()+"\n")&&b?.origin===v.source&&eq(H(v.text.trimEnd()),b?.pin)&&b.imported===false&&b.new_mathematical_credit===false);
 }
 add("four.single.actual.predecessor.calls",S.split("actual_predecessor k W d hk hcanon hW").length-1===4);
 add("three.exact.width.joins",S.split("simpa only [nextWidth,if_pos hng] using hnext").length-1===3);
 add("three.width.substitutions",S.split("\n  subst L\n").length-1===3);
 add("bound.current.actual.row",S.includes("(k-1) W p hcanP hW hp0 hp1 hp2\n  omega"));
 add("same.actual.chain.links",S.includes("exact actual196_two_eleven_three_seventeen_impossible\n    (k-1) W p hcanP hW hp0 hp1 hp2 hp3")&&S.includes("exact actual196_five_two_eight_fifteen_impossible\n    (k-1) W p hcanP hW hp0 hp1 hp2 hp3"));
 add("new.profiles.exact",["carry p L = 0 ∧ p 0 = 5 ∧ p 1 = 2 ∧ p 2 = 8 ∧ p 3 = 15","carry p L = 0 ∧ p 0 = 2 ∧ p 1 = 11 ∧ p 2 = 3 ∧ p 3 = 17","carry p L = 0 ∧ p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 11 ∧ p 3 = 18"].every(x=>S.includes(x)));
 add("no.graph.census",D.new_graph_census===false&&!/\bnative_decide\b/.test(S));
 return {schema:"p196-source-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,lean_execution:false,original196_status:"UNDECIDED"};
}
