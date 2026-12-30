function reviewOriginal13Attachment(x,H){
 const checks=[],ck=(id,value)=>checks.push({id,pass:!!value}),clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""),norm=s=>clean(s).replace(/\s+/g," ").trim();
 for(const m of x.author_members)ck("literal author member "+m.path,JSON.stringify(H.ident(m.body))===JSON.stringify(m.identity));
 const tr=x.inverse.actual_parent_type_transform,cr=x.inverse.creations;
 ck("selected source identity",JSON.stringify(H.ident(x.source))===JSON.stringify(tr.source));
 ck("selected audit identity",JSON.stringify(H.ident(x.audit))===JSON.stringify(tr.audit));
 ck("parent identity",H.ident(x.parent).git_blob===tr.parent_source);
 ck("all creations are additive",cr.every(c=>c.before_exists===false&&c.before_content===null));
 const ownCreations=cr.filter(c=>c.after_identity.git_blob===tr.source.git_blob||c.after_identity.git_blob===tr.audit.git_blob);
 ck("two attachment creations retained",ownCreations.length===2);
 for(const c of ownCreations){ck("creation body literal "+c.path,c.after_content===(c.after_identity.git_blob===tr.source.git_blob?x.source:x.audit));ck("creation body identity "+c.path,JSON.stringify(H.ident(c.after_content))===JSON.stringify(c.after_identity));}
 ck("only one public theorem",JSON.stringify([...clean(x.source).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]))===JSON.stringify(["complete_four_first_hit_unit_two_six_nine"]));
 ck("thirteen input metadata",x.entry.parameter_count===13&&x.entry.ordered_parameters.join(" ")==="t L W d e g ht hcan hfirst hpal hfull hg hov");
 ck("literal original input header",x.old_contract.header.replace(tr.rename.from,tr.rename.to)===x.new_contract.header);
 ck("entire old result literal prefix",x.new_contract.result.startsWith(x.old_contract.result));
 ck("full API source type literal",x.entry.source_type===x.new_contract.type);
 ck("inverse before type literal",x.parent.includes(tr.before_type));
 ck("inverse after type literal",x.source.includes(tr.after_type));
 ck("exact forward type construction",tr.before_type.replace(tr.rename.from,tr.rename.to)+tr.append===tr.after_type);
 ck("exact inverse type recovery",tr.after_type.slice(0,-tr.append.length).replace(tr.rename.to,tr.rename.from)===tr.before_type);
 ck("source header retains canonical actual final row",x.new_contract.header.includes("(hcan : Canonical (orbit 196 t) d L)"));
 ck("source header retains full first-hit premise",x.new_contract.header.includes("(hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))"));
 ck("source header retains original next palindrome",x.new_contract.header.includes("(hpal : Palindrome (orbit 196 (t + 1)))"));
 ck("source header retains full run and actual prior growth",x.new_contract.header.includes("(hfull : FullProfiledRun t L 4 d e)")&&x.new_contract.header.includes("(hg : Canonical (orbit 196 (t - 4)) g W)")&&x.new_contract.header.includes("(hov : carry (columnSum g W) W = 1)"));
 const examples=[...clean(x.audit).matchAll(/^example\b[\s\S]*?(?=^#print\b|(?![\s\S]))/gm)].map(m=>norm(m[0]));
 ck("one complete imported example",examples.length===1&&examples[0]===norm(x.entry.imported_example));
 ck("complete imported example independently reconstructed",examples[0]===norm(x.new_contract.type.replace("theorem "+tr.rename.to,"example")+" := by\n exact "+x.entry.qualified_name+" "+x.entry.ordered_parameters.join(" ")));
 ck("single qualified axiom query",JSON.stringify([...clean(x.audit).matchAll(/^#print axioms ([^\s]+)$/gm)].map(m=>m[1]))===JSON.stringify([x.entry.qualified_name]));
 ck("source axiom query exact",clean(x.source).includes("#print axioms "+tr.rename.to));
 ck("no sorry admit new axiom unsafe",!/\b(?:sorry|admit|axiom|opaque|unsafe|native_decide)\b/.test(clean(x.source)));
 ck("only intended imports",JSON.stringify(x.source.split("\n").filter(l=>l.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.KFourUnitFourFirstHitUnitTwoOneSixFour","import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFive"]));
 ck("original parent application exact",x.source.includes("complete_four_first_hit_unit_two_one_six_four\n      t L W d e g ht hcan hfirst hpal hfull hg hov"));
 ck("old selected candidate opened once",(x.source.match(/obtain ⟨hUnit, a, H, hRetained, hChain⟩ := hPrevious hSelector hE1/g)??[]).length===1);
 ck("internal104 age",x.source.includes("have hClock : 104 ≤ t - 6 := by omega"));
 ck("internal4 age",x.source.includes("have hClock4 : 4 ≤ t - 6 := by omega"));
 ck("internal5 age",x.source.includes("have hClock5 : 5 ≤ t - 6 := by omega"));
 for(const h of x.owners.chain_headers){
  const sha=typeof h.source==="string"?h.source:h.source.git_blob,raw=x.chain_sources[sha];
  ck("chain full source identity "+h.name,H.ident(raw).git_blob===sha);
  ck("chain exact contract "+h.name,raw.includes(h.body));
  ck("chain contract identity "+h.name,JSON.stringify(H.ident(h.body))===JSON.stringify(h.identity));
  ck("SAME outer arguments "+h.name,x.source.includes(h.name+" (t - 6) H a "));
 }
 const applications=[
"supplied_two_twelve_nine_growing_previous (t - 6) H a hClock4 hChain",
"supplied_two_twelve_nine_earlier_previous (t - 6) H a hClock5 hGrowing",
"supplied_two_twelve_nine_mode_split (t - 6) H a hClock hEarlier",
"supplied_two_twelve_nine_fourth_refinement (t - 6) H a hModes",
"supplied_two_twelve_nine_joint_fourth (t - 6) H a hFourth.2",
"supplied_two_twelve_nine_eighteen_incoming (t - 6) H a hJoint.2",
"supplied_two_twelve_nine_index_four (t - 6) H a hEighteen.2",
"supplied_two_twelve_nine_five_reflected_zero (t - 6) H a hIndex.2"];
 for(const app of applications)ck("exact ordered composition "+app.split(" ")[0],x.source.includes(app));
 ck("original five supplier literal",x.parent.includes(x.owners.original13_five_port.body));
 ck("five supplier identity",JSON.stringify(H.ident(x.owners.original13_five_port.body))===JSON.stringify(x.owners.original13_five_port.identity));
 ck("true original five field projection",x.source.includes("rcases hRetained.1.1.2 with\n      ⟨hUW, hLU, hLow, hReturned, hLowerA, hInitialFour, hInitialFive, hSeven⟩"));
 ck("conditional zero field exact",x.source.includes("have hZero := (hReflected.2 hA5).2.2"));
 ck("original one field exact",x.source.includes("exact (hInitialFive hA5).1"));
 ck("zero-one contradiction",x.source.includes("exact Nat.zero_ne_one (hZero.symm.trans hOne)"));
 ck("full initial possibilities retained then split",x.source.includes("rcases hRetained.2.2 with h4 | h5 | h6 | h9"));
 ck("original fourth map retained",x.source.includes("rcases hRetained.1.1.1 with\n      ⟨ha, hStepA, hDigitsA, hHU, hRoomA, hNGA, hPortsA, hFourthA⟩"));
 ck("full row join is called",x.source.includes("hSixNine hBA4 hIncomingScalar hRetained.2.1"));
 ck("same selected candidate returned",x.source.includes("exact ⟨hUnit, a, H, hRetained, hChain, hIndex.2,\n      hNotFour, hNotFive, hSixNine, hRows.1, hRows.2.1, hRows.2.2⟩"));
 ck("complete original tuple returned",x.source.includes("exact ⟨hF, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,\n    hIncoming, hThird, hExcluded, hUnitTwo, hDownstream, hZeroPrefix, hCorrelated,\n    hPrevious, hNew⟩"));
 ck("declared field preserved in both theorem and local proof",(x.source.split(x.premise.original13_integration.exact_new_field).length-1)===2);
 ck("five source scope remains conditional",x.bridge_five.includes("(columnSum a H 3 = 5 →\n        1 ≤ columnSum a H 4 ∧ columnSum a H 4 ≤ 6 ∧\n          backCarry (columnSum a H) H 4 = 0)"));
 ck("reverse row helper full same scalar inputs",x.raw_five.includes("(a3 ba4 b3 bb4 g3 e3 : Nat)")&&x.raw_five.includes("b3 ≠ 12 ∧ e3 ≠ 14"));
 return{classification:"INDEPENDENT_ATTACHMENT_TEXT_API_SCOPE_CHECKS_NOT_COMPILATION",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}