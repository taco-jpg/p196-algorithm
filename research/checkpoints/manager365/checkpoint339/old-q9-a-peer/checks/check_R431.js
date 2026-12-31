function check431(I,pins) {
 const helpers=JSON.parse(I.HELPERS),H=Function(helpers.H)(),E=Function(helpers.E+";return {apiDecl,binderArgs};")(),R=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")(),X=Function(helpers.X+";return assertionBlocks;")();
 const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=x=>R.maskLeanPreservingLength(x).replace(/\s+/g," ").trim();
 const ok=(id,pass,detail)=>rows.push({id,pass:!!pass,...(!pass?{detail}:{} )}),eq=(id,a,b)=>ok(id,same(a,b),{actual:a,expected:b});
 const api=JSON.parse(I.API),cs=JSON.parse(I.CONTRACTS),supply=JSON.parse(I.SUPPLY),inv=JSON.parse(I.INVERSE),deps=JSON.parse(I.DEPENDENCIES),bySha={};
 for(const[k,id]of Object.entries(pins)){eq("input."+k,H.ident(I[k]),id);bySha[id.git_blob]=I[k];}
 const own=cs.own.map(x=>E.apiDecl(I.SOURCE,x.name,pins.SOURCE.git_blob)),pubOwn=own.filter(x=>!x.header.startsWith("private "));
 eq("source.all-count",own.length,20);eq("source.public-count",pubOwn.length,10);
 eq("source.imports",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineRIncomingGate"]);
 eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("source.namespace",I.SOURCE.match(/^namespace (.+)$/m)[1],"Direct196Nongrowth.TwoEntryTenNineAIncomingGate");
 const masked=R.maskLeanPreservingLength(I.SOURCE);
 ok("source.no-holes-new-axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(masked));
 ok("source.no-unavailable-or-enumerating-tactic",!/\b(?:by_contra|native_decide|Nat\.find|interval_cases|fin_cases|decide)\b/.test(masked));
 eq("source.queries",I.SOURCE.match(/^#print axioms .+$/gm).map(x=>x.slice(14)),pubOwn.map(x=>x.name));
 for(let i=0;i<own.length;i++){
  const d=own[i],record=api.all_source_declarations[i],independent=cs.own[i];
  for(const field of ["name","qualified","kind","header","binders","args","arity","type","body","declaration"]){
   eq("decl."+d.name+"."+field,d[field],record[field]);
   eq("complete."+d.name+"."+field,d[field],independent[field]);
  }
  eq("decl."+d.name+".private",d.header.startsWith("private "),record.private);
 }
 function audit(text){
  const bs=X(text),qs=[...text.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
  eq("paired-audit."+H.ident(text).git_blob,bs.length,qs.length);
  return bs.map((b,i)=>{let t=b.slice(7).trim(),n=R.topBoundary(t,"colon");const binders=t.slice(0,n).trim();t=t.slice(n+1).trim();n=R.topBoundary(t,"assign");
   const off=text.indexOf(b),opens=[...text.slice(0,off).matchAll(/^open (.+)$/gm)].flatMap(x=>x[1].split(/\s+/));
   return{block:b,query:qs[i],binders,args:E.binderArgs(binders),type:t.slice(0,n).trim(),proof:t.slice(n+2).trim(),opens};
  });
 }
 const pub=audit(I.PUBLIC),full=audit(I.FULL),parent=audit(I.PARENT_FULL),count=a=>({queries:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(x=>/\brfl\b|\bconstructor\b/.test(x.proof)).length});
 eq("audit.public-count",count(pub),{queries:10,arguments:120,bodies:8});eq("audit.parent-count",count(parent),{queries:317,arguments:2685,bodies:177});eq("audit.full-count",count(full),{queries:327,arguments:2805,bodies:185});
 eq("audit.api-counts",api.counts,{public:count(pub),full:count(full),parent:count(parent)});
 eq("audit.query-uniqueness",new Set(full.map(x=>x.query)).size,327);
 for(let i=0;i<317;i++)for(const f of ["block","query","binders","args","type","proof"])eq("inherited."+i+"."+f,full[i][f],parent[i][f]);
 for(let i=0;i<10;i++){
  const d=pubOwn[i],record=api.public[i],b=pub[i],tail=full[317+i],isDef=d.kind==="def";
  eq("public-api."+d.name+".name",record.name,d.qualified);
  for(const f of ["kind","header","binders","args","arity","type","body"])eq("public-api."+d.name+"."+f,record[f],d[f]);
  eq("public-api."+d.name+".declaration",record.source_declaration,d.declaration);
  eq("public-audit."+d.name+".query",b.query,d.qualified);
  eq("public-audit."+d.name+".binders",b.binders,d.binders);eq("public-audit."+d.name+".args",b.args,d.args);
  eq("public-audit."+d.name+".type",b.type,isDef?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type);
  eq("public-audit."+d.name+".proof",b.proof,isDef?"by\n  exact Iff.rfl":"by\n  exact "+d.qualified+" "+d.args.join(" "));
  ok("public-audit."+d.name+".namespace",b.opens.includes(d.namespace));
  for(const f of ["block","query","binders","args","type","proof"])eq("full-tail."+d.name+"."+f,tail[f],b[f]);
 }
 for(const d of cs.used){
  const body=I[d.role],actual=E.apiDecl(body,d.name,pins[d.role].git_blob);
  eq("used."+d.qualified+".owner",H.ident(body),d.source);
  for(const f of ["qualified","header","binders","args","arity","type","body","declaration"])eq("used."+d.qualified+"."+f,actual[f],d[f]);
 }
 for(const d of api.exact_owner_spans){
  const body=bySha[d.source.git_blob],bare=d.name.split(".").at(-1),actual=E.apiDecl(body,bare,d.source.git_blob);
  eq("author-owner."+d.name+".literal",body.slice(d.offset_utf16,d.offset_utf16+d.declaration.length),d.declaration);
  for(const f of ["header","binders","args","type","body","declaration"])eq("author-owner."+d.name+"."+f,actual[f],d[f]);
 }
 const cp=cs.primitive_carry;eq("carry.owner",cp.owner,pins.FOUNDATION);
 eq("carry.literal",I.FOUNDATION.slice(cp.offset_utf16,cp.offset_utf16+cp.declaration.length),cp.declaration);
 ok("carry.zero-and-step",cp.declaration.includes("| 0 => 0")&&cp.declaration.includes("| i + 1 => (q i + carry q i) / 10"));
 for(const d of api.used_imported_contracts){
  const b=parent.find(x=>x.query===d.query);ok("imported."+d.query+".found",!!b);
  if(b){for(const f of ["binders","args","type"])eq("imported."+d.query+"."+f,b[f],d[f]);eq("imported."+d.query+".proof",b.proof.replace(/^by\s*/,""),d.proof);eq("imported."+d.query+".whole",b.block,d.full_assertion);}
 }
 const d=n=>own.find(x=>x.name===n),p=n=>E.apiDecl(I.PARENT_SOURCE,n,pins.PARENT_SOURCE.git_blob),system=E.apiDecl(I.ENTRY,"EightEntrySystem"),carry=E.apiDecl(I.CARRY,"EightSeventeenCarryData"),older=E.apiDecl(I.OLDER,"EightSeventeenOlderData");
 eq("parent.original-binders",d("seventeen_fifteen_nine_a_gate").binders,p("seventeen_fifteen_nine_r_gate").binders);
 eq("parent.original-arguments",d("seventeen_fifteen_nine_a_gate").args,p("seventeen_fifteen_nine_r_gate").args);
 eq("parent.raw17",d("seventeen_fifteen_nine_a_gate").arity,17);
 ok("parent.whole-result-first",d("seventeen_fifteen_nine_a_gate").type.startsWith("("+p("seventeen_fifteen_nine_r_gate").type+") ∧"));
 eq("parent.single-call",(d("seventeen_fifteen_nine_a_gate").body.match(/seventeen_fifteen_nine_r_gate/g)||[]).length,1);
 ok("parent.same-system",d("seventeen_fifteen_nine_a_gate").body.includes("have system := old.1.1.1"));
 ok("parent.actual-system-extraction",d("seventeen_fifteen_nine_a_gate").body.includes("_large, width, _ctx, aa, _ar, _au, _av, endA, _endR, _endU, _endV,\n      mapA, _mapR, _mapU, _mapV, _ports"));
 for(const[record,expected]of supply.same_record_extraction.map((x,i)=>[x,[older,carry,system][i]]))eq("supply.projection."+record.projection,record.body,expected.body);
 ok("system.width-and-map",system.body.includes("W = L + 1")&&system.body.includes("(∀ i, i < W → nextColumns a L i = r i)"));
 ok("system.admissible-and-end",system.body.includes("Admissible L a")&&system.body.includes("carry a L = 1"));
 eq("historical.System-contract",E.apiDecl(I.HISTORICAL_ENTRY,"EightEntrySystem").declaration,system.declaration);
 for(const name of ["actual_growing_eq","GCell","actual_growing_cell"]){
  const real=E.apiDecl(I.ENTRY,name),selected=d(name),span=inv.donor_spans.find(x=>x.name===name);
  eq("donor."+name+".selected",real.declaration,selected.declaration);eq("donor."+name+".inverse-before",real.declaration,span.donor_declaration);eq("donor."+name+".inverse-after",selected.declaration,span.selected_declaration);
 }
 const expectedWindow="x ≤ 18 ∧ y ≤ 18 ∧ z ≤ 18 ∧ d ≤ 1 ∧ l ≤ 1 ∧ outer ≤ 1 ∧ out ≤ 1 ∧ back ≤ 1 ∧ inner ≤ 1 ∧ nextOut ≤ 1 ∧ nextInner ≤ 1 ∧ l = (x + d) / 10 ∧ outer = (x + back) / 10 ∧ out = (y + l) / 10 ∧ back = (y + inner) / 10 ∧ nextOut = (z + out) / 10 ∧ inner = (z + nextInner) / 10 ∧ rs + 10 * (out + outer) = y + x + l + back ∧ rn + 10 * (nextOut + back) = z + y + out + inner";
 eq("window.complete-equations",norm(d("GrowingAWindow").body),expectedWindow);
 const actual=d("actual_a_window").body;
 for(const literal of ["folded_carry_transition a L (s - 1)","s - 1 + 1 = s","L - 1 - (s - 1) = L - s","s + 1 - 1 = s","s + 1 + 1 = s + 2","actual_growing_cell L a s","actual_growing_cell L a (s + 1)","mapA s","mapA (s + 1)"])ok("actual."+literal,actual.includes(literal));
 const generic=d("refine_supplied_nine_a_gate").body;
 ok("room.supplied-same-exit",generic.includes("old count countPositive bounded walk nine"));
 ok("room.next-interior-before-map",generic.indexOf("have nextRoom : i + 2 * count + 1 < L")<generic.indexOf("nine_r_actual_a_window"));
 ok("room.center-retained",p("SeventeenFifteenNineRData").body.includes("(((3 + k ≤ W / 2 ∧"));
 ok("room.center-projection",d("seventeen_fifteen_nine_a_gate").body.includes("have center : 3 + k ≤ W / 2 := supplied.1.1.1.1"));
 ok("quantifier.same-positive-count",d("NineZeroARestriction").body.startsWith("∀ count, 0 < count → i + 2 * count ≤ j →"));
 ok("quantifier.complete-walk",d("NineZeroARestriction").body.includes("TenPhaseWalk W P q h p g u v i count"));
 ok("quantifier.same-j-next",d("NineZeroARestriction").body.includes("j = i + 2 * count + 1"));
 ok("data.old-R-first",d("NineZeroAIncomingData").body.startsWith("NineZeroRIncomingData W P r u v q h p g s ∧"));
 ok("data.actual-window-first",d("NineZeroAIncomingData").body.includes("ActualAGrowingWindow L W a r s ∧"));
 for(const name of ["OneZeroAProfile","TenNineAProfile","ZeroTenAProfile"])ok("data."+name,d("NineZeroAIncomingData").body.includes(name));
 ok("proof.old-and-window-kept",d("nine_r_actual_a_window").body.includes("refine ⟨old, actual, ?_⟩"));
 ok("proof.all-three-branches",d("nine_r_actual_a_window").body.includes("rcases old.2 with first | second | third"));
 eq("supply.original-binders",supply.original17.binders,d("seventeen_fifteen_nine_a_gate").binders);
 eq("supply.parent-first-type",supply.original17.retained_parent.new_first_conjunct,p("seventeen_fifteen_nine_r_gate").type);
 eq("supply.actual-variable-keys",Object.keys(supply.actual_window),["x","y","z","d","l","outer","out","back","inner","nextOut","nextInner","rs","rn"]);
 const expectedMap={x:"a (s-1)",y:"a s",z:"a (s+1)",d:"carry a (s-1)",l:"carry a s",outer:"carry a (L-(s-1))",out:"carry a (s+1)",back:"carry a (L-s)",inner:"carry a (L-(s+1))",nextOut:"carry a (s+2)",nextInner:"carry a (L-(s+2))",rs:"r s",rn:"r (s+1)"};
 eq("supply.actual-variable-map",supply.actual_window,expectedMap);
 for(const[k,v]of Object.entries({no_new_actual_wrapper:true,no_occurrence_claim:true,no_native:true}))eq("supply."+k,supply[k],v);
 eq("inverse.source-before",inv.source_creation.before,"");eq("inverse.source-after",inv.source_creation.after,I.SOURCE);
 eq("inverse.public-before",inv.public_creation.before,"");eq("inverse.public-after",inv.public_creation.after,I.PUBLIC);
 const [pre,suf]=inv.full_audit.spans;eq("inverse.full-forward",pre.after+I.PARENT_FULL+suf.after,I.FULL);eq("inverse.full-reverse",I.FULL.slice(pre.after.length,-suf.after.length),I.PARENT_FULL);
 eq("inverse.full-before",inv.full_audit.before_identity,pins.PARENT_FULL);eq("inverse.full-after",inv.full_audit.after_identity,pins.FULL);
 const ac=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 eq("custody.author-records",ac.records.length,18);
 for(const r of ac.records)eq("custody.member."+r.path,H.ident(r.body),r.identity);
 eq("custody.complete-source",ac.selected.source,pins.SOURCE);eq("custody.complete-public",ac.selected.public_audit,pins.PUBLIC);eq("custody.complete-full",ac.selected.full_audit,pins.FULL);
 const ar=JSON.parse(I.AUTHOR_REPRODUCED);eq("author.report-byte-exact",I.AUTHOR_REPRODUCED,I.AUTHOR_REPORT);eq("author.reproduction-count",ar.total,2558);eq("author.reproduction-passed",ar.passed,2558);eq("author.reproduction-failed",ar.failed,[]);

 eq("receipt.complete",receipt.complete,pins.AUTHOR_COMPLETE);
 eq("receipt.count",receipt.member_count,18);
 eq("receipt.selected",receipt.selected,ac.selected);
 eq("receipt.api",receipt.api,pins.API);eq("receipt.inverse",receipt.inverse,pins.INVERSE);eq("receipt.supply",receipt.supply,pins.SUPPLY);
 for(const rec of ac.records){const rr=receipt.members.find(x=>x.path===rec.path);ok("receipt.member."+rec.path,!!rr&&same(rr.identity,rec.identity)&&rr.rehash_matches&&rr.created&&rr.whole_readback);}
 const authorDecision=JSON.parse(I.AUTHOR_DECISION);
 eq("remaining.scope-is-proposed-work",ac.scope,authorDecision.remaining);
 ok("remaining.all-R-profiles-unexcluded",authorDecision.endpoint.all_three_R_profiles_unexcluded===true&&receipt.no_excluded_R_profile===true);
 eq("remaining.parent-peer-gap-preserved",deps.parent_review_locator,"The parent R-gate source review is acknowledged by the assigning Root. Its exact independent peer locator is not recovered in this author packet; no newly verified peer identity is invented.");
 const sourceHash=H.ident(I.SOURCE);eq("receipt.unchanged-source",receipt.selected.source,sourceHash);

 const fail=rows.filter(x=>!x.pass);return {schema:"P196.R431.IndependentCheckReport.v1",status:fail.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:rows.length,passed:rows.length-fail.length,failed:fail.length,failures:fail,results:rows,mathematical_topics:39,execution:{javascript_data:1,lean_parser:0,elaboration:0,kernel:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return check431;
