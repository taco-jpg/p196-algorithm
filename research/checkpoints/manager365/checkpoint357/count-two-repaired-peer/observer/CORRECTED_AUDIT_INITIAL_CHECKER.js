return function(B,M){
"use strict";
const H=Function(B["58836c0d968a29d2422532fc3d87d75da94588c2"])(),Z=JSON.parse(B["1ec2fae739b73decb109f9881a90dce657ecb645"]),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B["ee957a31dab15c6531688033c4309525b19ccf26"])();
const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:a,expected:b})});},ok=(id,pass)=>checks.push({id,pass:!!pass});
const S=pin=>{if(typeof B[pin]!=="string")throw Error("Missing exact input "+pin);return B[pin];},J=pin=>JSON.parse(S(pin));
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>typeof s==="string"?s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd():s;
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;if(s[n]===")")d--;if(d===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function fields(s){s=outer(s);let depth=0,start=0,out=[];for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))depth++;else if(")]}⟩".includes(s[n]))depth--;else if(s[n]==="∧"&&depth===0){out.push(s.slice(start,n).trim());start=n+1;}}out.push(s.slice(start).trim());return out;}
const has=(id,s,p)=>ok(id,norm(s).includes(norm(p)));
function ordered(id,s,parts){let at=-1;for(let n=0;n<parts.length;n++){const next=s.indexOf(parts[n],at+1);ok(id+"."+n,next>at);at=next;}}
function literalChange(id,body,before,after){const at=body.indexOf(before);ok(id+".present",at>=0);eq(id+".unique",body.indexOf(before,at+1),-1);if(at<0)return body;const out=body.slice(0,at)+after+body.slice(at+before.length);eq(id+".reverse",out.slice(0,at)+before+out.slice(at+after.length),body);return out;}
for(const x of M.inputs){const actual=H.ident(S(x.identity.git_blob));for(const k of["bytes","sha256","git_blob"])eq("input."+x.role+"."+x.identity.git_blob+"."+k,actual[k],x.identity[k]);}
eq("inputs.unique",new Set(M.inputs.map(x=>x.identity.git_blob)).size,M.inputs.length);


const SOURCE="c728086b4d78034e81956d5b961bc714833aa6cd",A=J("87a68a58e0e993fd09985fb723a178f869bf4b47"),V=J("1e7f88149d6267b4d7ba0953c305a3c1c25fb80d"),G=J("a545958d1535c30b45e116433fd4302ed86e977f"),SUP=J("cc6aa6649af10801e039d84b9ee2b1294b59ea1c");
const ROOT=Function(S("7b7f9e41d49ca38178671ffe932442f2ed7db15c"))().P;
const all=[...A.declarations,...A.used_contracts],own=Object.fromEntries(A.declarations.map(d=>[d.name,d])),unique=new Set(all.map(d=>d.owner+"|"+d.qualified));
eq("source.selected",A.selected,H.ident(S(SOURCE)));eq("contracts.total",all.length,193);eq("contracts.own",A.declarations.length,4);eq("contracts.imported",A.used_contracts.length,189);eq("contracts.unique",unique.size,193);eq("contracts.owners",new Set(all.map(d=>d.owner)).size,53);
for(let n=0;n<all.length;n++){const d=all[n],got=E.apiDecl(S(d.owner),d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const key of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("contract."+n+"."+key,got[key],d[key]);eq("contract."+n+".literal_span",S(d.owner).slice(d.offset,d.offset+d.declaration.length),d.declaration);}
const rootAPI=J("320d94d066ab7e0c0389f3b6ca11bd80f0a76f99"),genericAPI=J("ce156700d5e977789e348d4f228abb6dac3306c2");
const old=rootAPI.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_two"),generic=genericAPI.own_declarations.find(d=>d.name==="earlier_q_one_previous_ports");
eq("parent.literal_whole_contract",A.original17_parent,old);eq("generic.literal_whole_contract",A.generic_public,generic);
const ep=own.seventeen_high_eighteen_kappa_zero_count_two_predecessor,sup=own.supplied_count_two_predecessor,pred=own.KappaZeroCountTwoPredecessorAt,data=own.SeventeenHighEighteenKappaZeroCountTwoPredecessorData;
eq("endpoint.original17.binders",ep.binders,old.binders);eq("endpoint.original17.args",ep.args,old.args);eq("endpoint.original17.arity",ep.arity,17);eq("endpoint.full_parent_first.literal",ep.type,"("+old.type+") ∧\n    SeventeenHighEighteenKappaZeroCountTwoPredecessorData L W P a r u v q h p g b");
eq("source.imports",[...S(SOURCE).matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoEntry","P196.Direct196Nongrowth.TwoEntryEarlierQOnePredecessor"]);
eq("source.direct_owner_pins",A.direct_imports,["94390417ecc1b8eaf782924e61a9d34c0afe3bbf","842c0241085c30703461807b0350bdc57cdfc0d2"]);
for(const[p,namespace]of[["94390417ecc1b8eaf782924e61a9d34c0afe3bbf","Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoEntry"],["842c0241085c30703461807b0350bdc57cdfc0d2","Direct196Nongrowth.TwoEntryEarlierQOnePredecessor"]])has("direct_owner."+p,S(p),"namespace "+namespace);
eq("source.options",[...S(SOURCE).matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
eq("source.declaration_inventory",[...R.maskLeanPreservingLength(S(SOURCE)).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]),A.declarations.map(d=>d.name));
ok("source.no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|interval_cases|fin_cases|decide)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(S(SOURCE))));
eq("source.no_new_physical_proof",A.declarations.filter(d=>d.header.startsWith("private ")).map(d=>d.name),["supplied_count_two_predecessor"]);
eq("inverse.empty_preimage",V.preimage,H.ident(""));eq("inverse.selected",V.postimage,H.ident(S(SOURCE)));eq("inverse.forward",V.forward,{offset_utf16:0,delete:"",text:S(SOURCE)});eq("inverse.reverse",V.inverse,{offset_utf16:0,delete:S(SOURCE),text:""});eq("inverse.parents_unchanged",V.parents_unchanged,A.direct_imports);


const pub=P.blocks(S("0eed86515cf1e7c4cf0f7cd23f0852f441f3aa5e")),root=P.blocks(S("7cb0c958934c6979df1ddd2f0c01f82a313c5872")),gen=P.blocks(S("e6fd9c3c40a8a27f80502e33943c984bf59e51c5"));
const U=G.full_union,mapping=U.mapping,delta=mapping.filter(x=>x.disposition==="LITERAL_ADDITIONAL_ASSERTION"),shared=mapping.filter(x=>x.disposition==="LITERAL_STATEMENT_ALREADY_IN_ROOT_PARENT");
const expected=[...root,...delta.map(x=>gen[x.generic_index]),...pub],raw=ROOT.assertionBlocks(S("fe7020833bc79faf44ad4901735b695bc61b720f")),fmap=new Map(expected.map(b=>[b.query,b]));
function counts(bs){return{assertions:bs.length,arguments:bs.reduce((n,b)=>n+b.args.length,0),complete_bodies:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length,terminal_rfl:bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length,recursive:bs.filter(b=>/^funext\b/.test(b.proof)).length,constructor:bs.filter(b=>/^constructor\b/.test(b.proof)).length};}
eq("audit.public.counts",counts(pub),{assertions:3,arguments:41,complete_bodies:2,terminal_rfl:2,recursive:0,constructor:0});
eq("audit.root.counts",counts(root),{assertions:539,arguments:5667,complete_bodies:315,terminal_rfl:309,recursive:5,constructor:1});
eq("audit.generic.counts",counts(gen),{assertions:463,arguments:4700,complete_bodies:266,terminal_rfl:260,recursive:5,constructor:1});
eq("audit.full.counts",counts(expected),{assertions:606,arguments:6656,complete_bodies:354,terminal_rfl:348,recursive:5,constructor:1});
eq("audit.full.raw_count",raw.length,606);eq("audit.full.unique_assertion_queries",fmap.size,606);
for(let n=0;n<raw.length;n++)eq("audit.full.literal_order."+n,raw[n].trimEnd(),expected[n].block.trimEnd());
eq("audit.mapping.size",mapping.length,463);eq("audit.mapping.indices",mapping.map(x=>x.generic_index),gen.map((_,n)=>n));eq("audit.mapping.shared",shared.length,399);eq("audit.mapping.delta",delta.length,64);
for(const m of mapping){const b=gen[m.generic_index];if(m.disposition==="LITERAL_STATEMENT_ALREADY_IN_ROOT_PARENT"){eq("audit.shared.normalized_id."+m.generic_index,H.ident(norm(b.block)),m.normalized_identity);eq("audit.shared.literal_signature."+m.generic_index,norm(root[m.parent_index].block),norm(b.block));eq("audit.shared.query."+m.generic_index,root[m.parent_index].query,b.query);}
else{eq("audit.delta.raw_id."+m.generic_index,H.ident(b.block),m.identity);eq("audit.delta.order."+m.generic_index,delta[m.delta_index].generic_index,m.generic_index);}}
eq("audit.union.context_count",U.contexts.length,64);eq("audit.union.context_indices",U.contexts.map(c=>c.generic_index),delta.map(d=>d.generic_index));for(let n=0;n<U.contexts.length;n++)eq("audit.union.empty_namespace."+n,U.contexts[n].namespace_stack,[]);
const fullText=S("fe7020833bc79faf44ad4901735b695bc61b720f"),queries=[...fullText.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
eq("audit.full.query_requests",queries.length,1005);eq("audit.full.query_distinct",new Set(queries).size,606);eq("audit.full.query_sequence",queries,[...root.map(b=>b.query),...gen.map(b=>b.query),...pub.map(b=>b.query)]);
eq("audit.full.query_coverage",[...new Set(queries)].sort(),[...fmap.keys()].sort());
eq("audit.full.root_exact",fullText.includes(S("7cb0c958934c6979df1ddd2f0c01f82a313c5872")),true);
eq("audit.full.reconstruction",U.full_prefix+S("7cb0c958934c6979df1ddd2f0c01f82a313c5872")+U.full_suffix,fullText);
eq("audit.public.reconstruction",G.public_prefix+A.declarations.filter(d=>!d.header.startsWith("private ")).map((d,n)=>ROOT.publicExample(d)+(G.public_separators[n]??"")).join("")+G.public_suffix,S("0eed86515cf1e7c4cf0f7cd23f0852f441f3aa5e"));
ok("audit.carry_owner",!/\bFoldedDecimal\.carry\b/.test(fullText));
function audit(d,b,id){ok(id+".present",!!b);if(!b)return;eq(id+".args",b.args,d.args);eq(id+".binders",norm(b.binders),norm(d.binders));ok(id+".owner_open",b.opens.includes(d.namespace));
if(d.qualified==="DecimalDigits.carry"){eq(id+".type",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(id+".proof",norm(b.proof),"funext n cases n <;> rfl");}
else if(d.kind==="theorem"){eq(id+".type",outer(b.type),outer(d.type));eq(id+".proof",norm(b.proof).replace(/^exact @/,"exact "),norm("exact "+d.qualified+" "+d.args.join(" ")));}
else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(id+".operator",at>=0);eq(id+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(id+".complete_body",outer(b.type.slice(at+op.length)),outer(d.body));eq(id+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}}
for(let n=0;n<A.used_contracts.length;n++){const d=A.used_contracts[n];if(!d.header.startsWith("private "))audit(d,fmap.get(d.qualified),"audit.imported."+n);}
const publicOwn=A.declarations.filter(d=>!d.header.startsWith("private "));
for(let n=0;n<publicOwn.length;n++){audit(publicOwn[n],pub[n],"audit.public."+n);const off=fullText.indexOf(raw[raw.length-3+n]);ok("audit.public.actual_own_namespace."+n,fullText.slice(0,off).includes("open "+publicOwn[n].namespace));}


const named=n=>{const d=all.find(d=>d.name===n);if(!d)throw Error("Missing exact contract "+n);return d;};
const older=named("EightSeventeenOlderData"),carryData=named("EightSeventeenCarryData"),incoming=named("HighEighteenZeroIncomingAt"),zero=named("HighEighteenAncestralZeroInletAt"),cut=named("HighEighteenAncestralCutAt"),window=named("ActualAGrowingWindow"),entry=named("KappaZeroCountTwoEntryAt"),actual=named("EarlierQOneActualPorts"),oldData=named("SeventeenHighEighteenKappaZeroCountTwoData");
eq("projection.old.1",fields(older.body)[0],"(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b)");
eq("projection.old.1.1",fields(fields(older.body)[0])[0],"EightSeventeenCarryData L W P a r u v q h p g b");
eq("projection.old.1.1.1",fields(carryData.body)[0],"EightEntrySystem L W P a r u v q h p g");
eq("projection.incoming.1",fields(incoming.body)[0],"HighEighteenAncestralZeroInletAt L W P a r u v q h p g s");
eq("projection.incoming.1.1",fields(zero.body)[0],"HighEighteenAncestralCutAt L W P a r u v q h p g s");
eq("projection.incoming.1.1.2.2.1",fields(cut.body)[2],"ActualAGrowingWindow L W a r s");
eq("projection.lastA.2.1",fields(window.body)[1],"s + 1 < L");
eq("entry.fields",fields(entry.body).length,6);eq("actual.fields",fields(actual.body).length,13);
eq("entry.middle.flat",fields(fields(entry.body)[3])[0],"FlatNineAt P h p g (s - 5)");
eq("entry.middle.q8",fields(fields(entry.body)[3])[1],"q (s - 5) = 8");
const far=fields(fields(entry.body)[4]),farA=fields(fields(entry.body)[5]);
eq("entry.far.fields",far.length,12);eq("entry.far.q1",far[0],"q (s - 6) = 1");
eq("entry.far.A",farA,["a (s - 7) = 1 + 9 * carry a (s - 6)","carry a (L - (s - 7)) = carry a (s - 6)"]);
const actualAt=fields(actual.body).map(x=>x.replace(/\bw\b/g,"(s - 6)").replace(/\(\(s - 6\) - 1\)/g,"(s - 7)"));
const constructorPositions=[4,5,6,7,8,9,1,2,3];
for(let n=0;n<constructorPositions.length;n++)eq("entry.actual_field."+n,norm(actualAt[n+2]),norm(far[constructorPositions[n]]));
has("supplier.actual.complete_tuple",sup.body,"exact ⟨by omega, by omega, uNine, vZero, uOrdinary, vOrdinary, uReflected, vReflected, rNine, rOrdinary, rReflected, farA.1, farA.2⟩");
eq("supplier.arity29",sup.arity,29);
for(const[id,part]of[["count","(countTwo : count = 2)"],["index","(index : s = i + 2 * count)"],["exit","(sameExit : 3 + k = s + 1)"],["start","(iSeven : 7 ≤ i)"],["room","(room : s + 1 < L)"]])has("supplier.exact_existing."+id,sup.binders,part);
ordered("supplier.room_before_indices",sup.body,["have retainedEntry := entry","rcases entry with","have previous : s - 6 - 1 = s - 7","have actualAtS","have atIndex","have shared := earlier_q_one_previous_ports"]);
for(const term of["have atIndex : 4 + (i - 6) = s - 6 := by omega","have nextIndex : 5 + (i - 6) = s - 5 := by omega","have previousIndex : 3 + (i - 6) = s - 7 := by omega"])has("supplier.index."+term,sup.body,term);
has("supplier.generic_same20",sup.body,"earlier_q_one_previous_ports L W P a r u v q h p g k (i - 6) old.1.1.1 before (by omega) qOneAt qEightAt flatAt actualAt");
has("supplier.exact_return",sup.body,"rw [atIndex, previousIndex] at shared exact ⟨retainedEntry, shared⟩");
eq("supplier.generic_once",(sup.body.match(/\bearlier_q_one_previous_ports\b/g)||[]).length,1);
eq("predicate.entry_first",fields(pred.body)[0],"KappaZeroCountTwoEntryAt L W P a r u v q h p g s");
eq("predicate.generic_complete",outer(fields(pred.body)[1]),outer(generic.type.split("(4 + n)").join("(s - 6)").split("(3 + n)").join("(s - 7)")));
const replacement=literalChange("data.only_entry_strengthened",oldData.body,"KappaZeroCountTwoEntryAt","KappaZeroCountTwoPredecessorAt");eq("data.quantifiers_guards_and_whole_history",data.body,replacement);
eq("endpoint.parent_once",(ep.body.match(/\bseventeen_high_eighteen_kappa_zero_count_two\b/g)||[]).length,1);
eq("endpoint.supplier_once",(ep.body.match(/\bsupplied_count_two_predecessor\b/g)||[]).length,1);
ordered("endpoint.existing_supply_order",ep.body,["have retained := seventeen_high_eighteen_kappa_zero_count_two","refine ⟨retained, ?_⟩","intro k hk exited before i highExit","retained.2 k hk exited before i highExit","intro count positive bounded walk eighteen","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappaZero","profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero","intro countTwo","have exactEntry := known.2.2 countTwo","have lastA := incoming.1.1.2.2.1","have room := lastA.2.1","exact supplied_count_two_predecessor"]);
has("endpoint.same_count_row_arguments",ep.body,"i k count (i + 2 * count) old hk before countTwo rfl sameExit exactEntry.1 room exactEntry.2");
eq("supply.actual13",SUP.actual_fields.length,13);eq("supply.original17",SUP.original_input_names,ep.args);eq("supply.new_inlets",SUP.new_caller_inlets,[]);eq("supply.independent_rows",SUP.independent_rows,[]);eq("supply.new_count_or_clock",SUP.new_count_or_clock,[]);
ok("data.no_exclusion",!/\bFalse\b/.test(data.body)&&!/\bFalse\b/.test(pred.body));
ok("source.no_added_walk_index",!/\bwalk\s*\(/.test(sup.body));ok("endpoint.no_new_witness",!/\b(?:Classical\.choose|obtain\s+⟨count|let\s+count)\b/.test(ep.body));


const author=J("a22921b88a82e8c45b06511c95b93dd8b94ee34d"),receipt=J("a3e0efe0fc8dea3807f4e75aaebba95ab11c1c4f"),manifest=J("a534ed3195bae3bc54d91fa58ffea076c9b550c0");
eq("author.receipt.complete",receipt.complete,H.ident(S("a22921b88a82e8c45b06511c95b93dd8b94ee34d")));eq("author.records",author.records.length,17);eq("author.selected",author.selected,H.ident(S(SOURCE)));
for(let n=0;n<author.records.length;n++){const x=author.records[n];eq("author.member."+n+".identity",H.ident(x.body),x.identity);eq("author.member."+n+".body",S(x.identity.git_blob),x.body);}
eq("author.inputs",manifest.inputs.length,66);
const I=Object.fromEntries(manifest.inputs.map(x=>[x.role,S(x.identity.git_blob)])),replay=Function(S("877cd2dcc491f79243e669f363546429f182b350")+";return check;")()(I,manifest),reportBody=JSON.stringify(replay,null,2)+"\n";
eq("author.report.byte_exact",reportBody,S("4db7fe55ecd2a0fde924b38f40f795a6ed24fdd9"));eq("author.report.totals",replay.totals,{passed:3780,total:3780});eq("author.report.topics",replay.topics.length,22);
for(const[pin,receiptPin,count,label]of[
["f6af520d29774d2c73b8a86550864c5089b273b5","a23a91088c228ce11c9541f9bd6fffe2d7550d54",9,"count_two"],
["e73dacf8d979d8cd6e0a9913105817f0406b8757","0aaede9b4ec8e65ce344ceec5f6a580ce7dd914d",13,"generic_pair"]]){
const c=J(pin),r=J(receiptPin),records=c.members||c.records;eq("closed."+label+".receipt",r.complete,H.ident(S(pin)));eq("closed."+label+".records",records.length,count);
for(let n=0;n<records.length;n++){const x=records[n];eq("closed."+label+"."+n+".identity",H.ident(x.body),x.identity);eq("closed."+label+"."+n+".body",S(x.identity.git_blob),x.body);}}
eq("closed.count_two.selected",J("a23a91088c228ce11c9541f9bd6fffe2d7550d54").selected_source.git_blob,"94390417ecc1b8eaf782924e61a9d34c0afe3bbf");
eq("closed.generic.selected",J("0aaede9b4ec8e65ce344ceec5f6a580ce7dd914d").selected_sources,["3b451510b170474e6fd983db53ddf0ad3c90f6ed","842c0241085c30703461807b0350bdc57cdfc0d2"]);
const history=J("1a4ae7e41ff37bebceb05df81d0fc8555b876cc3");eq("history.no_source_revision",history.source_revisions,[]);
ok("history.recursive_null_preserved",history.metadata_observations.some(x=>x.stage==="checker-contract-parsing"&&x.initial_checker.git_blob==="177ab69a6cec923b484359e116bcea3b1e49ad3c"));
const unionHistory=history.metadata_observations.find(x=>x.stage==="union-identity-check");eq("history.initial_union_counts",unionHistory.initial_totals,{passed:3716,total:3780});eq("history.initial_union_report",unionHistory.initial_report,H.ident(S("655a952aa5ae685c14a5eea8d9b6daa8ff5d1655")));
eq("source.status",A.status,"SOURCE_ONLY_UNCOMPILED");eq("source.execution",A.execution,{lean:false,emitted_axioms:false,admission_delta:0,native:0,provider:0,host:0,ref:0});

const repair=J("82a1a52362a91c13297ebc23b43cff930a941d94"),oldA=J("6369bd0e6ff2725460a3a7880cabc777870013f6"),oldG=J("99752f717524d8a4917e9f3922991f6322f0fef1");
eq("repair.source",repair.source,H.ident(S(SOURCE)));eq("repair.source_unchanged",repair.source_changed,false);eq("repair.operations",repair.operations.length,2);
const opening="open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoPredecessor\n\n";
for(let n=0;n<repair.operations.length;n++){const x=repair.operations[n],before=S(x.before.git_blob),after=S(x.after.git_blob);eq("repair."+n+".before_identity",H.ident(before),x.before);eq("repair."+n+".after_identity",H.ident(after),x.after);eq("repair."+n+".empty_delete",x.delete,"");eq("repair."+n+".literal_open",x.insert,opening);eq("repair."+n+".insertion",before.slice(0,x.offset_utf16)+x.insert+before.slice(x.offset_utf16),after);eq("repair."+n+".inverse",after.slice(0,x.offset_utf16)+after.slice(x.offset_utf16+x.insert.length),before);eq("repair."+n+".84_bytes",H.ident(after).bytes-H.ident(before).bytes,84);eq("repair."+n+".assertions_unchanged",ROOT.assertionBlocks(before),ROOT.assertionBlocks(after));eq("repair."+n+".queries_unchanged",[...before.matchAll(/#print axioms ([^\s]+)/g)].map(m=>m[1]),[...after.matchAll(/#print axioms ([^\s]+)/g)].map(m=>m[1]));}
const strippedA={...A};delete strippedA.audit_visibility_repair;eq("repair.api_only_additive_visibility_record",strippedA,oldA);eq("repair.api_193_literal",all,[...oldA.declarations,...oldA.used_contracts]);
const restoredG=JSON.parse(JSON.stringify(G));restoredG.public_prefix=restoredG.public_prefix.replace(opening,"");restoredG.full_union.full_suffix=restoredG.full_union.full_suffix.replace(opening,"");eq("repair.generator_exact_two_insertions",restoredG,oldG);
const repairedComplete=J("34d9ae11de091a085b1efa6f973357a69aa6b563"),repairedReceipt=J("f011ad477c160ccb534cdd82ab098f4d346c79ac");
eq("repair.complete.original_author",repairedComplete.original_author_complete,H.ident(S("a22921b88a82e8c45b06511c95b93dd8b94ee34d")));eq("repair.complete.source",repairedComplete.source,H.ident(S(SOURCE)));eq("repair.receipt.complete",repairedReceipt.complete,H.ident(S("34d9ae11de091a085b1efa6f973357a69aa6b563")));eq("repair.complete.records",repairedComplete.records.length,10);
for(let n=0;n<repairedComplete.records.length;n++){const x=repairedComplete.records[n];eq("repair.member."+n+".identity",H.ident(x.body),x.identity);eq("repair.member."+n+".body",x.body,S(x.identity.git_blob));}
const rm=J("5b1a13f0479dc0379ecfb0af587cacf759a1fc35"),ri=Object.fromEntries(rm.inputs.map(x=>[x.role,S(x.identity.git_blob)]));
const rr=Function(S("51c4b3ae1a1aad873aa3c2c533dd1866a54eed17")+";return check;")()(ri,rm),rb=JSON.stringify(rr,null,2)+"\n";
eq("repair.author.report.byte_exact",rb,S("7af89b5cdeb658ed5bfd54e82d92746e1b20125a"));eq("repair.author.report.totals",rr.totals,{passed:3798,total:3798});eq("repair.author.inputs",rm.inputs.length,69);
const initial=J("e795d75526e529cb26d5ce002e5be17a22741755");
eq("history.peer_initial_totals",[initial.passed,initial.total,initial.failed],[6715,6722,7]);eq("history.peer_initial_visibility_failures",initial.failures.filter(x=>x.id.endsWith(".owner_open")||x.id.includes("actual_own_namespace")).length,6);
const observer=J("f62b90e15b54ea4b6b250565e2f1e75d398f9d85");
eq("history.seventh_reviewer_only.no_candidate_change",observer.candidate_changes,[]);
eq("repair.author.math_status_unchanged",repair.proof_or_statement_change,false);

const ids=checks.map(x=>x.id);eq("checks.unique",new Set(ids).size,ids.length);const failures=checks.filter(x=>!x.pass);
return{schema:"p196.independent_count_two_predecessor.check_report.v1",status:failures.length?"SOURCE_DATA_CHECK_FAILURE":"SOURCE_DATA_CHECKS_PASS_UNCOMPILED",source:H.ident(S(SOURCE)),total:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,counts:{contracts:193,own:4,imported:189,owners:53,public:counts(pub),full:counts(expected),query_requests:1005,distinct_query_names:606,shared_generic:399,added_generic:64},author_reproduction:{total:3780,passed:replay.totals.passed,byte_exact:reportBody===S("4db7fe55ecd2a0fde924b38f40f795a6ed24fdd9")},native:0,host:0,provider:0,ref:0,branch:0,enumeration:0};
}
