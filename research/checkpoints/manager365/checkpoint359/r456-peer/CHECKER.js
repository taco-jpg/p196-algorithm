return function(B,M){
"use strict";
const S=p=>{if(typeof B[p]!=="string")throw Error("Missing exact body "+p);return B[p];},J=p=>JSON.parse(S(p));
const H=Function(S("58836c0d968a29d2422532fc3d87d75da94588c2"))(),Z=J("1ec2fae739b73decb109f9881a90dce657ecb645");
const R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(S("ee957a31dab15c6531688033c4309525b19ccf26"))();
const checks=[],short=x=>{const s=JSON.stringify(x);return s&&s.length>400?{serialized_identity:H.ident(s)}:x;},eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:short(a),expected:short(b)})});},ok=(id,p)=>checks.push({id,pass:!!p});
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function has(id,s,t){ok(id,norm(s).includes(norm(t)));}
function ordered(id,s,tokens){let p=-1;tokens.forEach((t,n)=>{const q=s.indexOf(t,p+1);ok(id+"."+n,q>p);p=q;});}
for(const rec of M.inputs)eq("input."+rec.identity.git_blob,H.ident(S(rec.identity.git_blob)),rec.identity);
eq("inputs.unique",new Set(M.inputs.map(x=>x.identity.git_blob)).size,M.inputs.length);
const source=S("9eeebb0541a2f18f11f5881c8894d08f9fc09f8b"),api=J("5fcb1097e173261a5b825acea5a92e9a17cdcedc"),parent=J("165c2a415dd7536d614be4b9a534f8df8eeaffce");
const all=[...api.declarations,...api.used_contracts],own=Object.fromEntries(api.declarations.map(d=>[d.name,d])),key=d=>d.owner+"|"+d.qualified,owners=[...new Set(all.map(d=>d.owner))];
eq("api.counts",[api.declarations.length,api.used_contracts.length,all.length,owners.length],[13,241,254,58]);
eq("api.unique",new Set(all.map(key)).size,254);
eq("api.parent_literal",api.used_contracts,[...parent.used_contracts,...parent.declarations]);
for(const owner of owners)eq("mask.length."+owner,R.maskLeanPreservingLength(S(owner)).length,S(owner).length);
for(let n=0;n<all.length;n++){
 const d=all[n],x=E.apiDecl(S(d.owner),d.name,d.owner,d.kind);
 for(const f of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("api."+n+"."+f,["body","declaration"].includes(f)?clean(x[f]):x[f],["body","declaration"].includes(f)?clean(d[f]):d[f]);
 eq("api."+n+".literal",S(d.owner).slice(d.offset,d.offset+d.declaration.length),d.declaration);
}
eq("source.import",source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage"]);
eq("source.options",source.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
eq("source.declarations",[...R.maskLeanPreservingLength(source).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]),api.declarations.map(d=>d.name));
eq("source.arities",api.declarations.map(d=>d.arity),[6,6,8,7,7,12,18,4,10,19,32,16,17]);
ok("source.no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|fin_cases|interval_cases)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(source)));
ok("source.no_r9_cast",!/\bEarlierQOneActualPorts\b/.test(R.maskLeanPreservingLength(source)));
eq("api.source_identity",api.source,H.ident(source));
eq("api.public_identity",api.public,H.ident(S("4e142aff4b9be61479dfa529dc1efad534ea787c")));
eq("api.full_identity",api.full,H.ident(S("24daa23e0ada540f5c93451414f92bbb1751f95a")));
const pub=P.blocks(S("4e142aff4b9be61479dfa529dc1efad534ea787c")),full=P.blocks(S("24daa23e0ada540f5c93451414f92bbb1751f95a")),oldFull=P.blocks(S("aa518d1befffd26d2856cac00897b1ff67553513")),publicOwn=api.declarations.filter(d=>!d.header.startsWith("private "));
function counts(bs){const ps=bs.map(b=>norm(b.proof)),t=ps.filter(x=>x==="exact rfl"||x==="exact Iff.rfl").length,r=ps.filter(x=>x.startsWith("funext")&&/\bcases\b[\s\S]*rfl/.test(x)).length,c=ps.filter(x=>x.startsWith("constructor ")).length;return[bs.length,bs.reduce((v,b)=>v+b.args.length,0),t+r+c,t,r,c];}
eq("audit.public_counts",counts(pub),[7,118,4,4,0,0]);
eq("audit.full_counts",counts(full),[566,6076,330,324,5,1]);
eq("audit.parent_counts",counts(oldFull),[559,5958,326,320,5,1]);
eq("audit.queries",full.map(b=>b.query),[...S("24daa23e0ada540f5c93451414f92bbb1751f95a").matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]));
eq("audit.unique_queries",new Set(full.map(b=>b.query)).size,566);
eq("audit.parent_plus_public",full.map(b=>b.query),[...oldFull,...pub].map(b=>b.query));
for(let n=0;n<oldFull.length;n++)eq("audit.parent_literal."+n,full[n].block,oldFull[n].block);
function audit(d,b,label){
 ok(label+".present",!!b);if(!b)return;
 eq(label+".args",b.args,d.args);eq(label+".binders",norm(b.binders),norm(d.binders));ok(label+".namespace_visible",b.opens.includes(d.namespace));
 if(d.qualified==="DecimalDigits.carry"){eq(label+".body",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(label+".proof",norm(b.proof),"funext n cases n <;> rfl");}
 else if(d.kind==="theorem"){eq(label+".type",outer(b.type),outer(d.type));eq(label+".application",norm(b.proof).replace(/^exact @/,"exact "),norm("exact "+d.qualified+" "+d.args.join(" ")));}
 else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(label+".operator",at>=0);eq(label+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(label+".body",outer(b.type.slice(at+op.length)),outer(d.body));eq(label+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}
}
for(let n=0;n<pub.length;n++){eq("audit.new_literal."+n,full[oldFull.length+n].block,pub[n].block);audit(publicOwn[n],pub[n],"audit.public."+n);audit(publicOwn[n],full[oldFull.length+n],"audit.own_full."+n);}
const fullMap=new Map(full.map(b=>[b.query,b]));
api.used_contracts.forEach((d,n)=>{if(!d.header.startsWith("private "))audit(d,fullMap.get(d.qualified),"audit.imported."+n);});
ok("audit.carry_owner",!/\bFoldedDecimal\.carry\b/.test(S("24daa23e0ada540f5c93451414f92bbb1751f95a")));
const authorManifest=J("ac6aa5f863bdae7146f546082182416360d1e013"),I=Object.fromEntries(authorManifest.inputs.map(x=>[x.role,S(x.identity.git_blob)]));
const generated=Function(S("c935b21e8402511151b1c36964776898a348eac2"))()(I);
eq("generator.public",generated.public,S("4e142aff4b9be61479dfa529dc1efad534ea787c"));
eq("generator.full",generated.full,S("24daa23e0ada540f5c93451414f92bbb1751f95a"));

const inv=J("1d31c9ac50684abcec34875b27d0602663c9dfbb"),partial=S(inv.source.before.git_blob);
function replaceUnique(s,a,b,label){const p=s.indexOf(a);eq(label+".unique",a.length>0&&p>=0&&s.lastIndexOf(a)===p,true);return p<0?s:s.slice(0,p)+b+s.slice(p+a.length);}
function sourceOps(s,reverse){for(const [n,op] of (reverse?[...inv.source.operations].reverse():inv.source.operations).entries()){const label="inverse.source."+(reverse?"reverse":"forward")+"."+n;if(op.op==="replace_once")s=replaceUnique(s,reverse?op.after:op.before,reverse?op.before:op.after,label);else if(op.op==="insert_before")s=reverse?replaceUnique(s,op.text,"",label):replaceUnique(s,op.marker,op.text+op.marker,label);else throw Error("Unknown source inverse operation");}return s;}
eq("inverse.source.before_identity",H.ident(partial),inv.source.before);eq("inverse.source.after_identity",H.ident(source),inv.source.after);
eq("inverse.source.forward",sourceOps(partial,false),source);eq("inverse.source.reverse",sourceOps(source,true),partial);eq("inverse.source.span_count",inv.source.operations.length,2);
for(const n of [...R.maskLeanPreservingLength(partial).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]))eq("partial.literal."+n,clean(E.apiDecl(partial,n,inv.source.before.git_blob).declaration),clean(own[n].declaration));
const [imp,tail]=inv.full_audit.operations,oldAudit=S(inv.full_audit.before.git_blob),newAudit=S(inv.full_audit.after.git_blob);
eq("inverse.audit.initial",oldAudit.slice(0,imp.before.length),imp.before);eq("inverse.audit.forward",imp.after+oldAudit.slice(imp.before.length)+tail.text,newAudit);eq("inverse.audit.tail",newAudit.slice(-tail.text.length),tail.text);eq("inverse.audit.reverse",imp.before+newAudit.slice(imp.after.length,-tail.text.length),oldAudit);
const fw=JSON.parse(S(inv.api.before.git_blob)),rv=JSON.parse(S(inv.api.after.git_blob));
for(const [n,op] of inv.api.operations.entries()){
 const label="inverse.api.forward."+n;
 if(op.op==="delete"){eq(label+".old",fw[op.key],op.old);delete fw[op.key];}
 else if(op.op==="add"){eq(label+".absent",Object.hasOwn(fw,op.key),false);fw[op.key]=op.value;}
 else if(op.op==="replace"){eq(label+".old",fw[op.key],op.old);fw[op.key]=op.value;}
 else if(op.op==="append_array"){eq(label+".old_length",fw[op.key].length,op.old_length);fw[op.key].push(...op.items);}
 else throw Error("Unknown API forward operation");
}
for(const [n,op] of [...inv.api.operations].reverse().entries()){
 const label="inverse.api.reverse."+n;
 if(op.op==="add"){eq(label+".value",rv[op.key],op.value);delete rv[op.key];}
 else if(op.op==="delete"){eq(label+".absent",Object.hasOwn(rv,op.key),false);rv[op.key]=op.old;}
 else if(op.op==="replace"){eq(label+".value",rv[op.key],op.value);rv[op.key]=op.old;}
 else if(op.op==="append_array"){eq(label+".items",rv[op.key].slice(op.old_length),op.items);rv[op.key].splice(op.old_length);}
}
const serial=(o,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,o[k]])),null,2)+"\n";
eq("inverse.api.forward",serial(fw,inv.api.after_key_order),S(inv.api.after.git_blob));eq("inverse.api.reverse",serial(rv,inv.api.before_key_order),S(inv.api.before.git_blob));
eq("copied.count",api.copied_private.length,5);
api.copied_private.forEach((d,n)=>{eq("copied."+n+".selected",own[d.name].declaration,d.declaration);eq("copied."+n+".donor",clean(E.apiDecl(S(d.owner),d.name,d.owner).declaration),d.declaration);eq("copied."+n+".claim",d.same_literal,true);});
eq("adapted.count",api.adapted_private.length,3);
api.adapted_private.forEach((d,n)=>{ok("adapted."+n+".selected",!!own[d.name]);ok("adapted."+n+".donor",!!E.apiDecl(S(d.source_owner),d.donor,d.source_owner));ok("adapted."+n+".scope",typeof d.scope==="string"&&d.scope.length>25);});
const ep=own.seventeen_high_eighteen_outer_fourteen_prior_eight,epOld=parent.declarations.find(d=>d.name==="seventeen_high_eighteen_outer_fourteen_prior_cluster"),data=own.SeventeenHighEighteenOuterFourteenPriorEightData,entry=own.EighteenPriorEightEntryAt,ports=own.actual_entry_prior_eight_ports,windowDef=own.EighteenZeroOneFWindowAt,windowProof=own.actual_zero_one_one_fourteen_F_window,outDef=own.EighteenPriorEightOuterAt,outProof=own.actual_entry_prior_eight_outer;
eq("original17.binders",ep.binders,epOld.binders);eq("original17.args",ep.args,epOld.args);eq("original17.arity",ep.arity,17);
eq("original17.full_parent_first",ep.type,"("+epOld.type+") ∧\n    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f");
eq("original17.parent_call_count",(ep.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_cluster/g)||[]).length,1);
eq("original17.consumer_call_count",(ep.body.match(/exact actual_entry_prior_eight_outer/g)||[]).length,1);
ordered("original17.proof_order",ep.body,["have retained :=","refine ⟨retained, ?_⟩","intro k hk exited before i data","intro count positive bounded walk eighteen","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappa","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","intro bHigh aFirst bFirst aLast cLow","have prior := priorSupply bHigh aFirst bFirst aLast cLow","refine ⟨prior, ?_⟩","intro eightValue","have eight : 8","have joint := incoming.2.2","have bands :","before (n - 3)","exact actual_entry_prior_eight_outer"]);
for(const [n,t] of ["3 + (n - 3) = n","incoming.2.1 joint prior","(bands (i + 2 * count - 4)","(bands (i + 2 * count - 5)"].entries())has("original17.exact_supply."+n,ep.body,t);
for(const [n,t] of ["∀ count, 0 < count","i + 2 * count ≤ 3 + k","HighDirectFlatWalk W P q h p g u v i (3 + k) count","3 + k = i + 2 * count + 1","count = 1","HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"].entries())has("quantified.retention."+n,data.body,t);
const supply=J("9815a57ebe09224fc64001cd159b22a24a98c348");
eq("supply.binders",supply.original17.binders,ep.binders);eq("supply.args",supply.original17.arguments,ep.args);eq("supply.parent",supply.original17.whole_parent_type,epOld.type);eq("supply.no_new_caller",supply.original17.new_caller_arguments,0);eq("supply.quantified_whole",supply.quantified_endpoint.complete_body,data.body);
eq("supply.terminal_five",supply.guards.terminal_five,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
eq("supply.outer_five",supply.guards.outer_five,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);
eq("supply.conditional",supply.guards.selected_conditional,"q (s - 5) = 8");
eq("supply.entry_whole",supply.retained_profiles.entry_complete,entry.body);eq("supply.outer_whole",supply.retained_profiles.outer_complete,outDef.body);eq("supply.F_whole",supply.retained_profiles.F_window_complete,windowDef.body);
for(const [n,t] of [
"HighEighteenEntryPrecursorAt L W P a r u v q h p g s ∧",
"q (s - 5) = 8 ∧ r (s - 5) = 15 ∧ u (s - 5) = 11 ∧ v (s - 5) = 4",
"carry r (s - 5) = 1 ∧ carry r (W - (s - 5)) = 1",
"carry u (s - 5) = 1 ∧ carry u (W - (s - 5)) = 1",
"carry v (s - 5) = 0 ∧ carry v (W - (s - 5)) = 0",
"FlatNineAt P h p g (s - 5) ∧ TrueUVAt W u v q (s - 5)",
"a (s - 5) = 9 ∧ carry a (s - 5) = 0",
"a (s - 6) = 6",
"a (s - 5) = 18 ∧ carry a (L - (s - 5)) = 1",
"a (s - 6) = 15 ∧ carry a (s - 5) = 1",
"q (s - 6) = 1 ∧ r (s - 6) = 14 ∧ u (s - 6) = 9 ∧ v (s - 6) = 0",
"q (s - 6) = 10 ∧ r (s - 6) = 15 ∧ u (s - 6) = 12 ∧ v (s - 6) = 5"
].entries())has("entry.full_correlation."+n,entry.body,t);
ordered("entry.actual_proof_order",ports.body,["have savedEntry := entry","have middleFlat :=","have middleHCell :=","have earlierH :=","have earlierQ :=","have farQ :=","have qEarlierInZero","have farH :=","have farQCell :=","have deepQ :=","have hFarNine","have farU :=","have farV :=","have farR :=","have deepV :=","have deepU :=","have deepR :=","have earlierACell :=","have farACell :=","have deepA :=","have previousA :=","have ancestry :","have flat :","have farUV :=","refine ⟨savedEntry"]);
for(const [n,t] of ["W - 1 - (s - 6) = W - (s - 5)","s - 7 + 1 = s - 6","L - 1 - (s - 7) = L - (s - 6)","have actualPreviousBack := previousA.2","rcases deepQValues with one | tenValue"].entries())has("entry.actual_index."+n,ports.body,t);

ordered("outer.same_supply",outProof.body,["have savedEntry := entry","have savedOuter := outer","have savedJoint := joint","have zeroEntry := old.1.1.1","have tZero := zeroEntry.2","rcases joint with","have sharedB := sharedC.1","have constrained := sharedC.2.2.2 bHigh","rcases zeroTail aFirst bFirst aLast","rcases sharedB with","rcases outer with","have fullRoom := lateOuter.2.1"]);
ordered("outer.BC_actual_cells",outProof.body,["have earlierB :=","have actualEntryProfile :","have bFirstProfile","have bSecondProfile","have secondC :=","have cSecondProfile","have firstC :=","have cFirstProfile","have entryPorts :=","have bEarlierZero","have earlierC :=","have cEarlierZero"]);
ordered("outer.E_actual_cells",outProof.body,["rcases fourteen with","have previousE :=","have ePreviousProfile","have secondE :=","have eSecondProfile","have firstE :=","have eFirstProfile","have earlierE :=","have ePreviousBackZero","have eEarlierZero","have eFirstOne","have eSecondOne","have ePreviousFour","have followingE :=","have eFollowingFour","have followingRoom"]);
ordered("outer.F_room_before_map",outProof.body,["have followingRoom : s + 1 < J","by_cases boundary : s + 1 = J","have reflected := ae.2.2.2.1 (s + 1) fullRoom","have reflectedIndex : L - 1 - (s + 1) = 0","rw [reflectedIndex, _e0] at reflected","have window := actual_zero_one_one_fourteen_F_window","have farB :=","have farC :=","have farE :=","have outerModes :","have savedWindow := window","have farF :=","have deepF :=","have deepValue :","exact ⟨old, entryPorts, savedJoint, savedOuter, followingRoom, savedWindow"]);
for(const [n,t] of [
"b (s - 4) = 10 * carry b (s - 3)",
"c (s - 3) = 2 + 9 * carry b (s - 3)",
"e (s - 2) = 1 - carry e (L - (s - 1))",
"e (s - 3) = 1 + 10 * carry e (L - (s - 1))",
"carry e (L - (s - 1)) = 0",
"exact ⟨eEarlierZero, eFirstOne, eSecondOne, ePreviousFour, eValue, eFollowingFour⟩",
"exact mapF n (by omega)",
"rw [previousIndex] at priorF priorBack priorLe",
"rw [mapF (s - 5) (by omega), farPrevious, farNext, priorF, priorBack] at farF",
"have deepF := folded_carry_transition f J (s - 6)",
"rw [deepNext, deepBack, priorBack] at deepF"
].entries())has("outer.actual_correlation."+n,outProof.body,t);
for(const [n,t] of [
"EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e i s j ∧",
"EighteenPriorEightEntryAt L W P a r u v q h p g s ∧",
"EighteenJointOuterData L J a b c e f s ∧ EightSevenOuterIncoming L J c e f",
"s + 1 < J ∧ EighteenZeroOneFWindowAt J f e (s - 4)",
"a (s - 5) = 9 ∧ b (s - 5) = 4 ∧ c (s - 5) = 2 ∧ e (s - 5) = 1",
"a (s - 5) = 18 ∧ b (s - 5) = 9 ∧ c (s - 5) = 4 ∧ e (s - 5) = 2",
"f (s - 6) = e (s - 5) + 9 * carry f (s - 5)",
"carry f (J - (s - 6)) = carry f (s - 5)",
"f (s - 5) = 9 * carry f (s - 4)",
"carry f (s - 4) ≤ carry f (s - 5)"
].entries())has("outer.retained_complete."+n,outDef.body,t);
for(const [n,t] of [
"Admissible J f ∧ carry f J = 1",
"(∀ i, i < J + 1 → nextColumns f J i = e i)",
"0 < n ∧ n + 5 < J",
"e n = 0 ∧ e (n + 1) = 1 ∧ e (n + 2) = 1",
"e (n + 3) = 4 ∧ e (n + 4) = 14 ∧ e (n + 5) = 4",
"f (n + 2) = 0 ∧ f (n + 3) = 4 ∧ f (n + 4) = 9 ∧ f (n + 5) = 14",
"carry f (J - (n + 2)) = 0",
"carry f (n + 3) = 0 ∧ carry f (J - (n + 3)) = 0",
"carry f (n + 4) = 0 ∧ carry f (J - (n + 4)) = 1",
"carry f (n + 5) = 0 ∧ carry f (J - (n + 5)) = 1 ∧ carry f (n + 6) = 1",
"f (n + 1) = 1 + 9 * carry f (n + 2)",
"carry f (J - (n + 1)) = carry f (n + 2)",
"f n = 9 * carry f n ∧ f (n - 1) = 9 * carry f n",
"carry f (J - n) = carry f n ∧ carry f (J - (n - 1)) = carry f n",
"carry f (n + 1) = carry f n",
"carry f n ≤ carry f (n - 1) ∧ carry f n ≤ carry f (n + 2)"
].entries())has("F.complete_record."+n,windowDef.body,t);
eq("F.actual_cell_count",(windowProof.body.match(/:= actual_growing_cell J f/g)||[]).length,6);
ordered("F.proof_order",windowProof.body,["have savedValues := values","have n1 :","have c0 :=","have c1 :=","have c2 :=","have c3 :=","have c4 :=","have c5 :=","have prior := folded_carry_transition f J (n - 1)","have actualPriorBack := prior.2","have priorLowBound :=","have current :","have currentNine :","have previousFour :","have earlierZero :","have followingFourteen :","have firstTwo :","have firstValue :","have previousValue :","refine ⟨af, endF, mapF, positive, room, savedValues"]);
for(const [n,t] of ["n - 1 + 1 = n","J - 1 - (n - 1) = J - n","rw [priorNext, priorBack] at prior","rcases current with small | crossing | high","rcases firstTwo with one | ten <;> omega"].entries())has("F.exact_prior."+n,windowProof.body,t);
const contractsByName=new Map(all.map(d=>[d.name,d]));
for(const [name,owner,pattern] of [
["EightEntrySystem","32e190756b755826b57422246af4c528bd66edca","W = L + 1"],
["HighDirectFlatUVMiddleAt","30223c6ee185b20fcdf155f178b5cbb39d988bad","FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i"],
["EighteenOuterFourteenPriorClusterAt","5d57448121a35cb94030599362575f4ba22fcc16","EighteenOuterFourteenPriorTransportAt L W P a r u v q h p g b e s j ∧"],
["EighteenOuterFourteenPriorTransportAt","e8ec91699cdec45ef02bc6f8cdf55a2113cc286d","EighteenOuterFourteenPriorRestrictionAt L b e q s ∧"],
["EighteenOuterFourteenPriorRestrictionAt","78d800e7202ad66510774f54a5c65d5ca04af669","EighteenOuterFourteenZeroEntryAt L b e s ∧"],
["EighteenOuterFourteenZeroEntryAt","1e433b7047713420ed281ee47dddf68a0fd1eafc","carry b (s - 3) = 0"],
["EightSevenOuterIncoming","afaaca96039d6d25d54d6377b4626ec58462df81","J + 1 = L"],
["ActualOuterInverseWindow","c72cfacfdde7199b1ae3a62267b2909a874ca6ed","s + 1 < L"],
["EighteenJointOuterData","c72cfacfdde7199b1ae3a62267b2909a874ca6ed","ActualOuterInverseWindow L J c e f s"],
["EighteenJointCData","28fa416695e8e7960ea3fa85fadd029bc9e7024a","EighteenJointBData L a b s"],
["EighteenJointBData","b3e516f77445eac26e58ae49c75e628052303d28","ActualBInverseWindow L a b (s - 2)"]
]){const d=contractsByName.get(name);ok("supply_owner."+name+".present",!!d);if(d){eq("supply_owner."+name+".owner",d.owner,owner);has("supply_owner."+name+".body",d.body,pattern);}}
const incoming=contractsByName.get("EightSevenOuterIncoming");
has("F.original_E0",incoming.body,"e 0 = 1");has("F.original_map",incoming.body,"∀ i, i < L → nextColumns f J i = e i");
const repro=J(M.author_reproduction.git_blob),expectedAuthor=J("2bf5d159563e7d666160711e10bd88c2e29b4204");
eq("author.reproduction_identity",H.ident(S(M.author_reproduction.git_blob)),M.author_reproduction);
eq("author.reproduction_byte_exact",repro.byte_exact,true);eq("author.reproduction_report",repro.actual_report,H.ident(S("2bf5d159563e7d666160711e10bd88c2e29b4204")));eq("author.report_counts",[expectedAuthor.counts.checks,expectedAuthor.counts.passed,expectedAuthor.counts.failed],[5696,5696,0]);eq("author.reproduction_counts",repro.counts,expectedAuthor.counts);
const author=J("30fb490e3fdd268086bd2c7f7cf7ff8cb063e57b");
eq("author.members_count",author.records.length,18);
for(const r of author.records){eq("author.member."+r.path+".identity",H.ident(r.body),r.identity);eq("author.member."+r.path+".body",S(r.identity.git_blob),r.body);}
const join=J("ba97238b2a5b2994cc0a16403eb535abf4537ebe"),peer=J("71d511ff8e2bd18a612a99940f53cf1ed632052d");
eq("parent_join.base",join.base_complete,H.ident(S("30fb490e3fdd268086bd2c7f7cf7ff8cb063e57b")));
eq("parent_join.base_receipt",join.base_receipt,H.ident(S("93b2ecc852efd96ebe541769f5ab1604e5b5ac27")));
for(const [k,p] of Object.entries({source:"9eeebb0541a2f18f11f5881c8894d08f9fc09f8b",public:"4e142aff4b9be61479dfa529dc1efad534ea787c",full:"24daa23e0ada540f5c93451414f92bbb1751f95a",api:"5fcb1097e173261a5b825acea5a92e9a17cdcedc"}))eq("parent_join.unchanged."+k,join.unchanged[k],H.ident(S(p)));
for(const [k,p] of Object.entries({R454_decision:"89699f69bfca6626f347dd3974c165340db86869",R455_decision:"fca295966cb930ce17b0eb2f9475689d0d6abb3a",complete:"71d511ff8e2bd18a612a99940f53cf1ed632052d",receipt:"f53e7f7f00cc8f47f243424bf9dd4cf3921a96be"}))eq("parent_join.closed."+k,join.parent_closure[k],H.ident(S(p)));
eq("parent_peer.member_count",peer.members.length,13);
for(const r of peer.members){eq("parent_peer."+r.path+".identity",H.ident(r.body),r.identity);eq("parent_peer."+r.path+".body",S(r.identity.git_blob),r.body);}
ok("parent_pending_preserved",J("5dc09662c2751199e3a53f2338e371cd073cbd70").parent.independent_peer.startsWith("PENDING_AT_CONSTRUCTION"));
const math=J(M.math_review.git_blob),mask=J(M.mask_review.git_blob);
eq("math.source",math.source,H.ident(source));eq("math.topics",math.topics.length,32);eq("math.candidate_findings",math.current_candidate_findings,[]);
eq("mask.selected_difference_count",mask.mismatches.length,0);eq("mask.contracts",mask.contracts,254);eq("mask.fields",mask.fields,14);eq("mask.comparisons",mask.comparisons,3556);eq("mask.owners",mask.source_owner_count,58);
for(const p of [M.math_review.git_blob,M.mask_review.git_blob,M.author_reproduction.git_blob,"ba97238b2a5b2994cc0a16403eb535abf4537ebe","30fb490e3fdd268086bd2c7f7cf7ff8cb063e57b","93b2ecc852efd96ebe541769f5ab1604e5b5ac27","067e96d75215c51276af0e0b9b427df8f0e46753"]){const d=J(p);for(const field of ["native","host","provider","ref","enumeration"])eq("scope."+p+"."+field,d.execution[field],0);}
const failed=checks.filter(c=>!c.pass);
return {schema:"p196.r456_independent_source_report.v1",status:failed.length?"CHECK_FAILURE":"PASS_INDEPENDENT_SOURCE_API_DATA_ONLY_UNCOMPILED",source:H.ident(source),input_manifest:H.ident(JSON.stringify(M,null,2)+"\n"),checks:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,results:checks,counts:{inputs:M.inputs.length,complete_contracts:254,owners:58,own:13,imported:241,public:counts(pub),full:counts(full),mathematical_scope_topics:32,author_report:[5696,5696]},limitations:"All comparisons are source/API/text evidence. Both actual outer modes and all other guarded alternatives remain; no Lean/native acceptance, actual occurrence or global exclusion.",execution:{native:0,lean:0,kernel:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
};
