return function(I,M){
"use strict";
const H=Function(I[M.helpers.hash])(),Z=JSON.parse(I[M.helpers.extraction]),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(I[M.helpers.parser])();
const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:a,expected:b})});},ok=(id,pass)=>checks.push({id,pass:!!pass});
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),parse=p=>JSON.parse(I[p]);
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let depth=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")depth++;if(s[n]===")")depth--;if(depth===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function fields(s){s=outer(s);let d=0,start=0,out=[];for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))d++;else if(")]}⟩".includes(s[n]))d--;else if(s[n]==="∧"&&d===0){out.push(s.slice(start,n).trim());start=n+1;}}out.push(s.slice(start).trim());return out;}
function has(id,body,s){ok(id,norm(body).includes(norm(s)));}
function ordered(id,body,a,b){ok(id,body.indexOf(a)>=0&&body.indexOf(b)>body.indexOf(a));}
function inventory(bs){return [bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length,bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl)$/.test(b.proof)).length];}
for(const row of M.inputs){const body=I[row.role];ok("input."+row.role+".present",typeof body==="string");if(typeof body!=="string")continue;const id=H.ident(body);for(const k of["bytes","sha256","git_blob"])same("input."+row.role+"."+k,id[k],row.identity[k]);same("input.role_pin."+row.role,row.role,id.git_blob);}
same("inputs.unique",M.inputs.length,101);same("inputs.unique_roles",new Set(M.inputs.map(x=>x.role)).size,101);
const apiByStage={},contracts=new Map(),stageResults={};
for(const [key,S]of Object.entries(M.stages)){const A=parse(S.api);apiByStage[key]=A;for(const d of[...A.own_declarations,...A.supplied_and_used_contracts]){const k=d.owner+":"+d.qualified;if(contracts.has(k))same("shared_contract."+key+"."+d.qualified,d,contracts.get(k));else contracts.set(k,d);}}
same("contracts.distinct",contracts.size,112);
for(const [key,d]of contracts){const source=I[d.owner],tag="contract."+key;ok(tag+".owner",typeof source==="string");if(typeof source!=="string")continue;
if(d.qualified==="DecimalDigits.carry"){same(tag+".literal",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);same(tag+".header",d.header,"def carry (q : Nat → Nat) : Nat → Nat");same(tag+".binders",d.binders,"(q : Nat → Nat)");same(tag+".type",d.type,"Nat → Nat");same(tag+".args",d.args,["q"]);same(tag+".arity",d.arity,1);same(tag+".body",d.body,null);same(tag+".definition",norm(d.declaration),"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");}
else{const got=E.apiDecl(source,d.name,d.owner);for(const k of["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"])same(tag+"."+k,got[k],d[k]);}
}
for(const[key,S]of Object.entries(M.stages)){
const A=apiByStage[key],V=parse(S.inverse),Y=parse(S.supply),C=parse(S.equations),AH=parse(S.history),AC=parse(S.author_complete),AR=parse(S.author_receipt),AP=parse(S.author_report);
const own=Object.fromEntries(A.own_declarations.map(d=>[d.name,d])),main=own[S.main],proof=own[S.private],data=own[S.data],parent=E.apiDecl(I[S.parent_source],S.parent,S.parent_source);
const src=I[S.source],pub=P.blocks(I[S.public]),full=P.blocks(I[S.full]),prior=P.blocks(I[S.parent_full]),byQ=new Map(full.map(b=>[b.query,b]));
const tag=x=>key+"."+x,publicDecls=A.own_declarations.filter(d=>!d.header.startsWith("private "));
same(tag("own.count"),A.own_declarations.length,S.own_count);same(tag("used.count"),A.supplied_and_used_contracts.length,S.used_count);
same(tag("public.inventory"),inventory(pub),S.public_counts);same(tag("full.inventory"),inventory(full),S.full_counts);same(tag("prior.assertions"),prior.length,S.parent_count);same(tag("full.unique_queries"),byQ.size,full.length);
same(tag("full.recursive"),full.filter(b=>/^funext\b/.test(b.proof)).length,5);same(tag("full.constructor"),full.filter(b=>/^constructor\b/.test(b.proof)).length,1);
for(const [label,body,bs]of[["public",I[S.public],pub],["full",I[S.full],full]])same(tag(label+".axiom_queries"),[...body.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),bs.map(b=>b.query));
for(let n=0;n<prior.length;n++)same(tag("parent.literal_assertion."+n),full[n].block,prior[n].block);
function audit(d,b,label){const t=tag(label+"."+d.qualified);ok(t+".present",!!b);if(!b)return;same(t+".args",b.args,d.args);same(t+".binders",norm(b.binders),norm(d.binders));
if(d.qualified==="DecimalDigits.carry"){same(t+".recursive_type",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");same(t+".recursive_proof",norm(b.proof),"funext n cases n <;> rfl");}
else if(d.kind==="theorem"){same(t+".type",norm(b.type),norm(d.type));same(t+".ordered_application",norm(b.proof),norm((d.qualified==="Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step"?"exact @":"exact ")+d.qualified+" "+d.args.join(" ")));}
else{const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(t+".operator",at>=0);same(t+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));same(t+".definition_body",outer(b.type.slice(at+op.length)),outer(d.body));same(t+".body_proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}
ok(t+".namespace_open",b.opens.includes(d.namespace));}
for(const d of A.supplied_and_used_contracts)audit(d,byQ.get(d.qualified),"used_audit");
for(let n=0;n<publicDecls.length;n++){audit(publicDecls[n],pub[n],"public");same(tag("own_tail."+n),full[prior.length+n].block,pub[n].block);}
same(tag("own.inventory"),[...R.maskLeanPreservingLength(src).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]),A.own_declarations.map(d=>d.name));
same(tag("source.identity"),H.ident(src),A.selected.source);same(tag("public.identity"),H.ident(I[S.public]),A.selected.public_audit);same(tag("full.identity"),H.ident(I[S.full]),A.selected.full_audit);
same(tag("source.import"),[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[S.parent_module]);ok(tag("source.parent_namespace"),I[S.parent_source].includes("namespace "+S.parent_module.slice(5)));
same(tag("source.options"),[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);
ok(tag("source.no_placeholder_or_unavailable"),!/\b(?:sorry|admit|by_contra|native_decide|unsafe|Mathlib|interval_cases|fin_cases)\b|\bNat\.find\b|^\s*axiom\b/m.test(R.maskLeanPreservingLength(src)));ok(tag("source.no_enumeration"),!/\bdecide\b/.test(R.maskLeanPreservingLength(src)));
for(const c of A.literal_private_copies){same(tag("copy."+c.name+".owner"),H.ident(I[c.owner.git_blob]),c.owner);same(tag("copy."+c.name+".donor_literal"),E.apiDecl(I[c.owner.git_blob],c.name,c.owner.git_blob).declaration,c.declaration);same(tag("copy."+c.name+".selected_literal"),own[c.name].declaration,c.declaration);same(tag("copy."+c.name+".hash"),H.ident(c.declaration),c.identity);}same(tag("copies"),A.literal_private_copies.length,3);
let forward=V.source.template;for(const c of V.source.copies){same(tag("inverse.token."+c.name),forward.split(c.placeholder).length-1,1);same(tag("inverse.copy."+c.name),c.declaration,own[c.name].declaration);forward=forward.replace(c.placeholder,()=>c.declaration);}
const pt=V.source.parent_type;same(tag("inverse.parent_owner"),pt.owner,H.ident(I[S.parent_source]));same(tag("inverse.parent_type"),pt.body,parent.type);same(tag("inverse.parent_placeholder"),forward.split(pt.placeholder).length-1,1);forward=forward.replace(pt.placeholder,()=>pt.body);same(tag("inverse.forward"),forward,src);
let reverse=src;for(const c of V.source.copies){same(tag("inverse.unique_literal."+c.name),reverse.split(c.declaration).length-1,1);reverse=reverse.replace(c.declaration,()=>c.placeholder);}same(tag("inverse.unique_parent"),reverse.split(pt.body).length-1,1);reverse=reverse.replace(pt.body,()=>pt.placeholder);same(tag("inverse.reverse"),reverse,V.source.template);same(tag("inverse.no_prior_mutations"),V.prior_source_mutations,0);same(tag("inverse.native"),V.native,false);
const am=parse(S.author_inputs),ai={};for(const row of am.inputs)ai[row.key]=I[row.identity.git_blob];
const gen=Function("return "+I[S.generator])()({helper:ai.helper,parser_carrier:ai.parser_carrier,source:src,parent_full:I[S.parent_full]});
same(tag("audit.generated_public"),gen.publicBody,I[S.public]);same(tag("audit.generated_full"),gen.fullBody,I[S.full]);same(tag("audit.inverse.section"),H.ident(gen.section),V.audits.own_section);same(tag("audit.inverse.generator"),H.ident(I[S.generator]),V.audits.generator);same(tag("audit.inverse.parent"),H.ident(I[S.parent_full]),V.audits.parent_full);same(tag("audit.inverse.parent_count"),V.audits.literal_parent_assertions,S.parent_count);same(tag("audit.inverse.added"),V.audits.added_assertions,S.public_counts[0]);
same(tag("raw17.binders"),main.binders,parent.binders);same(tag("raw17.ordered_arguments"),main.args,parent.args);same(tag("raw17.arity"),main.arity,17);same(tag("raw17.parent_API"),A.original17.parent_declaration,parent);same(tag("raw17.child_API"),A.original17.child_declaration,main);
ok(tag("raw17.whole_parent_first"),main.type.startsWith("("+parent.type+") ∧"));same(tag("raw17.single_parent_call"),(main.body.match(new RegExp("\\b"+S.parent+"\\b","g"))||[]).length,1);same(tag("raw17.single_new_core_call"),(main.body.match(new RegExp("\\b"+S.private+"\\b","g"))||[]).length,1);
same(tag("raw17.inputs"),Y.raw17.exact_inputs,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);same(tag("raw17.no_premises"),A.original17.new_caller_premises,0);for(const f of["new_exit","new_count","new_entry"])same(tag("raw17."+f),A.original17[f],false);
for(const s of["refine ⟨retained, ?_⟩","retained.2 k positiveK before i highExit count positive bounded walk nine","refine ⟨sameExit, data, ?_⟩"])has(tag("join."+s),main.body,s);
same(tag("raw_data.whole_parent_first"),fields(data.body)[0],key==="SUPPLIER"?"HighNineU11EarlierQOneData L W P J a r u v q h p g b c e f i s count":"HighNineU11TwelveData L W P J a r u v q h p g b c e f i s count");
same(tag("raw_data.guards"),norm(data.body).includes("u s = 11 → carry r (s + 1) = 0 → carry r s = 0"),true);
for(const f of["whole_high_Q9_exclusion","whole_U11_exclusion","count1_excluded","rho_one_modified","sigma_one_modified","raw_FirstGReturn_PostReturn","new_actual_wrapper","new_entry_minimality","imported_Q18_equality","fixed_i","new_occurrence","false_old_phase_cast"])same(tag("scope."+f),A.scope[f],false);
for(const f of["both_A1_10_retained","preceding_Q3_Q8_Q17_unchanged"])same(tag("scope."+f),A.scope[f],true);
same(tag("scope.actual_UV_in"),A.scope.current_UV_ordinary,[1,1]);same(tag("scope.actual_UV_out"),A.scope.outgoing_UV_ordinary,[1,0]);
same(tag("equations.source"),C.source,H.ident(src));same(tag("supply.source"),Y.selected,H.ident(src));same(tag("supply.API"),Y.api,H.ident(I[S.api]));
same(tag("history.source"),AH.selected_source,H.ident(src));same(tag("history.source_mutations"),AH.source_changes_after_publication,0);for(const f of["native","host","provider","ref","scalar_enumeration"])same(tag("history."+f),AH[f],0);
same(tag("author.report.total"),AP.total,S.author_total);same(tag("author.report.passed"),AP.passed,S.author_total);same(tag("author.report.failed"),AP.failed,0);same(tag("author.receipt"),AR.complete,H.ident(I[S.author_complete]));same(tag("author.members"),AC.members.length,S.member_count);
for(const m of AC.members)for(const f of["bytes","sha256","git_blob"])same(tag("author.member."+m.path+"."+f),H.ident(m.body)[f],m.identity[f]);
const replay=Function(I[S.author_checker]+";return check;")()(ai,am);same(tag("author.replay.byte_exact"),JSON.stringify(replay,null,2)+"\n",I[S.author_report]);
stageResults[key]={source:H.ident(src),public:inventory(pub),full:inventory(full),own:A.own_declarations.length,used:A.supplied_and_used_contracts.length,author:{total:replay.total,passed:replay.passed,byte_exact:JSON.stringify(replay,null,2)+"\n"===I[S.author_report]},candidate_changes:0};
}
const S=apiByStage.SUPPLIER,X=apiByStage.EXCLUSION,so=Object.fromEntries(S.own_declarations.map(d=>[d.name,d])),xo=Object.fromEntries(X.own_declarations.map(d=>[d.name,d])),sp=so.actual_u11_twelve_chronology.body,xp=xo.actual_u11_twelve_impossible.body;
const allByName=Object.fromEntries([...contracts.values()].map(d=>[d.name,d]));
same("system.current_owner",allByName.EightEntrySystem.owner,"32e190756b755826b57422246af4c528bd66edca");
same("older.first",fields(allByName.EightSeventeenOlderData.body)[0],"(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b)");
same("carry_data.first",fields(allByName.EightSeventeenCarryData.body)[0],"EightEntrySystem L W P a r u v q h p g");
for(const f of["Admissible L a","Admissible W r","Admissible W u","Admissible W v","carry a L = 1","carry r W = 0","carry u W = 0","carry v W = 0","W = L + 1","∀ i, i < W → nextColumns a L i = r i","∀ i, i < W → nextColumns r W i = u i","∀ i, i < W → nextColumns u W i = v i","∀ i, i < W → nextColumns v W i = q i"])has("system."+f,allByName.EightEntrySystem.body,f);
for(const s of[
"have savedProfile := profile","have savedHP := earlierHP","rcases old.1.1.1 with","have sNine : 9 ≤ s := by omega","have atN := before (i - 6) (by omega)","have beforeN : 3 + (i - 6) = s - 5 := by omega","have atD := before (i - 7) (by omega)","have beforeD : 3 + (i - 7) = s - 6 := by omega","have gN : g (s - 5) = 9 := atN.1.1.1","have gD : g (s - 6) = 9 := atD.1.1.1",
"u (s - 5) = 12 ∧ v (s - 5) = 6","r (s - 5) = 5 ∧ carry r (s - 5) = 1 ∧ carry r (W - (s - 5)) = 0",
"a (s - 6) = 4 + 9 * carry a (s - 5)","carry a (L - (s - 6)) = carry a (s - 5)",
"r (s - 6) + carry a (s - 5) ≤ 13 + carry a (s - 6)","r (s - 6) ≤ 14",
"q (s - 6) = 1 ∨ q (s - 6) = 9 ∨ q (s - 6) = 10",
"have uEleven : u (s - 6) = 11","have rFifteen : r (s - 6) = 15",
"have uTwelve : u (s - 6) = 12","have rSixteen : r (s - 6) = 16",
"have qDOne : q (s - 6) = 1","u (s - 6) = 9 ∧ v (s - 6) = 0",
"carry u (s - 6) = 1 ∧ carry v (s - 6) = 1","carry u (W - (s - 6)) = 1 ∧ carry v (W - (s - 6)) = 0",
"a (s - 7) = 5 + 9 * carry a (s - 6)","carry a (L - (s - 7)) = carry a (s - 6)",
"carry a (s - 5) = 0 ∧ carry a (s - 6) = 1","a (s - 6) = 4 ∧ a (s - 7) = 9",
"carry a (s - 7) = 1 ∧ carry a (L - (s - 7)) = 0",
"have hDBound : h (s - 6) ≤ 11","have trueUV : TrueUVAt W u v q (s - 6)",
"have rejoined : ReversedHNineAt W P q h p g u v (s - 6)",
"exact ⟨Or.inl hpDNine.1, hpDNine.2.1, atD, hDOut, hDInner, pDOut, pDInner, trueUV, Or.inl (Or.inl ⟨qDOne, qDOut, qDPorts.2⟩)⟩"
])has("supplier.evidence."+s,sp,s);
for(const [a,b]of[["have sNine","have atN"],["have sNine","have uN"],["have atN","have hN"],["have atD","have hD"],["have rDBound","have qDOne"],["have qDOne","have rDProfiles"],["have hDBound","have hpDNine"],["have trueUV","have rejoined"]])ordered("supplier.order."+a+"."+b,sp,a,b);
for(const s of[
"s - 5 + 1 = s - 4","s - 5 - 1 = s - 6","s - 6 + 1 = s - 5","s - 6 - 1 = s - 7","s - 7 + 1 = s - 6",
"W - 1 - (s - 4) = W - (s - 4 + 1)","W - 1 - (s - 5) = W - (s - 4)","W - 1 - (s - 6) = W - (s - 5)","W - 1 - (s - 7) = W - (s - 6)",
"L - 1 - (s - 6) = L - (s - 5)","L - 1 - (s - 7) = L - (s - 6)"
])has("supplier.index."+s,sp,s);
has("supplier.full_profile",so.HighNineU11TwelveAt.body,"HighNineU11ZeroEntranceAt L W P a r u v q h p g s ∧ HighNineU11EarlierQOneAt W P q h p g (s - 4) ∧ 9 ≤ s ∧ s + 1 < L");
has("supplier.main.same_constructor",so.high_nine_u11_twelve_from_older_history.body,"(i + 2 * count) i k count old before iSeven countOne rfl sameExit profile earlierHP qTwelve");
same("supplier.profile.top_fields",fields(so.HighNineU11TwelveAt.body).length,11);
same("supplier.core.arity",so.actual_u11_twelve_chronology.arity,29);same("exclusion.core.arity",xo.actual_u11_twelve_impossible.arity,14);
for(const s of[
"⟨_entrance, _earlierHP, sNine, room, _qTwelve, _atN, _aD, dUV, rModes, _hpN, hpD⟩",
"have ePositive : 0 < s - 7 := by omega","have zPositive : 0 < s - 8 := by omega",
"have qDPorts : carry q (s - 5) = 0 ∧ carry q (W - (s - 6)) = 0",
"rcases qActualModes with (one | ten) | (eight | seventeen)",
"have qE := folded_carry_transition q W (s - 7) (by omega) aq.2.2.2.1",
"rw [eNext, eQReflected, qDPorts.2] at qE",
"have qD := actual_growing_eq W q (s - 6) aq endQ (by omega) (by omega)",
"rw [dNext, dPrevious, mapQ (s - 6) (by omega), hNine, qOne, qDPorts.1, qDPorts.2] at qD",
"have qEModes : q (s - 7) = 8 ∨ q (s - 7) = 17",
"rw [eNext, mapU (s - 7) (by omega), uOrdinary, uReflected] at uE",
"rw [eNext, mapV (s - 7) (by omega), vOrdinary, vReflected] at vE",
"have uELarge : 16 ≤ u (s - 7)",
"have rDOrdinary : carry r (s - 6) = 1",
"rw [eNext, mapR (s - 7) (by omega), rDOrdinary] at rE",
"have rELarge : 17 ≤ r (s - 7)",
"have aZQuot := folded_carry_transition a L (s - 8) (by omega) aa.2.2.2.1",
"rw [zNext, zAReflected] at aZQuot",
"have aEEmitted := actual_growing_eq L a (s - 7) aa endA ePositive (by omega)",
"rw [eNext, ePrevious, mapA (s - 7) (by omega)] at aEEmitted",
"rw [aEValue, aEBack] at aEEmitted","rw [aEBack] at aZQuot",
"have rEUpper : r (s - 7) ≤ 15",
"rw [aDOrdinary, aENine, aEOrdinary, aEBack] at aEEmitted",
"have rEUpper : r (s - 7) ≤ 9"
])has("exclusion.evidence."+s,xp,s);
for(const [a,b]of[["have ePositive","have qD"],["have zPositive","have aZQuot"],["have qDPorts","have qE"],["have qEModes","have uE"],["have uELarge","have rE"],["have rDOrdinary","have rE :="],["have aZQuot","have aEEmitted"],["have rELarge","have rEUpper"]])ordered("exclusion.order."+a+"."+b,xp,a,b);
for(const s of["s - 6 + 1 = s - 5","s - 6 - 1 = s - 7","s - 7 + 1 = s - 6","s - 7 - 1 = s - 8","s - 8 + 1 = s - 7","W - 1 - (s - 7) = W - (s - 6)","L - 1 - (s - 8) = L - (s - 7)"])has("exclusion.index."+s,xp,s);
has("exclusion.public_guard",xo.HighNineU11NoTwelveData.body,"u s = 11 → carry r (s + 1) = 0 → carry r s = 0 → q (s - 5) ≠ 12");
has("exclusion.profile_reused",xo.high_nine_u11_no_twelve_from_older_history.body,"obtain ⟨_countOne, _iSeven, profile⟩ := data.2 eleven sigmaZero rhoZero twelve");
has("exclusion.system_reused",xo.high_nine_u11_no_twelve_from_older_history.body,"(i + 2 * count) old.1.1.1 profile");
const PP=M.parent_peer,PD=parse(PP.decision),PC=parse(PP.complete),PR=parse(PP.receipt);
same("parent_peer.status",PD.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent_peer.source",PD.selected.source,H.ident(I[M.stages.SUPPLIER.parent_source]));same("parent_peer.receipt",PR.complete,H.ident(I[PP.complete]));same("parent_peer.decision_ref",PC.decision,H.ident(I[PP.decision]));same("parent_peer.records",PC.records.length,10);for(const m of PC.records)for(const f of["bytes","sha256","git_blob"])same("parent_peer.record."+m.path+"."+f,H.ident(m.body)[f],m.identity[f]);
same("pending.supplier",S.construction.parent_peer_status,"PENDING_AGENT295_AT_CONSTRUCTION");same("pending.exclusion",X.construction.parent_peer_status,"PENDING_NOT_CLAIMED_AT_CONSTRUCTION");
const CM=parse("de121d2c9d1996d97206abdf2194f51455e36add"),CL=parse("807726961f7284268c8b93846fa47f34cc5dec54");
same("observer.original_count",CM.preserved.counts.full_reported,[456,4585,269]);same("observer.selected_count",CM.selected.counts.full_complete,[456,4585,264]);same("observer.terminal_count",CM.selected.counts.terminal_subset,258);same("observer.no_source_audit_changes",CM.source_audits_changed,false);
same("observer.generator.forward",I[CM.preserved.generator.git_blob].replace(CM.generator_one_span.before,()=>CM.generator_one_span.after),I[CM.selected.generator.git_blob]);
same("observer.generator.reverse",I[CM.selected.generator.git_blob].replace(CM.generator_one_span.after,()=>CM.generator_one_span.before),I[CM.preserved.generator.git_blob]);
same("observer.API.forward",I[CM.preserved.api.git_blob].replace(CM.api_one_span.before,()=>CM.api_one_span.after),I[CM.selected.api.git_blob]);
same("observer.API.reverse",I[CM.selected.api.git_blob].replace(CM.api_one_span.after,()=>CM.api_one_span.before),I[CM.preserved.api.git_blob]);
let correction=I[CL.original.checker.git_blob];for(const x of CL.edits){same("observer.checker_unique."+x.before,correction.split(x.before).length-1,1);correction=correction.replace(x.before,()=>x.after);}correction=correction.replace(CL.assertion_insert.before,()=>CL.assertion_insert.after);same("observer.checker_forward",correction,I[CL.selected.checker.git_blob]);
const oldReport=parse(CL.original.report.git_blob);same("observer.initial_report",[oldReport.total,oldReport.passed,oldReport.failed],[4599,4598,1]);same("observer.initial_failure",oldReport.records.filter(x=>!x.pass).map(x=>x.id),["observer.generator_forward"]);
const failed=checks.filter(x=>!x.pass);return{schema:"P196.Agent295.U11_Q12.INDEPENDENT_REPORT.v1",status:failed.length?"INDEPENDENT_SOURCE_DATA_FINDINGS":"PASS_INDEPENDENT_SOURCE_DATA_ONLY_UNCOMPILED",stages:stageResults,total:checks.length,passed:checks.length-failed.length,failed,checks,contracts:{distinct:contracts.size,stage_roles:219},inputs:M.inputs.length,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};