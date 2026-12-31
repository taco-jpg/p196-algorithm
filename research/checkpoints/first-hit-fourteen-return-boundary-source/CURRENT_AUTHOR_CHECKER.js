function reviewFourteenBoundary(I){
const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
const nat=Function(T.explicit_nat_binders.text+";return nat;")();
const aliases=Function("return ("+T.zero_argument_alias.text+");")();
const norm=R.normalizer(T.definitions),N=a=>norm(nat(aliases(a)));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
function ck(id,pass){checks.push({id,pass:!!pass});}
function decl(text,n){return R.declaration(text,n);}
function sub(a,n,v){if(!Array.isArray(a))return a;if(a[0]==="id"&&a[1]===n)return v;if(a[0]==="bind"&&a[2]===n)return[a[0],a[1],a[2],sub(a[3],n,v),a[4]];return a.map(x=>Array.isArray(x)?sub(x,n,v):x);}
function fields(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...fields(a[3])]:[a];}
const S=I.source,A=I.audit;
ck("source_pin",eq(I.fingerprint(S),T.source));ck("audit_pin",eq(I.fingerprint(A),T.audit));
ck("exact_imports",eq(S.match(/^import .*$/gm),["import Actual196FirstHitElevenFourteenThirdCore","import OneEightLow111FirstHitHeadElevenSmallPrefixCore"]));
ck("audit_import",/^import Actual196FirstHitFourteenReturnBoundaryCore\n/.test(A));
ck("public_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(s=>s.split(/\s+/)[1]),T.interfaces.map(v=>v.name)));
ck("literal_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(s=>s.split(/\s+/)[1]),T.interfaces.map(v=>v.literal)));
let so=[],ao=[];
for(const x of T.interfaces){
const s=decl(S,x.name),a=decl(A,x.literal);
ck(x.name+".arity",s.groups.length===x.arity&&a.groups.length===x.arity);
s.groups.forEach((g,i)=>ck(x.name+".binder."+i,g.name===a.groups[i].name&&eq(N(g.ast),N(a.groups[i].ast))));
ck(x.name+".full_result",eq(N(s.resultAst),N(a.resultAst)));
ck(x.name+".application",a.body==="by\n  exact Direct196Nongrowth.FirstHitFourteenReturnBoundary."+x.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
so.push("#check Direct196Nongrowth.FirstHitFourteenReturnBoundary."+x.name,"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundary."+x.name);
ao.push("#check Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit."+x.literal,"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit."+x.literal);
}
ck("source_outputs",eq(S.match(/^#(?:check|print axioms) .*$/gm),so));
ck("audit_outputs",eq(A.match(/^#(?:check|print axioms) .*$/gm),ao));
ck("no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
ck("options",eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
ck("definition_counts",Object.keys(T.definitions).length===45&&T.reached.length===42);
for(const n of T.new_definition_names){const d=R.defFrom(S,n);ck("new_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}

const selected=decl(S,T.interfaces[0].name),p=decl(I.fourteen,"same_selected_fourteen_return_third_nine"),sm=decl(I.small,"same_profiled_head_eleven_small_prefix");
ck("whole_fourteen_parent",eq(N(sub(p.resultAst,"k",["num","3"])),N(R.parse("FourteenSelectedData t L W d e g"))));
ck("same_nine_caller",eq(selected.groups.map(g=>N(g.ast)),sm.groups.map(g=>N(g.ast))));
ck("whole_small_parent",eq(N(R.defFrom(S,"FourteenProfiledBoundary").ast[2]),N(R.parse("HeadElevenProfiledSmallPrefix t L W d e g"))));
let old=sub(R.defFrom(I.fourteen,"FourteenReturnThirdData").ast,"k",["num","3"]),now=R.defFrom(S,"FourteenFirstHighData").ast;
ck("same_existential_names",old[0]==="bind"&&now[0]==="bind"&&old[1]==="∃"&&now[1]==="∃"&&old[2]===now[2]&&old[4][2]===now[4][2]);
const oldFields=fields(old[4][4]),newFields=fields(now[4][4]);
ck("complete_ten_temporal_fields",oldFields.length===10&&newFields.length===11&&oldFields.every((a,i)=>eq(N(a),N(newFields[i]))));
ck("same_selected_witness_proof",selected.body.includes("have chosen := temporal.2 rfl head")&&selected.body.includes("refine ⟨r,count,time,entry,heads,edges,width,atMostOne,first,"));
ck("actual_run_projection",selected.body.includes("profile.profiled.run incoming grow"));
ck("same_actual_B_map",selected.body.includes("have fullMap := boundary.1.2.2.2.2.1")&&selected.body.includes("rw [fullMap b firstB.1]")&&selected.body.includes("rw [←fullMap 3 roomL]"));
ck("all_room_internal",selected.body.includes("Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 3<4) large) firstB.1")&&selected.body.includes("Nat.lt_trans (by decide : 1<3) roomL")&&selected.body.includes("Nat.lt_trans (by decide : 2<3) roomL"));
ck("no_public_omega",T.interfaces.every(x=>!/\bomega\b/.test(decl(S,x.name).body)));
ck("whole_global_parent",eq(N(R.defFrom(S,"FullFourteenProfiledBoundaryCases").ast[2]),N(R.parse("FullHeadElevenSmallPrefixCases t L d"))));
const physical=decl(S,"physical_nine_nine_first_high").body;
ck("b_two_actual_third",physical.includes("boundary.2.2.1 equal")&&physical.includes("rw [third] at thirdCases"));
ck("carry_from_alignment",physical.includes("(alignment 1 (by omega)).symm.trans lowTwo"));
ck("two_reflected_transitions",physical.includes("folded_carry_transition Q W 1 roomOne")&&physical.includes("folded_carry_transition Q W 2 roomTwo"));
ck("three_actual_emissions",[1,2,3].every(i=>physical.includes("folded_emission_overflow Q W "+i+" ")));
ck("three_actual_delays",[0,1,2].every(i=>physical.includes("folded_delay_update Q W "+i+" ")));
ck("b_three_actual_high",physical.includes("simpa only [equal] using bCases")&&physical.includes("rcases alternatives with ten | eleven | twelve <;> omega"));
ck("clear_large_context",physical.includes("clear boundary")&&physical.includes("clear _positive _headEquation _headMask _headCases _prefixes _balances")&&physical.includes("clear alignment"));
ck("no_redundant_rfl",!/\brw\s*\[[\s\S]*?\]\s*\n\s*rfl\b/.test(physical));
for(const n of ["GrowingSmallPrefix","GrowingProfiledSmallPrefix","HeadElevenSmallBoundary","HeadElevenProfiledSmallPrefix"]){ck("parent_definition."+n,eq(nat(R.defFrom(n.startsWith("Growing")?I.growing:I.small,n).ast),T.definitions[n].ast));}
ck("nominal_run_projection",I.nominal.structures.FullProfiledRun.raw.includes("profiled : ProfiledRun t L k d e")&&I.nominal.structures.ProfiledRun.raw.includes("run : NongrowthRun t L k d e"));
let forward=I.draft,back=S;
for(const g of I.delta.groups){ck("forward_unique."+g.label,forward.split(g.before).length===2);forward=forward.replace(g.before,g.after);}
for(const g of [...I.delta.groups].reverse()){ck("inverse_unique."+g.label,back.split(g.after).length===2);back=back.replace(g.after,g.before);}
ck("whole_forward",forward===S);ck("whole_inverse",back===I.draft);
ck("unchanged_public_headers",T.interfaces.every(x=>decl(I.draft,x.name).header===decl(S,x.name).header));
return{schema:"p196-current-author-comparisons-v1",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
}
