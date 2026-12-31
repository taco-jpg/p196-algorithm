function reviewLateZero(I){
const T=I.types,R=Function(T.reader.text+";return makeTypeReader();")();
const nat=Function(T.explicit_nat_binders.text+";return nat;")(),alias=Function("return ("+T.zero_argument_alias.text+");")(),normal=R.normalizer(T.definitions),N=a=>normal(nat(alias(a)));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
function ck(id,pass){checks.push({id,pass:!!pass});}
const S=I.source,A=I.audit,decl=(s,n)=>R.declaration(s,n);
function apiHeader(raw,name){
const text=R.strip(raw),re=new RegExp("(?:^|\\n)((?:private )?theorem\\s+"+name+"\\b)"),m=re.exec(text);
if(!m)throw Error("missing API "+name);
const start=m.index+(m[0][0]==="\n"?1:0),end=text.indexOf(":=",start);
if(end<0)throw Error("missing API body "+name);
return text.slice(start,end);
}
function ands(a){return a[0]==="op"&&a[1]==="∧"?[a[2],...ands(a[3])]:[a];}
ck("source_pin",eq(I.fingerprint(S),T.source));ck("audit_pin",eq(I.fingerprint(A),T.audit));
ck("source_imports",eq(S.match(/^import .*$/gm),["import OneEightLow111FirstHitHeadElevenZeroRunAncestryCore","import P196.Direct196Overflow.ZeroGapAFirstHit","import Lean.PrivateName"]));
ck("audit_import",/^import OneEightLow111FirstHitHeadElevenZeroRunLateCore\n/.test(A));
ck("public_inventory",eq((S.match(/^theorem\s+\w+/gm)||[]).map(s=>s.split(/\s+/)[1]),T.interfaces.map(x=>x.name)));
ck("literal_inventory",eq((A.match(/^theorem\s+\w+/gm)||[]).map(s=>s.split(/\s+/)[1]),T.interfaces.map(x=>x.literal)));
let so=[],ao=[];
for(const x of T.interfaces){
const s=decl(S,x.name),a=decl(A,x.literal);
ck(x.name+".arity",s.groups.length===x.arity&&a.groups.length===x.arity);
s.groups.forEach((g,i)=>ck(x.name+".binder."+i,g.name===a.groups[i].name&&eq(N(g.ast),N(a.groups[i].ast))));
ck(x.name+".result",eq(N(s.resultAst),N(a.resultAst)));
ck(x.name+".application",a.body==="by\n  exact P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLate."+x.name+(s.groups.length?" "+s.groups.map(g=>g.name).join(" "):""));
so.push("#check P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLate."+x.name,"#print axioms P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLate."+x.name);
ao.push("#check P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLateLiteralAudit."+x.literal,"#print axioms P196.Research.OneEightLow111FirstHitHeadElevenZeroRunLateLiteralAudit."+x.literal);
}
ck("source_outputs",eq(S.match(/^#(?:check|print axioms) .*$/gm),so));ck("audit_outputs",eq(A.match(/^#(?:check|print axioms) .*$/gm),ao));
ck("no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^(?:axiom|opaque)\s/m.test(R.strip(S)+"\n"+R.strip(A)));
ck("no_recomputed_kernel_table",!/\bdecide\s*\+kernel\b|(?:noPred2|ovPred2|prefixPredecessors|overflowPred)\s/.test(R.strip(S)));
ck("same_options",eq(S.match(/^set_option .*$/gm),A.match(/^set_option .*$/gm)));
ck("type_map_counts",Object.keys(T.definitions).length===39&&T.reached.length===36);
for(const n of T.new_definition_names){const d=R.defFrom(S,n);ck("new_definition."+n,eq(d.params,T.definitions[n].params)&&eq(nat(d.ast),T.definitions[n].ast));}
const actual=decl(S,T.interfaces[0].name),parentActual=decl(I.parent,"actual_unfinished_zero_run_ancestry");
ck("same_original_eight_inputs",eq(actual.groups.slice(0,8).map(g=>N(g.ast)),parentActual.groups.map(g=>N(g.ast))));
ck("late_actual_guard",actual.groups[8].name==="late"&&eq(N(actual.groups[8].ast),N(R.parse("102≤t"))));
ck("no_earlier_palindrome_guard",eq(N(actual.groups[9].ast),N(R.parse("∀ s : Nat, s≤t → Palindrome (orbit 196 s) → False"))));
ck("whole_original_actual_parent",eq(N(R.defFrom(S,"ActualLateZeroRunAncestry").ast[2]),N(R.parse("ActualZeroRunAncestry t W m d"))));

const oldTop=ands(R.defFrom(I.parent,"ActualZeroRunAncestry").ast),newTop=ands(R.defFrom(S,"LateZeroRunData").ast);
ck("retained_time_and_room",oldTop.length===3&&newTop.length===3&&eq(N(oldTop[0]),N(newTop[0]))&&eq(N(oldTop[1]),N(newTop[1])));
const oe=oldTop[2],ne=newTop[2];
ck("same_e_f_binders",oe[0]==="bind"&&ne[0]==="bind"&&oe[1]==="∃"&&ne[1]==="∃"&&oe[2]===ne[2]&&oe[4][2]===ne[4][2]&&eq(oe[3],ne[3])&&eq(oe[4][3],ne[4][3]));
const oldFields=ands(oe[4][4]),newFields=ands(ne[4][4]);
ck("all_twelve_old_fields",oldFields.length===12&&newFields.length===13&&oldFields.every((x,i)=>eq(N(x),N(newFields[i]))));
ck("strengthened_rows_exact",eq(N(newFields[12]),N(R.parse("(wordPrefix (columnSum f (W-1)) (m+3)=EarlierRunWord 14 0 m ∧ 2*m+9≤W) ∨ wordPrefix (columnSum f (W-1)) (m+3)=EarlierRunWord 14 9 m"))));
ck("same_chosen_predecessors",actual.body.includes("obtain ⟨time,room,e,f,eCanonical,fCanonical,eFlat,fGrow,eHead,fHead,")&&actual.body.includes("exact ⟨time,room,e,f,eCanonical,fCanonical,eFlat,fGrow,eHead,fHead,")&&actual.body.includes("ePrefix,rows,eWidth,fWidth,firstMap,secondMap,remaining"));
const global=decl(S,T.interfaces[1].name),oldGlobal=decl(I.parent,"first_hit_full_head_eleven_zero_run_cases");
ck("unchanged_global_seven_caller",eq(global.groups.map(g=>N(g.ast)),oldGlobal.groups.map(g=>N(g.ast))));
ck("whole_global_parent",eq(N(R.defFrom(S,"FullHeadElevenLateZeroRunCases").ast[2]),N(R.parse("FullHeadElevenZeroRunCases t L d"))));
ck("global_late_derived",global.body.includes("(selected_three_late t ht) earlierFirst"));
ck("global_first_transported",global.body.includes("Nat.le_trans before (Nat.sub_le _ _)"));
ck("global_same_universal_window",global.body.includes("intro W g _e incoming _grow _profile m positive fit pattern")&&global.body.includes("(t-3) W m g incoming positive fit pattern"));
ck("public_proofs_have_no_omega",T.interfaces.every(x=>!/\bomega\b/.test(decl(S,x.name).body)));
const exclude=decl(S,"late_zero_five_prefix_impossible").body,half=decl(S,"even_half_prefix_complete").body,width=decl(S,"earlier_zero_first_hit_width").body;
ck("exact_private_module",S.includes(String.fromCharCode(96)+"P196.Direct196Overflow.ZeroGapAFull\n    "+String.fromCharCode(96)+"Direct196Overflow.ZeroGapAFull.excluded_zeroFive"));
ck("existing_W3_membership",exclude.includes("Direct196Overflow.ForwardPrefix.late_prefix_mem\n    t J f canonical late"));
ck("same_actual_three_prefix",exclude.includes("projection.symm.trans (taken.trans (by rfl))")&&exclude.includes("wordPrefix (columnSum f J) 3=[14,5,0]"));
ck("existing_exclusion_only",exclude.includes("rw [firstThree,retainedExcludedZeroFive] at member")&&exclude.includes("exact Bool.false_ne_true member"));
ck("prefix_parity_uses_original_word",decl(S,"earlier_zero_prefix_even").body.includes("EarlierRunWord,List.mem_cons,List.mem_replicate")&&decl(S,"earlier_zero_prefix_even").body.includes("Direct196Overflow.ZeroGapBWhole.prefix_value"));
ck("reflection_or_centre",half.includes("by_cases left : i<n")&&half.includes("by_cases right : J-1-i<n")&&half.includes("admissible.2.2.2.1 i inside")&&half.includes("admissible.2.2.2.2 i inside centre"));
ck("correct_half_cover",decl(S,"even_half_prefix_complete").header.includes("J≤2*n+1")&&width.includes("W-1≤2*(m+3)+1"));
ck("actual_even_supplier",width.includes("Direct196Overflow.ZeroGapAFirstHit.actual_even_high_head_palindrome\n      (t-2) (W-1) f positiveTime canonical even high"));
ck("same_first_hit_contradiction",width.includes("first (t-2) (Nat.sub_le _ _) palindrome"));
ck("positive_time_derived",width.includes("previous_two_late t late"));
ck("existing_AllEven_definition",I.even.includes("def AllEven (q : Nat → Nat) (L : Nat) : Prop :=\n  ∀ i, i < L → q i % 2 = 0"));
for(const api of I.apis)ck("original_API."+api.name,apiHeader(I[api.input],api.name)===api.header);
let f=I.before,b=S;
for(const [index,g] of I.delta.groups.entries()){ck("delta_forward_unique."+index,f.split(g.before).length===2);f=f.replace(g.before,g.after);}
for(const [index,g] of [...I.delta.groups].reverse().entries()){ck("delta_inverse_unique."+index,b.split(g.after).length===2);b=b.replace(g.after,g.before);}
ck("whole_forward",f===S);ck("whole_inverse",b===I.before);
ck("public_headers_unchanged",T.interfaces.every(x=>decl(I.before,x.name).header===decl(S,x.name).header));
return{schema:"p196-current-author-comparisons-v1",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}
