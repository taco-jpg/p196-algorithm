function checkActualMatchedNext63Source(I,U){
const C=[],req=(name,pass)=>C.push({name,pass:!!pass});
const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===b.computed_git_blob;
const get=r=>I.pool[I.roles[r]].body;
const S=get("source"),A=get("audit"),D=get("donor_source");
const read=Function(get("declaration_reader")+";return declaration;")();
const d=read(S,I.endpoint),p=read(D,"actual_high_seventeen_zero_a9_v_nine_exceptional_next"),r=read(get("raw63_source"),"three_growing_zero_following_a9_v_nine_exceptional_matched_next");
const terms=Function("return ("+I.argument_tokenizer_source+");")(),trans=Function("return ("+I.literal_transport_source+");")();
const ws=s=>s.replace(/\s+/g," ").trim();
for(const[g,v]of Object.entries(I.pool))req("whole body "+g,eq(id(v.body),v.record)&&v.record.computed_git_blob===g);
req("fixed source",id(S).computed_git_blob==="75a67a7479381054f66143667c50d9c9f7a65dd8");
req("fixed audit",id(A).computed_git_blob==="38be1fe7a970721f3c4dc1310c0e4666681731c4");
req("original named header",d.header===p.header&&d.args.length===7);
const mark="v 11=9 → q 14=9 →\n    ",at=p.result.indexOf(mark),prefix=p.result.slice(0,at+mark.length),oldResult=p.result.slice(at+mark.length);
req("whole old result and conditional raw63",d.result===prefix+"("+oldResult+") ∧\n    (s 14=0 → s 15=9 →\n    "+trans(r.result)+")");
const M=I.operand_map;
req("13 frame and explicit15/17 application counts",M.frame_arguments===13&&M.outer_branch_arguments===2&&M.nested_branch_arguments===2&&M.full_top_level_arguments_before_result_conjunction===15&&M.complete_nested_application_arguments===17);
req("six exact imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(M.direct_source_imports.map(x=>"import "+x.module)));
req("one public theorem",(S.match(/^theorem /gm)||[]).length===1);
req("six private helpers",(S.match(/^private theorem /gm)||[]).length===6);
for(const n of M.copied_helpers){const a=read(S,n),b=read(D,n);req("literal helper "+n,a.type===b.type&&a.proof===b.proof);}
const q61="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next";
const q63="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalMatchedNext.three_growing_zero_following_a9_v_nine_exceptional_matched_next";
const cp=p.proof.lastIndexOf("  exact\n    "+q61),cd=d.proof.lastIndexOf("  have hPrior :=\n    "+q61);
req("literal complete frame carryS12 and guards prefix",cp>=0&&cd>=0&&p.proof.slice(0,cp)===d.proof.slice(0,cd));
const pa=terms(p.proof.slice(p.proof.indexOf(q61)+q61.length));
const a61=terms(d.proof.slice(d.proof.indexOf(q61)+q61.length,d.proof.indexOf("\n  refine ⟨hPrior, ?_⟩")));
const a63=terms(d.proof.slice(d.proof.indexOf(q63)+q63.length));
req("one call each raw61/raw63",d.proof.split(q61).length===2&&d.proof.split(q63).length===2);
req("literal raw61 operands",pa.length===61&&JSON.stringify(a61)===JSON.stringify(pa));
req("all63 literal operands",a63.length===63&&JSON.stringify(a63)===JSON.stringify(pa.concat(["hSHZero","hSKNine"])));
req("complete63 operand map",M.raw63_call.length===63&&M.raw63_call.every((v,k)=>v.position===k+1&&v.raw_name===r.args[k]&&v.actual_operand===a63[k]));
req("retained first conjunction before two new arrows",d.proof.includes("refine ⟨hPrior, ?_⟩\n  intro hSHZero hSKNine"));
req("no public solver or proof bypass",!/\b(?:omega|unfold|induction|sorry|admit|native_decide)\b/.test(d.proof)&&!/\b(?:axiom|unsafe|sorry|admit)\b/.test(S));
req("guards13/14/15 internal",["hGuards 13 hGuardRoom13","hGuards 14 hGuardRoom14","hGuards 15 hGuardRoom15"].every(x=>d.proof.includes(x)));
req("no added guard16 or caller guard",!d.header.includes("DoubleLowGuard")&&!d.proof.includes("hGuards 16"));
req("raw SAME ff W10",a63[0]==="ff"&&a63[4]==="W"&&a63[5]==="10"&&d.proof.includes("let ff := columnSum f W"));
req("same N=W+3 and N+1",d.proof.includes("let N := W+3")&&d.proof.includes("let v := nextColumns s (N+1)"));

const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index),doc=A.indexOf("\n/-- The nested matched branch");
req("two complete audit examples",starts.length===2&&doc>starts[0]&&doc<starts[1]);
const ex1=read(A.slice(starts[0],doc).replace(/^example/,"theorem __audit"),"__audit");
const ex2=read(A.slice(starts[1]).replace(/^example/,"theorem __audit"),"__audit");
req("full audit exact type",ex1.type===d.type);
req("branch audit exact type",ex2.type===p.header+" :\n    "+prefix+"s 14=0 → s 15=9 →\n    "+trans(r.result));
const qualified=I.module+"."+I.endpoint,frame="t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11";
req("first full13 term application",ws(ex1.proof)==="intro hPal hF7 hF8 hF9 hF10 hF11 exact "+qualified+" "+frame);
req("second complete17 branch application",ws(ex2.proof)==="intro hPal hF7 hF8 hF9 hF10 hF11 dsimp only intro hVNine hQExceptional hSHZero hSKNine exact ("+qualified+" "+frame+" hVNine hQExceptional).2 hSHZero hSKNine");
req("one exact audit import",JSON.stringify(A.match(/^import .+$/gm))===JSON.stringify(["import "+I.module]));
req("source and audit query exact theorem",(S.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+I.endpoint&&(A.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+qualified);
req("both E16/A16 alternatives",d.result.includes("e 16=7 ∧ a 16=10")&&d.result.includes("e 16=16 ∧ a 16=9"));
req("all four F16 equations",["ff 16+5=a 16","ff 16=a 16+4","ff 16+7=a 16","ff 16=a 16+2"].every(x=>d.result.includes(x)));
req("17<W derived only in result",d.result.includes("17<W")&&!d.header.includes("17<W"));
req("no convenience actual wrapper import",!(S.match(/^import .+$/gm)||[]).some(x=>/Exhaustive|ActualA9VNineExceptionalNext$/.test(x)));
const V=I.inverse;
for(const[g,v]of Object.entries(V.pool))req("whole construction body "+g,eq(id(v.body),v.record)&&v.record.computed_git_blob===g);
for(const p of V.donor_adaptations){
 let b=V.pool[p.before.computed_git_blob].body;
 for(const s of p.stages){req("forward "+p.role+" "+s.label,eq(id(b),s.before_record)&&b.slice(s.position,s.position+s.removed.length)===s.removed);b=b.slice(0,s.position)+s.inserted+b.slice(s.position+s.removed.length);}
 req("complete forward "+p.role,eq(id(b),p.after));
 for(const s of p.inverse_stages){req("reverse "+p.role+" "+s.label,eq(id(b),s.before_record)&&b.slice(s.position,s.position+s.removed.length)===s.removed);b=b.slice(0,s.position)+s.inserted+b.slice(s.position+s.removed.length);}
 req("complete donor recovery "+p.role,b===V.pool[p.before.computed_git_blob].body&&eq(id(b),p.before));
}
for(const p of V.creation_pairs){const s=p.stages[0];req("exact create/delete "+p.role,p.before===null&&p.stages.length===1&&s.position===0&&s.before===""&&eq(id(s.after),p.after)&&p.inverse.expected_body===s.after&&eq(p.inverse.expected_record,p.after));}
req("two creations and fifteen donor spans",V.creation_pairs.length===2&&V.donor_adaptations.length===2&&V.donor_adaptations.reduce((n,p)=>n+p.stages.length,0)===15&&V.counts.pooled_bodies===Object.keys(V.pool).length);
req("selected extracted Forward",I.roles.frame_forward==="f8b2e52e616d32cd71439a7c6c9f443739cb92e7");
req("selected extracted Actual",I.roles.frame_actual==="13941813ec5ff023405babe9fa4880b171cf7652");
req("selected corrected frame audit",I.roles.frame_actual_audit==="7cb8963063b429708e5ab118d5148dc06215aae9");
req("selected closed raw63",I.roles.raw63_source==="64c37cf18a964245425b2cdfebd36ccc9705c847"&&I.roles.raw63_audit==="b346477591c3f364ee3874bfa9d21c1c28915ed7");
req("closed source peer raw63",JSON.parse(get("raw63_peer_review")).status==="PASS_INDEPENDENT_SOURCE118_MANUAL17_NATIVE_UNRUN");
req("source only current result",I.native_result===null&&I.object===null&&I.observed_axioms===null);
return {schema:"p196-actual13-v9-matched-next63-source-comparisons-v1",status:C.every(x=>x.pass)?"PASS_SOURCE_ONLY":"SOURCE_COMPARISON_FAILURE",checks:C,check_count:C.length,failed:C.filter(x=>!x.pass),native_invocations:0,old_gate_replays:0};
}