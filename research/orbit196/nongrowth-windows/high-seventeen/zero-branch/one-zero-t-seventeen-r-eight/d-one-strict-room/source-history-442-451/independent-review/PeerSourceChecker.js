function reviewD1StrictRoom433(I,U){
 const A=I.author_input,C=[],P=A.pool,R=A.roles;
 const norm=s=>shape.unwrap(s).replace(/\s+/g,"");
 const rec=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
 const same=(a,b)=>JSON.stringify(rec(a))===JSON.stringify(rec(b));
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const req=(name,pass,detail=null)=>C.push({name,pass:!!pass,detail});
 const body=r=>P[R[r]].body;
 const parse=Function(body("parser")+";return parseDH16Declaration;")();
 const shape=Function(body("shape")+";return {unwrap,topParts};")();
 function atoms(s){const out=[];let st=-1,stack=[];const close={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<s.length;k++){const c=s[k];if(st<0){if(/\s/.test(c))continue;st=k;}if("([{⟨".includes(c))stack.push(c);else if(close[c]&&stack.pop()!==close[c])throw Error("operand brackets");if(stack.length===0&&/\s/.test(c)){out.push(s.slice(st,k));st=-1;}}if(stack.length)throw Error("operand termination");if(st>=0)out.push(s.slice(st));return out;}
 req("input schema",I.schema==="p196-currentgaps433-d1-strict-room-independent-input-v1");
 req("whole99 pool",Object.keys(P).length===99&&A.whole_body_count===99);
 for(const [sha,w] of Object.entries(P)){const r=id(w.body);req("whole "+sha,r.computed_git_blob===sha&&same(r,w.record),rec(r));}
 for(const [r,pin] of Object.entries(I.fixed_roles))req("fixed "+r,R[r]===pin&&!!P[pin],pin);
 for(const r of ["author_index","author_review","author_checks","author_intent"]){const w=I[r];req("whole "+r,same(id(w.body),w.record),w.record);}
 const AR=JSON.parse(I.author_review.body);
 req("author190 retained",AR.source_comparison.first_pass===190&&AR.source_comparison.failed===0&&AR.source_comparison.invocations===1&&same(AR.source_comparison.result,I.author_checks.record));
 req("source-only",A.native_result===null&&A.object===null&&A.observed_axioms===null);
 const source=body("source"),audit=body("audit"),p=parse(source,A.endpoint),parent=parse(body("parent_source"),A.parent_endpoint);
 req("original63 binder list",p.args.length===63&&JSON.stringify(p.args)===JSON.stringify(parent.args));
 req("literal63 header",p.header===parent.header);
 const top=shape.topParts(p.result,"∧"),ptop=shape.topParts(parent.result,"∧");
 req("parent plus new condition",top.length===2);
 req("whole parent",norm(top[0])===norm(parent.result));
 const cond=shape.topParts(top[1],"→"),prior=shape.topParts(ptop[1],"→"),fields=shape.topParts(prior[4],"∧");
 req("four identical returned inlets",cond.length===5&&prior.length===5&&cond.slice(0,4).every((s,k)=>norm(s)===norm(prior[k])));
 req("strict consequence only",norm(cond[4])==="i+9<L");
 req("parent weak bound",norm(fields[0])==="i+9≤L");
 req("ninth A-Y group",norm(fields[8])===norm("((a (i+9)=4 ∧ carry a (i+10)=0 ∧ backCarry a (L+1) (i+9)=0) ∨ (a (i+9)=13 ∧ carry a (i+10)=1 ∧ backCarry a (L+1) (i+9)=1))"));
 req("correct A-Y projection",p.proof.includes("have hAYCases := hNext.2.2.2.2.2.2.2.2.1"));
 req("four parent conditions applied",p.proof.includes("have hNext := hWhole.2 hDT hRT hGuardT hDX"));
 const fq=A.parent_module+"."+A.parent_endpoint,at=p.proof.indexOf(fq),end=p.proof.indexOf("\n  refine ⟨hWhole",at);
 req("literal parent63 call",JSON.stringify(atoms(p.proof.slice(at+fq.length,end)))===JSON.stringify(p.args));
 req("parent retained first",p.proof.includes("refine ⟨hWhole, ?_⟩"));
 const lead=parse(body("leading_source"),"three_growing_leading_columns"),lfq="P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns";
 const la=p.proof.indexOf(lfq),le=p.proof.indexOf("\n  have hAYCases",la);
 req("exact leading12 interface",JSON.stringify(lead.args)===JSON.stringify(["f","a","e","L","hf","ha","he","hFG","hAG","hEG","hFA","hAE"]));
 req("literal leading12 call",JSON.stringify(atoms(p.proof.slice(la+lfq.length,le)))===JSON.stringify(lead.args));
 req("leading A0nine projection",norm(shape.topParts(lead.result,"∧")[1])==="a0=9");
 req("leading maps exact widths",norm(lead.header).includes(norm("(hFA : ∀ j, j<L → nextColumns f L j=a j)"))&&norm(lead.header).includes(norm("(hAE : ∀ j, j<L+1 → nextColumns a (L+1) j=e j)")));
 const last=parse(source,"admissible_last"),donor=parse(body("copy_donor"),"admissible_last");
 req("literal symmetry helper",last.declaration===donor.declaration);
 req("last-column type",norm(last.type)===norm("(a : Nat → Nat) (L : Nat) (ha : Admissible (L+1) a) : a L=a 0"));
 req("symmetry field and valid endpoint",last.proof.includes("ha.2.2.2.1 L (Nat.lt_succ_self L)")&&last.proof.includes("simpa only [Nat.add_sub_cancel,Nat.sub_self] using h"));
 const foundation=P[I.foundation_pin].body,ds=foundation.indexOf("def Admissible"),de=foundation.indexOf("\n\n",ds);
 req("Foundation symmetry field order",norm(foundation.slice(ds,de))===norm("def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 const non=parse(source,"small_four_thirteen_not_nine"),strict=parse(source,"small_strict_room");
 req("one-Nat nonnine helper",JSON.stringify(non.args)==='["x","h"]'&&norm(non.type)===norm("(x : Nat) (h : x=4 ∨ x=13) : x≠9")&&norm(non.proof)==="byomega");
 req("two-Nat strict helper",JSON.stringify(strict.args)==='["j","L","hLe","hNe"]'&&norm(strict.type)===norm("(j L : Nat) (hLe : j≤L) (hNe : j≠L) : j<L")&&norm(strict.proof)==="byomega");
 req("both A alternatives",p.proof.includes("rcases hAYCases with hFour | hThirteen")&&p.proof.includes("exact Or.inl hFour.1")&&p.proof.includes("exact Or.inr hThirteen.1"));
 req("boundary equality orientation",norm(p.proof).includes(norm("hAYNotNine ((congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1))")));
 req("strict result from weak bound",p.proof.trim().endsWith("exact small_strict_room (i+9) L hNext.1 hYNotLast"));
 req("no public solver/new column equation",!/\b(omega|simp_all|unfold|column_equation|growing_balance|next_column_overflow)\b/.test(p.proof));
 req("two exact imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import "+A.parent_module,"import P196.Direct196Nongrowth.GrowingLeadingColumns"]));
 req("three private and one public declarations",(source.match(/^private theorem \w+/gm)||[]).length===3&&(source.match(/^theorem \w+/gm)||[]).length===1);
 for(const o of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])req("option "+o,source.includes(o)&&body("parent_source").includes(o));
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
 req("five full imported examples",starts.length===5);
 for(let k=0;k<starts.length;k++){const name="strict_peer_audit_"+k,segment=audit.slice(starts[k],starts[k+1]??audit.length).replace(/^example\b/,"theorem "+name),a=parse(segment,name);
 req("audit arity "+(63+k),a.args.length===63+k&&JSON.stringify(a.args.slice(0,63))===JSON.stringify(p.args));
 req("audit original header "+(63+k),norm(a.header).startsWith(norm(p.header)));
 req("audit complete type "+(63+k),norm(a.result)===norm(k===0?p.result:cond.slice(k).join(" → ")));
 const afq=A.module+"."+A.endpoint,pos=a.proof.indexOf(afq),boundary=k?a.proof.indexOf(").2",pos):a.proof.length;
 req("audit63 operands "+(63+k),JSON.stringify(atoms(a.proof.slice(pos+afq.length,boundary)))===JSON.stringify(p.args));
 if(k)req("audit conditional application "+(63+k),a.proof.slice(boundary).trim()===").2 "+["hDT","hRT","hGuardT","hDX"].slice(0,k).join(" "));}
 req("qualified imported axiom query",audit.includes("#print axioms "+A.module+"."+A.endpoint));
 req("audit import",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import "+A.module]));
 const inv=JSON.parse(body("inverse"));
 req("inverse2/3/3/4",inv.counts.pairs===2&&inv.counts.stages===3&&inv.counts.positions===3&&inv.counts.whole_bodies===4);
 for(const [sha,w] of Object.entries(inv.pool)){const r=id(w.body);req("inverse whole "+sha,r.computed_git_blob===sha&&same(r,w.record));}
 for(const pair of inv.pairs){let forward=inv.pool[pair.before.computed_git_blob].body;
 for(const stage of pair.stages){req(pair.role+" "+stage.name+" before",same(id(forward),stage.before));let shift=0;
 for(const x of stage.positions){const off=x.before_start+shift;req(pair.role+" "+stage.name+" removed",forward.slice(off,off+x.removed.length)===x.removed);forward=forward.slice(0,off)+x.inserted+forward.slice(off+x.removed.length);shift+=x.inserted.length-x.removed.length;}
 req(pair.role+" "+stage.name+" after",same(id(forward),stage.after)&&forward===inv.pool[stage.after.computed_git_blob].body);}
 req(pair.role+" final exact",same(id(forward),pair.after)&&forward===body(pair.role));let reverse=forward;
 for(const stage of [...pair.stages].reverse()){for(const x of [...stage.positions].reverse()){req(pair.role+" "+stage.name+" reverse span",reverse.slice(x.after_start,x.after_start+x.inserted.length)===x.inserted);reverse=reverse.slice(0,x.after_start)+x.removed+reverse.slice(x.after_start+x.inserted.length);}
 req(pair.role+" "+stage.name+" reverse record",same(id(reverse),stage.before));}
 req(pair.role+" reverse to empty",reverse===""&&same(id(reverse),pair.before));}
 const first=JSON.parse(body("first_complete")),old=JSON.parse(body("first_complete_before_guard_metadata")),map=JSON.parse(body("map")),hist=JSON.parse(body("history"));
 req("first complete source",first.selected.source.body===source&&same(first.selected.source.record,A.selected.source));
 req("first complete audit",first.selected.audit.body===audit&&same(first.selected.audit.record,A.selected.audit));
 req("old metadata same selected pair",old.selected.source.body===source&&old.selected.audit.body===audit);
 req("prepublication layout body preserved",inv.pool[R.source_before_layout].body===body("source_before_layout"));
 req("metadata history preserved",!!hist.metadata_history&&!!first.metadata_history);
 req("late parent peer exact",first.late_parent_peer.index.computed_git_blob===R.parent_peer_index&&first.late_parent_peer.review.computed_git_blob===R.parent_peer_review);
 req("parent240 source closure",JSON.parse(body("parent_peer_review")).status==="PASS_INDEPENDENT_SOURCE240_MANUAL15_NATIVE_PENDING");
 req("leading source closure",JSON.parse(body("leading_peer_review")).status==="PASS_SOURCE27_AND_MANUAL_REVIEW_NATIVE_UNRUN");
 req("map original63 full63-67",map.original_arity===63&&JSON.stringify(map.full_audit_arities)==="[63,64,65,66,67]"&&map.new_caller_premises.length===0);
 req("ten manual topics",I.manual_topics.length===10);
 req("baseline authorship disclosure",I.authorship_disclosure.baseline364c===true);
 const failed=C.filter(c=>!c.pass);
 return {schema:"p196-currentgaps433-d1-strict-room-independent-checks-v1",status:failed.length?"SOURCE_COMPARISON_REQUIRES_REVIEW":"PASS_INDEPENDENT_SOURCE_ONLY_UNCOMPILED",reviewer:"CurrentGaps433",selected:A.selected,original_arguments:63,full_audits:[63,64,65,66,67],whole_body_count:99,manual_topics:I.manual_topics,checks:C,passed:C.length-failed.length,failed,invocations:1,operations:{native:0,lean:0,finite_search:0,ancestor_gate_replay:0,baseline_reproof:0,original_intake:0,ref_mutation:0},check_count:C.length};
}
