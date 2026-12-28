function checkExceptionalOneZeroSource(I,U,D){
 const checks=[];function c(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Object.assign(Error(name),{checks});}
 const key=r=>r.computed_git_blob||r.git_blob;
 const same=(a,b)=>a.bytes===b.bytes&&key(a)===key(b)&&a.sha256===b.sha256;
 const hash=s=>U.rawIdentity(U.utf8Encode(s,8388608)),n=s=>s.replace(/\s+/g," ").trim();
 const body=role=>I.pool[I.refs[role]].body;
 function raw(s,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error(name);const t=s.slice(m.index+m[0].length),k=t.search(/^(?:private (?:theorem|def)|theorem |#print|end )/m);return s.slice(m.index,k<0?s.length:m.index+m[0].length+k).trimEnd()+"\n";}
 c("Source-only schema",I.schema==="p196-root179-exceptional-one-zero-source-input-v1");
 for(const [g,w] of Object.entries(I.pool))c("Whole body "+g,key(w.record)===g&&same(hash(w.body),w.record));
 c("All direct roles held",Object.values(I.refs).every(g=>!!I.pool[g]));
 const s=body("source"),a=body("audit"),p=body("parent_source"),d=body("donor_source");
 const C=D(s,I.endpoint),P=D(p,"three_growing_zero_following_a9_v_nine_exceptional_next"),O=D(d,"three_growing_zero_following_a9_v_nine_exceptional_matched_next");
 const map=JSON.parse(body("port_map")),inv=JSON.parse(body("inverse"));
 c("Exact original61",P.args.length===61&&C.header===P.header+"\n    (hSHOne : s (i+4)=1) (hSKZero : s (i+5)=0)");
 c("Exact full63 arguments",C.args.length===63&&JSON.stringify(C.args)===JSON.stringify([...P.args,"hSHOne","hSKZero"]));
 c("Only D_K1 conclusion",C.result==="d (i+5)=1");
 c("Literal complete audit type",a.slice(a.indexOf("example")+7,a.indexOf(" :=")).trim()===(C.header+" :\n    "+C.result).trim());
 c("Ordered full63 audit",n(a.slice(a.indexOf(" :=")+3,a.indexOf("#print")))===[I.module+"."+I.endpoint,...C.args].join(" "));
 c("Sole direct parent import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext"]));
 c("Exact parent61 call",n(C.proof).startsWith("have hParent := P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next "+P.args.join(" ")+" rcases hParent"));
 c("No public matched63 call",!s.includes("three_growing_zero_following_a9_v_nine_exceptional_matched_next"));
 c("One public endpoint",(s.match(/^theorem /gm)||[]).length===1);
 c("One source axiom query",(s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms "+I.endpoint));
 c("One audit axiom query",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+I.module+"."+I.endpoint));
 c("No public arithmetic solver",!/\b(?:omega|aesop|simp_all|native_decide)\b/.test(C.proof));
 c("No proof escape",!/\b(?:sorry|admit|unsafe|axiom|native_decide)\b/.test(s+"\n"+a));
 c("No new private helper",(s.match(/^private (?:theorem|def) /gm)||[]).length===20&&map.new_generic_helper_count===0&&map.copied_declarations.length===20);
 for(const x of map.copied_declarations)c("Literal private "+x.name,x.body===raw(s,x.name)&&x.body===raw(d,x.name)&&key(x.donor)===I.refs.donor_source);
 c("Three literal proof spans",map.copied_proof_spans.length===3);
 for(const span of map.copied_proof_spans)c("Literal proof "+span.role,s.split(span.body).length===2&&d.includes(span.body)&&key(span.donor)===I.refs.donor_source);
 const obstruction=map.copied_proof_spans[2];
 c("Exact donor obstruction positions",O.proof.slice(obstruction.donor_proof_start_utf16,obstruction.donor_proof_end_utf16)===obstruction.body);
 c("Full source options",s.includes("SOURCE_ONLY_UNCOMPILED")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000"));
 c("Retained SAME room",n(C.proof).includes("rcases scalar_j_indices L i hJRoom"));
 c("Retained SAME A map",n(C.proof).includes("rw [hAE (i+6) hAJRoom] at hAMapJ"));
 c("Retained SAME E map",n(C.proof).includes("rw [hED (i+6) hEJRoom] at hEMapJ"));
 c("Retained SAME D map",n(C.proof).includes("rw [hDU (i+6) hDJRoom] at hDMapJ"));
 c("Retained SAME U map",n(C.proof).includes("rw [hUR (i+6) hDJRoom] at hUMapJ"));
 c("Eight parent rows selected",C.proof.includes("rcases hRows with h0 | h1 | h2 | h4 | h5 | h6 | h7 | h0'"));
 c("First K0 row retained",C.proof.includes("exact Or.inl ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1⟩"));
 c("Last K1 row retained",C.proof.includes("exact Or.inr ⟨h0'.1,h0'.2.1,h0'.2.2.1,h0'.2.2.2.1⟩"));
 for(const digit of [1,2,4,5,6,7])c("Only incompatible S_K"+digit+" removed",C.proof.includes("(by decide : (0 : Nat)≠"+digit+") (hSKZero.symm.trans h"+digit+".2.2.2.2)"));
 c("D_K1 direct final projection",C.proof.trimEnd().endsWith("· exact h1.1"));
 c("No current S_J guard application",!C.proof.includes("hNextGuard ")&&!C.proof.includes("DoubleLowGuard"));
 c("Two-file creation inverse",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.dependency_edits===0&&inv.pairs.length===2&&inv.stages.length===2);
 for(const [g,w]of Object.entries(inv.pool))c("Inverse whole "+g,same(hash(w.body),w.record)&&key(w.record)===g);
 for(let j=0;j<2;j++){
  const pair=inv.pairs[j],stage=inv.stages[j],before=inv.pool[key(pair.before)].body,after=inv.pool[key(pair.after)].body;
  c("Creation"+j+" boundary",before===""&&stage.pair===j&&stage.ordinal===j+1&&stage.start_utf16===0&&same(stage.before_record,pair.before)&&same(stage.after_record,pair.after));
  c("Creation"+j+" forward",before.slice(0,stage.start_utf16)+stage.after_text+before.slice(stage.start_utf16+stage.before_text.length)===after);
  c("Creation"+j+" reverse",after.slice(0,stage.start_utf16)+stage.before_text+after.slice(stage.start_utf16+stage.after_text.length)===before);
  c("Creation"+j+" selected",after===[s,a][j]);
 }
 c("Parent peer whole held",body("parent_peer_review").includes(I.refs.parent_source));
 c("Donor peer whole held",body("donor_peer_review").includes(I.refs.donor_source)&&body("donor_peer_review").includes(I.refs.donor_audit));
 c("Map exact parent source",key(map.parent_source)===I.refs.parent_source);
 c("Map literal arguments",JSON.stringify(map.arguments)===JSON.stringify(C.args)&&JSON.stringify(map.parent_arguments)===JSON.stringify(P.args));
 c("Native pending explicit",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native_result===null&&I.observed_axioms===null&&I.object===null);
 c("No prohibited replay",Object.values(I.operations).every(x=>x===0));
 return {schema:"p196-root179-exceptional-one-zero-source-checks-v1",status:"PASS_SOURCE_ONLY",checks,native_invocations:0,old_gate_invocations:0,finite_search_invocations:0,check_count:checks.length};
}