function checkV9ExceptionalKSource(I,U) {
 "use strict";
 const checks=[];
 function ck(name,ok,detail){checks.push({name,pass:!!ok,detail:detail??null});}
 function identity(body){return U.rawIdentity(U.utf8Encode(body,8388608));}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function file(git){const p=I.pool[git];if(!p)throw Error("missing complete body "+git);return p.body;}
 function rawDecl(s,n){
  const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);
  if(!m)throw Error("missing declaration "+n);
  const tail=s.slice(m.index+m[0].length),k=tail.search(/^(?:private (?:theorem|def)|theorem |#print|end )/m);
  return s.slice(m.index,k<0?s.length:m.index+m[0].length+k).trimEnd()+"\n";
 }
 const D=Function("return ("+file(I.selected.declaration_helper)+")")();
 for(const [git,p]of Object.entries(I.pool)){
  ck("complete-body:"+git,same(identity(p.body),p.record)&&p.record.computed_git_blob===git);
 }
 const name="three_growing_zero_following_a9_v_nine_exceptional_next";
 const src=file(I.selected.source),aud=file(I.selected.audit),d=D(src,name);
 const old=D(file(I.selected.parent_source),"three_growing_zero_following_a9_v_nine_upstream");
 const append="\n    (hQExceptional : q (i+4)=9)\n    (hNextGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i+5))\n      (carry s (i+5)+backCarry s (L+4) (i+6))\n      (carry v (i+5)+backCarry v (L+4) (i+6)))";
 ck("literal-original59-plus-two",d.header===old.header+append);
 ck("exact-full61-arguments",d.args.length===61&&same(d.args.slice(0,59),old.args)&&same(d.args.slice(59),["hQExceptional","hNextGuard"]));
 ck("whole-prior-result-retained",d.result.startsWith("("+old.result+") ∧\n"));
 ck("no-hidden-room-or-residue-inlets",d.header===I.expected.header);
 ck("exact-stated-result",d.result===I.expected.result);
 const a=D(aud.replace(/^example$/m,"theorem full_audit"),"full_audit");
 ck("literal-full-audit-type",a.header===d.header&&a.result===d.result);
 const fq="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext."+name;
 ck("all61-audit-operands",a.proof==="exact "+fq+"\n    "+d.args.join(" "));
 ck("source-audit-import",aud.startsWith("import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext\n"));
 ck("new-adjacent-source-import",src.startsWith("import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream\n"));
 ck("source-audit-axiom-observation-directives",src.includes("#print axioms "+name+"\n")&&aud.includes("#print axioms "+fq+"\n"));
 ck("source-only-qualification",src.includes("SOURCE_ONLY_UNCOMPILED")&&src.includes("No uniform9 ray"));
 ck("public-arithmetic-solvers-zero",!/\b(?:omega|aesop|native_decide|decide\?)\b/.test(d.proof));
 const decided=[...d.proof.matchAll(/\(by decide : ([^)]+)\)/g)];
 ck("only-closed-small-decision",decided.length===1&&d.proof.includes("(by decide : (10 : Nat)≤14)")&&(d.proof.match(/\bdecide\b/g)||[]).length===1);
 ck("no-proof-escape",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(src.replace(/^#print axioms.*$/gm,"")));
 const allNames=[...src.matchAll(/^private (?:theorem|def) (\w+)/gm)].map(m=>m[1]);
 ck("private-names-unique",new Set(allNames).size===allNames.length);
 ck("copied-count15",I.copied_declarations.length===15);
 const copiedNames=new Set(I.copied_declarations.map(x=>x.name));
 for(const c of I.copied_declarations){
  ck("copied-source:"+c.name,rawDecl(src,c.name)===c.body);
  ck("copied-donor:"+c.name,rawDecl(file(c.donor),c.name)===c.body);
  ck("copied-identity:"+c.name,same(identity(c.body),c.record));
 }
 const newNames=allNames.filter(n=>!copiedNames.has(n));
 ck("new-private-helper-count66",newNames.length===66);
 let maxNat=0;
 for(const n of newNames){
  const h=D(src,n),groups=[...h.header.matchAll(/\(([\w\s]+)\s*:\s*Nat\s*\)/g)];
  const nat=groups.reduce((z,g)=>z+g[1].trim().split(/\s+/).length,0);maxNat=Math.max(maxNat,nat);
  ck("bounded-opaque-scalar:"+n,nat>=1&&nat<=6&&!/Nat\s*→\s*Nat/.test(h.header)&&!/\b(?:carry|backCarry|nextColumns|output|backOutput)\s/.test(h.proof),{nat_variables:nat});
 }
 ck("new-helper-max6",maxNat===6);
 ck("parent-called-once",(d.proof.match(/ThreeGrowingZeroFollowingA9VNineUpstream\.three_growing_zero_following_a9_v_nine_upstream/g)||[]).length===1);
 ck("same59-parent-operands",d.proof.includes("\n      "+old.args.join(" ")+"\n"));
 ck("exact-H-incoming-carries",d.proof.includes("⟨_hST,_hVT,hLSH,hLVH,hBSH")&&d.proof.includes("simpa only [hLSH,hLVH] using hSuccessorGuard"));
 ck("distinct-K-zero-incoming-carries",d.proof.includes("simpa only [hLSK,hLVK,Nat.zero_add] using hNextGuard"));
 ck("reflected-Q-join-preserved",d.proof.includes("hQBJoin.symm.trans hBQH")&&d.proof.includes("hBQH,hBQK"));
 ck("same-width-column-reads",["f L","a (L+1)","e (L+2)","d (L+3)","u (L+3)","r (L+3)","q (L+3)","s (L+4)","v (L+4)"].every(x=>d.proof.includes("column_constraints "+x+" (i+5)")));
 ck("K-room-derived-before-F-map",d.proof.indexOf("have hKRoom")<d.proof.indexOf("growing_balance f L (i+5)"));
 ck("after-K-room-derived",d.proof.includes("hf.2.2.2.1 (i+5) hKRoom")&&d.proof.includes("small_sixteen_not_eighteen")&&d.proof.includes("have hAfterKRoom : i+6<L"));
 ck("F0-leading-identity-used",d.proof.includes("hReflect.trans hFZero"));
 ck("F-special-phase-preserved",d.result.includes("f (i+5)=15")&&d.result.includes("f (i+5)=16")&&d.result.includes("carry f (i+5)=0"));
 ck("normal-F-phases-preserved",["f (i+5)=4","f (i+5)=13","f (i+5)=5","f (i+5)=14"].every(x=>d.result.includes(x)));
 ck("both-guards-used-for-S9",d.proof.includes("small_s_one_not_nine")&&d.proof.includes("simpa only [hSHOne] using hGuardH")&&d.proof.includes("simpa only [hSNine] using hGuardK"));
 const pm=I.port_map.value;
 ck("five-plus-eight-manual-targets",pm.rows_when_SH_zero.length===5&&pm.rows_when_SH_one.length===8);
 for(const [branch,rows]of [["zero",pm.rows_when_SH_zero],["one",pm.rows_when_SH_one]]){
  for(let j=0;j<rows.length;j++){
   const row=rows[j],text=["d","u","r","q","s"].map((v,k)=>v+" (i+5)="+row[k]).join(" ∧ ");
   ck("literal-manual-row:"+branch+":"+j,d.result.includes("("+text+")"));
  }
 }
 ck("no-finite-search-in-checker-contract",pm.limitations.includes("Rows are necessary local consequences, not existence witnesses."));
 const inv=I.full_inverse.value;
 ck("two-file-creation-counts",same(inv.counts,{pairs:2,stages:2,positions:2}));
 for(const p of inv.pairs){
  const f=I.candidate_paths.find(x=>x.path===p.path);
  ck("creation-path:"+p.path,!!f&&p.before===null&&p.stages.length===1&&p.stages[0].kind==="create"&&p.stages[0].position===0&&p.stages[0].before==="");
  ck("creation-whole-after:"+p.path,!!f&&p.full_after_body===file(f.record.computed_git_blob)&&p.stages[0].after===p.full_after_body&&same(identity(p.full_after_body),p.after));
 }
 ck("complete-inverse-identity",same(identity(I.full_inverse.body),I.full_inverse.record));
 ck("complete-port-map-identity",same(identity(I.port_map.body),I.port_map.record));
 ck("complete-history-identity",same(identity(I.construction_history.body),I.construction_history.record));
 const h=I.construction_history.value;
 ck("incomplete-before-correction-retained",!!h.incomplete_checkpoint?.body&&!!h.manual_prepublication_fragment_correction?.proof_before&&!!h.manual_prepublication_fragment_correction?.proof_after);
 ck("no-native-finite-oldgate-or-original-work",Object.values(I.scope).every(x=>x===0));
 return {schema:"p196-v9-exceptional-k-author-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks,qualification:"Byte/interface and source-construction comparisons only. No Lean proof execution, finite enumeration, native acceptance, original intake, or replay of a closed parent gate.",check_count:checks.length};
}