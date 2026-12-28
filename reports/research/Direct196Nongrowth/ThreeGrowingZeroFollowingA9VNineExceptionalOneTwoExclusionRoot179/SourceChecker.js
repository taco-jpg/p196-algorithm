function checkV9ExceptionalOneTwoSource(I,U,D){
const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});}
function rec(b){return U.rawIdentity(U.utf8Encode(b,8388608));}
function same(a,b){return a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;}
function norm(s){return s.replace(/\s+/g," ").trim();}
function raw(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index+m[0].length);const k=t.search(/^(?:private (?:theorem|def)|theorem |#print|end )/m);return s.slice(m.index,k<0?s.length:m.index+m[0].length+k).trimEnd()+"\n";}
for(const[g,o]of Object.entries(I.pool))ck("whole body "+g,same(rec(o.body),o.record)&&g===o.record.computed_git_blob);
const S=I.pool[I.selected.source].body,A=I.pool[I.selected.audit].body,P=I.pool[I.selected.parent_source].body;
const C=D(S,I.endpoint),PC=D(P,"three_growing_zero_following_a9_v_nine_exceptional_next");
ck("full63",C.args.length===63);ck("parent61",PC.args.length===61);
ck("literal original61 plus SH1 SK2",C.header===PC.header+"\n    (hSHOne : s (i+4)=1)\n    (hSKTwo : s (i+5)=2)");
ck("complete caller order",JSON.stringify(C.args)===JSON.stringify([...PC.args,"hSHOne","hSKTwo"]));
ck("exact False result",C.result==="False");
ck("complete audit type",A.includes("example\n    "+C.header+" : False := by\n"));
ck("complete audit call",A.includes("  exact "+I.logical_module+"."+I.endpoint+"\n    "+C.args.join(" ")+"\n"));
ck("audit axioms query",A.endsWith("#print axioms "+I.logical_module+"."+I.endpoint+"\n"));
ck("one unchanged parent import",(S.match(/^import /gm)||[]).length===1&&S.startsWith("import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext\n"));
ck("one new public theorem",(S.match(/^theorem /gm)||[]).length===1);
ck("source axioms query",S.includes("\n#print axioms "+I.endpoint+"\n"));
ck("source-only status",S.includes("SOURCE_ONLY_UNCOMPILED"));
ck("no proof escape",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(S));
ck("public solver absent",!/\b(?:omega|aesop|linarith|nlinarith|norm_num|interval_cases)\b/.test(C.proof));
ck("no new room or J guard",!C.header.includes("hGuardJ")&&C.header===PC.header+"\n    (hSHOne : s (i+4)=1)\n    (hSKTwo : s (i+5)=2)");
ck("no ray theorem import",!/^import .*Ray/m.test(S)&&!C.proof.includes("previous_nine")&&!C.proof.includes("growing_matched_nine"));
ck("21 literal declarations only",I.copied_declarations.length===21&&(S.match(/^private (?:theorem|def) /gm)||[]).length===21);
for(const x of I.copied_declarations)ck("literal scalar or Foundation adapter "+x.name,raw(S,x.name)===x.body&&raw(I.pool[x.source].body,x.name)===x.body);
const entry="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next";
const start=C.proof.indexOf(entry),end=C.proof.indexOf("rcases hParent",start);
ck("one literal parent61 application",C.proof.split(entry).length===2&&norm(C.proof.slice(start,end))===entry+" "+PC.args.join(" "));
const maps=[
["A","growing_balance a (L+1) (i+6) ha hJPos hAJRoom hAG","hAE (i+6) hAJRoom"],
["E","growing_balance e (L+2) (i+6) he hJPos hEJRoom hEG","hED (i+6) hEJRoom"],
["D","nongrowing_balance d (L+3) (i+6) hd hDJRoom hDNG","hDU (i+6) hDJRoom"],
["U","nongrowing_balance u (L+3) (i+6) hu hDJRoom hUNG","hUR (i+6) hDJRoom"],
["R","nongrowing_balance r (L+3) (i+6) hr hDJRoom hRNG","hRQ (i+6) hDJRoom"],
["Q","growing_balance q (L+3) (i+6) hq hJPos hDJRoom hQG","hQS (i+6) hDJRoom"]];
for(const[n,b,m]of maps)ck("SAME "+n+" map",C.proof.includes(b)&&C.proof.includes("rw ["+m+"] at h"+n+"MapJ"));
for(const[q,w,h,r]of[["a","(L+1)","ha","hAJRoom"],["e","(L+2)","he","hEJRoom"],["d","(L+3)","hd","hDJRoom"],["u","(L+3)","hu","hDJRoom"],["r","(L+3)","hr","hDJRoom"],["q","(L+3)","hq","hDJRoom"],["s","(L+4)","hs","hSJRoom"]])ck("original bounded column "+q,C.proof.includes("column_constraints "+q+" "+w+" (i+6) "+h+" "+r));
ck("K Q column domain",C.proof.includes("column_constraints q (L+3) (i+5) hq hQKRoom"));
ck("unique K row projected",C.proof.includes("have hKRow : d (i+5)=0 ∧ u (i+5)=2 ∧ r (i+5)=5 ∧ q (i+5)=11"));
ck("parent S profile projected",C.proof.includes("have hBSJ : backCarry s (L+4) (i+6)=0")&&C.proof.includes("exact h2.2.2"));
ck("A upper window retained",C.proof.includes("have hEUpper : e (i+6)≤15")&&C.proof.includes("small_a_next_upper"));
ck("E ten branch original equation",C.proof.includes("small_e_ten_next")&&C.proof.includes("hEColJ hEUpper hDLower hEM"));
ck("R incoming bits exact",C.proof.includes("Nat.add_left_cancel")&&C.proof.includes("(congrArg (fun n : Nat => 9+n) hRCancel)"));
ck("D/U next ports transported",C.proof.includes("have hLDN : carry d (i+7)=0")&&C.proof.includes("have hBUN : backCarry u (L+3) (i+7)=1"));
ck("R low and reflected next zero",C.proof.includes("have hLRN : carry r (i+7)=0")&&C.proof.includes("have hBRN : backCarry r (L+3) (i+7)=0"));
ck("Q18 from SAME R",C.proof.includes("have hQJ : q (i+6)=18")&&C.proof.includes("using hRMapJ"));
ck("growing Q uses previous reflected1",C.proof.includes("have hBQKOne : backCarry q (L+3) (i+5)=1 := hBQK.trans hSHOne"));
ck("Q current low/back exact",C.proof.includes("have hLQJ : carry q (i+6)=1")&&C.proof.includes("have hLQN : carry q (i+7)=1")&&C.proof.includes("have hBQJ : backCarry q (L+3) (i+6)=1"));
ck("S11 exact additive cancellation",C.proof.includes("have hSJ : s (i+6)=11")&&C.proof.includes("show s (i+6)+20=11+20"));
ck("S reflected contradiction",C.proof.includes("have hSUpper : s (i+6)≤9")&&C.proof.includes("exact (by decide : ¬((11 : Nat)≤9))"));
ck("inverse identity",same(rec(I.full_inverse.body),I.full_inverse.record));
const inv=JSON.parse(I.full_inverse.body);
ck("two-file construction",inv.pairs.length===2&&JSON.stringify(inv.counts)==='{"pairs":2,"stages":2,"positions":2}');
for(const p of inv.pairs){const b=I.pool[I.selected[p.role]].body;ck("complete creation "+p.role,p.before===null&&p.whole_after===b&&p.stages.length===1&&p.stages[0].position===0&&p.stages[0].before===""&&p.stages[0].after===b&&p.path===I.candidate_paths[p.role]);ck("exact reverse "+p.role,p.inverse.kind==="delete_exact_created_file"&&p.inverse.expected_body===b&&same(rec(b),p.after)&&same(p.inverse.expected_record,p.after));}
ck("port map identity",same(rec(I.port_map.body),I.port_map.record));
const pm=JSON.parse(I.port_map.body);ck("port map exact63",pm.full_arguments===63&&pm.parent_arguments===61&&pm.result==="False"&&pm.guard_J_added===false&&pm.room_added===false);
const pr=JSON.parse(I.pool[I.selected.parent_peer_review].body);ck("closed parent source peer",pr.status==="PASS_SOURCE111_MANUAL12_NATIVE_UNRUN"&&JSON.stringify(pr.selected).includes(I.selected.parent_source));
ck("source-only operations",Object.values(I.operations).every(x=>x===0)&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
const failures=checks.filter(x=>!x.pass);
return {schema:"p196-v9-sh1-sk2-source-checks-v1",status:failures.length?"FAILED_SOURCE_COMPARISONS":"PASS_SOURCE_ONLY_NATIVE_UNRUN",selected:I.selected,checks,failures,qualification:"New source/byte/interface comparisons only. No Lean, native, diagnostic enumeration, accepted reproof, actual reader, decoder or old gate.",check_count:checks.length};
}