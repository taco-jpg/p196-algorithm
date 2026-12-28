function checkV9ExceptionalMatchedNextSource(I,U,D) {
const checks=[];
function check(name,pass){checks.push({name,pass:!!pass});}
function rec(b){return U.rawIdentity(U.utf8Encode(b,8388608));}
function same(a,b){return a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;}
function norm(s){return s.replace(/\s+/g," ").trim();}
function raw(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const t=s.slice(m.index+m[0].length);const k=t.search(/^(?:private (?:theorem|def)|theorem |#print|end )/m);return s.slice(m.index,k<0?s.length:m.index+m[0].length+k).trimEnd()+"\n";}
for(const[g,o]of Object.entries(I.pool))check("whole body "+g,same(rec(o.body),o.record)&&o.record.computed_git_blob===g);
const S=I.pool[I.selected.source].body,A=I.pool[I.selected.audit].body,P=I.pool[I.selected.parent_source].body;
const C=D(S,I.endpoint),PC=D(P,"three_growing_zero_following_a9_v_nine_exceptional_next");
check("full63",C.args.length===63);
check("parent61",PC.args.length===61);
check("literal original header plus two inputs",C.header===PC.header+"\n    (hSHZero : s (i+4)=0)\n    (hSKNine : s (i+5)=9)");
check("exact caller order",JSON.stringify(C.args)===JSON.stringify([...PC.args,"hSHZero","hSKNine"]));
check("whole prior conclusion",C.result==="("+PC.result+") ∧\n    "+I.expected.new_result);
check("full audit type",A.includes("example\n    "+C.header+" :\n    "+C.result+" := by\n"));
check("full audit call",A.includes("  exact "+I.logical_module+"."+I.endpoint+"\n    "+C.args.join(" ")+"\n"));
check("audit axioms query",A.endsWith("#print axioms "+I.logical_module+"."+I.endpoint+"\n"));
check("only parent import",(S.match(/^import /gm)||[]).length===1&&S.startsWith("import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext\n"));
check("single public theorem",(S.match(/^theorem /gm)||[]).length===1);
check("autoImplicit false",S.includes("set_option autoImplicit false\n"));
check("source-only status",S.includes("SOURCE_ONLY_UNCOMPILED"));
check("source axioms query",S.includes("\n#print axioms "+I.endpoint+"\n"));
check("no proof escape",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(S));
check("public solver absent",!/\b(?:omega|aesop|linarith|nlinarith|norm_num|interval_cases)\b/.test(C.proof));
check("namespace",S.endsWith("end "+I.logical_module+"\n"));
const entry="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalNext.three_growing_zero_following_a9_v_nine_exceptional_next";
const a=C.proof.indexOf(entry),b=C.proof.indexOf("have hRetained",a);
check("literal parent application",norm(C.proof.slice(a,b))===entry+" "+PC.args.join(" "));
check("parent application once",C.proof.split(entry).length===2);
check("20 literal declarations",I.copied_declarations.length===20);
for(const x of I.copied_declarations)check("literal "+x.name,raw(S,x.name)===x.body&&raw(I.pool[x.source].body,x.name)===x.body);
check("17 new helpers",I.new_helpers.length===17);
for(const x of I.new_helpers){const d=D(S,x.name);const n=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).length;check("opaque helper "+x.name,d.header===x.header&&d.result===x.result&&d.proof===x.proof&&n===x.natural_variable_count&&n<=6&&!/Nat\s*→\s*Nat/.test(d.header));}
check("37 private declarations",(S.match(/^private (?:theorem|def) /gm)||[]).length===37);
const maps=[
["F","growing_balance f L (i+6) hf hJPos hJRoom hFG","hFA (i+6) hJRoom"],
["A","growing_balance a (L+1) (i+6) ha hJPos hAJRoom hAG","hAE (i+6) hAJRoom"],
["E","growing_balance e (L+2) (i+6) he hJPos hEJRoom hEG","hED (i+6) hEJRoom"],
["D","nongrowing_balance d (L+3) (i+6) hd hDJRoom hDNG","hDU (i+6) hDJRoom"],
["U","nongrowing_balance u (L+3) (i+6) hu hDJRoom hUNG","hUR (i+6) hDJRoom"],
["R","nongrowing_balance r (L+3) (i+6) hr hDJRoom hRNG","hRQ (i+6) hDJRoom"],
["Q","growing_balance q (L+3) (i+6) hq hJPos hDJRoom hQG","hQS (i+6) hDJRoom"],
["S","nongrowing_balance s (L+4) (i+6) hs hSJRoom hSNG","hSV (i+6) hSJRoom"]];
for(const[n,x,y]of maps)check("SAME map "+n,C.proof.includes(x)&&C.proof.includes("rw ["+y+"] at h"+n+"MapJ"));
const cols=[["f","L","hf","hJRoom"],["a","(L+1)","ha","hAJRoom"],["e","(L+2)","he","hEJRoom"],["d","(L+3)","hd","hDJRoom"],["u","(L+3)","hu","hDJRoom"],["r","(L+3)","hr","hDJRoom"],["q","(L+3)","hq","hDJRoom"],["s","(L+4)","hs","hSJRoom"],["v","(L+4)","hv","hSJRoom"]];
for(const[q,w,h,r]of cols)check("bounded original column "+q,C.proof.includes("column_constraints "+q+" "+w+" (i+6) "+h+" "+r));
check("S nongrowing same width",C.header.includes("(hSNG : carry s (L+4)=0)")&&C.header.includes("(hSV : ∀ j, j<L+4 → nextColumns s (L+4) j=v j)"));
check("no added J guard",!C.header.includes("hGuardJ")&&!C.proof.includes("hGuardJ"));
check("first K row uses E upper window",C.proof.includes("small_e_ten_next")&&C.proof.includes("small_nine_to_small_false"));
check("second K row uses reflected U inlet",C.proof.includes("have hBUJ : backCarry u (L+3) (i+6)=1")&&C.proof.includes("hULower")&&C.proof.includes("small_ten_to_large_false"));
check("E7 A10 retained",I.expected.new_result.includes("e (i+6)=7 ∧ a (i+6)=10"));
check("E16 A9 retained",I.expected.new_result.includes("e (i+6)=16 ∧ a (i+6)=9"));
check("only A1 excluded",C.proof.includes("have hANotOne : a (i+6)≠1")&&!C.proof.includes("e (i+6)≠7"));
check("normal F phases",I.expected.new_result.includes("f (i+6)+5=a (i+6)")&&I.expected.new_result.includes("f (i+6)=a (i+6)+4"));
check("special F phases",I.expected.new_result.includes("f (i+6)+7=a (i+6)")&&I.expected.new_result.includes("f (i+6)=a (i+6)+2"));
check("strict next room uses original symmetry",C.proof.includes("have hFZero : f 0=18 := hOld.2.1.1")&&C.proof.includes("scalar_after_k_reflection L (i+1) hEq")&&C.proof.includes("hf.2.2.2.1 (i+6) hJRoom")&&C.proof.includes("scalar_after_k_strict L (i+1) hJRoom hNNe"));
check("no growing-ray use",!/^import .*Ray/m.test(S)&&!C.proof.includes("growing_matched_nine"));
check("exact J row",JSON.stringify(I.expected.j_row)==="[9,9,9,9,9,9]");
check("exact low and reflected tuples",JSON.stringify(I.expected.j_low)==="[0,0,1,1,0,0]"&&JSON.stringify(I.expected.j_back)==="[1,1,0,0,1,1]");
check("repeated next carry tuples",JSON.stringify(I.expected.j_low)===JSON.stringify(I.expected.next_low)&&JSON.stringify(I.expected.j_back)===JSON.stringify(I.expected.next_back));
check("complete inverse identity",same(rec(I.full_inverse.body),I.full_inverse.record));
const inv=JSON.parse(I.full_inverse.body);
check("2 creation pairs/stages/positions",JSON.stringify(inv.counts)==='{"pairs":2,"stages":2,"positions":2}'&&inv.pairs.length===2);
for(const p of inv.pairs){const b=I.pool[I.selected[p.role]].body;check("whole creation "+p.role,p.before===null&&p.whole_after===b&&p.stages.length===1&&p.stages[0].position===0&&p.stages[0].before===""&&p.stages[0].after===b&&p.path===I.candidate_paths[p.role]);check("exact reverse "+p.role,p.inverse.kind==="delete_exact_created_file"&&p.inverse.expected_body===b&&same(rec(b),p.after)&&same(p.inverse.expected_record,p.after));}
check("complete port map identity",same(rec(I.port_map.body),I.port_map.record));
const pm=JSON.parse(I.port_map.body);
check("full63 port map",pm.full_arguments===63&&pm.parent_arguments===61&&JSON.stringify(pm.new_arguments)==='["hSHZero","hSKNine"]'&&pm.result===C.result);
const pr=JSON.parse(I.pool[I.selected.parent_peer_review].body);
check("closed source-only parent peer",pr.status==="PASS_SOURCE111_MANUAL12_NATIVE_UNRUN"&&JSON.stringify(pr.selected).includes(I.selected.parent_source));
check("rejected provisional inference preserved",I.construction_history.some(x=>x.status==="UNFORMALIZED_INFERENCE_REJECTED"&&x.qualification.includes("A_J10")));
check("no native/old gate/original operations",Object.values(I.operations).every(x=>x===0)&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
const failures=checks.filter(x=>!x.pass);
return {schema:"p196-v9-exceptional-matched-next-source-checks-v1",status:failures.length?"FAILED_SOURCE_COMPARISONS":"PASS_SOURCE_ONLY_NATIVE_UNRUN",selected:I.selected,checks,failures,qualification:"Byte/interface/source comparisons only. No Lean, native, finite-state diagnostic, actual reader, decoder, original acquisition or closed gate is invoked.",check_count:checks.length};
}
