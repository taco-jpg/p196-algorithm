function checkSixThirteenNine(I,U,G,P) {
 const checks=[],ck=(name,value)=>checks.push({name,pass:!!value}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,p)=>{const b=U.utf8encode(t);return b.length===p.bytes&&U.sha256(b)===p.sha256&&G(b,U)===p.git_blob;};
 const C=I.candidate,S=C.source,A=C.audit,T=C.raw_type,ds=P.declarations(S),pub=ds.filter(x=>!x.private),ae=P.auditExamples(A),B=C.public_proof;
 ck("full source exact pin",pin(S,C.source_pin));ck("full audit exact pin",pin(A,C.audit_pin));
 ck("recovered exact immutable source and audit",I.source_recovery_exact&&I.audit_recovery_exact);
 ck("actual pair and tree",I.pair_actual.sha===C.source_commit&&I.pair_actual.tree.sha===I.pair_tree);
 ck("actual sole upstream review parent",eq(I.pair_actual.parents.map(x=>x.sha),["947da44262196901613c54130799e345077ef4d8"]));
 ck("exact two source additions",I.pair_delta.files.length===2&&I.pair_delta.files.every(x=>x.status==="added"&&[C.source_path,C.audit_path].includes(x.filename)));
 ck("source tree-bound blob",I.source_actual_tree_chain.at(-1).entry.sha===C.source_pin.git_blob&&I.source_actual_tree_chain.at(-1).entry.size===C.source_pin.bytes);
 ck("seventeen declarations sixteen private",ds.length===17&&ds.filter(x=>x.private).length===16);
 ck("sole public endpoint",pub.length===1&&pub[0].name==="actual196_six_thirteen_nine_incoming_profile");
 ck("sole full audit",ae.length===1);
 ck("raw full types literal",pub[0].raw_type===T&&ae[0].raw_type===T);
 ck("raw1495 trimmed1489 bytes",U.utf8encode(T).length===1495&&U.utf8encode(T.trim()).length===1489);
 const args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 ck("exact nine callers",eq(P.explicitArguments(T),args));
 ck("complete literal by-exact audit",ae[0].body.trim()==="by\n  exact "+C.endpoint+" "+args.join(" "));
 ck("Foundation-only source",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("candidate-only imported audit",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[C.module]));
 for(const [name,text]of [["source",S],["audit",A]]) {
  for(const line of ["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false"])ck(name+" scope "+line,text.includes(line));
  ck(name+" full axiom request",text.includes("#print axioms "+C.endpoint));
 }
 ck("no proof holes or forbidden execution",!/\b(sorry|admit|sorryAx|unsafe|native_decide)\b|^(axiom|constant|opaque)\s/m.test(S+"\n"+A));
 ck("complete assembly exact",S===C.preamble+C.donors.map(d=>d.text).join("")+C.new_scalar_source+C.ng_source+C.g_source+C.public_header+B+C.postamble);
 const stack=[],close={")":"(","]":"[","}":"{"};let balanced=true;
 for(const ch of T){if("([{".includes(ch))stack.push(ch);else if(close[ch]&&stack.pop()!==close[ch])balanced=false;}
 ck("full type delimiters balanced",balanced&&stack.length===0);
 for(const [name,v]of Object.entries(I.providers)){ck("whole provider "+name,pin(v.text,v.pin));ck("provider Git identity "+name,v.returned_git===v.pin.git_blob);}
 const R=JSON.parse(I.providers.u9_acceptance.text);
 ck("saved full531 receipt",R.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&R.checks_passed===531&&R.checks_failed===0);
 for(const name of ["u9_source","one_seven_source"]) {const v=I.providers[name],a=R.accepted.filter(x=>x.source_sha256===v.pin.sha256);ck("exact accepted source "+name,a.length===1&&a[0].source_bytes===v.pin.bytes&&eq(a[0],I.accepted_records[name]));ck("three accepted stages "+name,a.length===1&&a[0].stage_receipts.length===3&&a[0].stage_receipts.every(x=>x.status==="PASS"));}
 ck("twelve literal private donors",C.donors.length===12);
 for(const d of C.donors){const a=P.declarations(I.providers[d.origin].text).find(x=>x.name===d.name),b=ds.find(x=>x.name===d.name);ck("whole private donor "+d.name,a?.private&&b?.private&&a.whole===d.text&&b.whole===d.text);}
 ck("two new scalar declarations",P.declarations(C.new_scalar_source).length===2);
 for(const x of ["(hback : b = (x+c)/10)","13 = (x+1)%10 + (15+b)%10","x = 7+9*b","(hback : c = (x+t)/10)","9 = (x+b)%10 + (7+9*b+c)%10","x = 2+9*c"])ck("new scalar exact correlation "+x,C.new_scalar_source.includes(x));
 ck("no assumed zero first reflected bit",!C.g_source.includes("b = 0"));
 ck("both upper premises retained and deliberately named",(C.new_scalar_source.match(/_hx : x ≤ 18/g)||[]).length===2);
 for(const x of ["ng_zero_zero _ 6 _ _","ng_zero_zero _ 13 _ _","ng_zero_one_nine _ _ _","⟨carry p 3,hz,hp0,hp1,hp2,hl1,hl2,rfl,hh1,hh2,hh3⟩"])ck("accepted NG application "+x,C.ng_source.includes(x));
 for(const [name,n]of [["b",1],["c",2],["t",3]])ck("SAME reflected bit "+name,C.g_source.includes("let "+name+" := carry p (L-"+n+")"));
 for(const x of ["growing_head_small _ _ _ 6","affine_low_carry 7 b 1","affine_low_carry 2 c b","hb hc hback1 he1","hb hc ht hback2 he2"])ck("growing reuse and orientation "+x,C.g_source.includes(x));
 ck("two complete growing emissions",(C.g_source.match(/:= growing_emission /g)||[]).length===2);
 ck("two SAME reflected quotient transitions",(C.g_source.match(/:= high_transition /g)||[]).length===2);
 ck("width4 reflection before helper",B.indexOf("columnSum_symmetric d W 1")>=0&&B.indexOf("columnSum_symmetric d W 1")<B.indexOf("actual_predecessor k W d hk hcanon hW5"));
 ck("one SAME predecessor selection",(B.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1&&!B.includes("canonical_exists"));
 for(const n of [0,1,2])ck("actual column join"+n,B.includes("(hcols "+n+" (by omega)).trans h"+n));
 for(const x of ["by_cases hng : carry (columnSum r L) L = 0","Or.inl ?_","Or.inr ?_","simpa only [nextWidth,if_pos hng] using hstep","simpa only [nextWidth,if_neg hng] using hstep","have hbad : (0 : Nat) = 1 := hl2.symm.trans hcut","cases hbad","have hcorner : L = 6 → z = 1","exact hl3.symm.trans hcut","columnSum_symmetric r L 1","rw [hi,hp1,hp2] at hs","columnSum r L 2 = r 2 + r 2","have hc0 : c = 0 := by omega","exact ⟨hc0,hcut.symm.trans hl2⟩","exact hcut.symm.trans hl3"])ck("width/mode proof field "+x,B.includes(x));
 for(const x of ["Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L) ∧ 5 ≤ L","nextWidth (columnSum r L) L = W","nextColumns (columnSum r L) L i = columnSum d W i","carry (columnSum r L) L = 0 ∧ L = W","carry (columnSum r L) L = 1 ∧ L+1 = W","[3,6,9+5*z]","[0,0,0,z]","[0,0,1,1]","(L = 6 → z = 1)","[15,7+9*b,2+9*c]","[0,1,b,c]","[1,b,c,t]","(L = 5 → c = 0 ∧ t = b)","(L = 6 → t = c)"])ck("complete public field "+x,T.includes(x));
 ck("current width6 retained",T.includes("6 ≤ W ∧")&&!T.includes("7 ≤ W"));
 ck("no incorrect outer-one application or exclusion",!S.includes("actual196_outer_one_tail")&&!T.includes("False"));
 ck("claimed exact lane recovered",I.ownership.claim_current_read&&I.ownership.claim_comment_id===8086959716&&I.ownership.claim_section.includes("actual [6,13,9]"));
 ck("zero scalar and restricted actions",I.new_scalar_diagnostics.invocations===0&&Object.values(I.operations).every(x=>x===0));
 ck("reset history explicitly qualified",I.recovery.shared_runtime_reset&&I.recovery.historical_static_result.corrected_passed===112&&I.recovery.document_publication_before_reset===false);
 ck("native and global pending",!I.native_acceptance&&!I.lean_parse_verified&&I.original196_status==="UNDECIDED");
 const failures=checks.filter(x=>!x.pass);return {schema:"p196-six-thirteen-nine-recovered-author-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,native_acceptance:false,lean_parse_verified:false,scalar_diagnostics:0};
}
