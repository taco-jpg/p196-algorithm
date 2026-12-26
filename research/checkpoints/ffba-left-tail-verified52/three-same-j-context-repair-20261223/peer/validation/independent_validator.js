function validateThreeSameJRepair(I,H){
 const checks=[];const ck=(name,ok,evidence)=>checks.push({name,pass:!!ok,evidence});
 const old=I.baseline.text,s=I.current.text,oi=H.inspectLeanSource(old),ni=H.inspectLeanSource(s);
 ck("original-source-bytes",H.utf8(old).length===16851,16851);
 ck("original-source-sha256",H.sha256(old)==="878d8c18d691a74ea34251ffa88f6701ad2d262a644a9bc819d3a934ec26a0f6",I.baseline.sha256);
 ck("original-source-git",H.gitBlobOfText(old)==="96b6184266bb377d53d99d77d3730df3261da25d",I.baseline.git_blob);
 ck("current-source-bytes",H.utf8(s).length===18964,18964);
 ck("current-source-sha256",H.sha256(s)==="88986b83724100d6128ee9a15ab53632d518fd17bca591812b404b60c6b9720d",I.current.sha256);
 ck("current-source-git",H.gitBlobOfText(s)==="2eb04dc464cfbbd16d0b6760f59bef324cc351e0",I.current.git_blob_identity);
 ck("helper-block-bytes",H.utf8(I.helper).length===1977,1977);
 ck("helper-block-sha256",H.sha256(I.helper)==="38ee81bf894539c0978e4ed82b6da8e9d334dadf6666415df8bac9b4a49601b9","Exact message transfer");
 ck("helper-final-two-LFs",I.helper.endsWith("\n\n")&&!I.helper.endsWith("\n\n\n"),"Preserved");
 let fwd=old;
 for(const e of I.edits){
   const after=e.after_rule?I.helper+e.before:e.after;
   ck("forward-edit-unique:"+e.id,fwd.split(e.before).length-1===1,e.id);
   fwd=fwd.replace(e.before,after);
 }
 ck("all-twelve-edits-reconstruct-current",fwd===s,I.edits.length);
 let inverse=s;
 for(const e of I.edits.slice().reverse()){
   const after=e.after_rule?I.helper+e.before:e.after;
   ck("inverse-edit-unique:"+e.id,inverse.split(after).length-1===1,e.id);
   inverse=inverse.replace(after,e.before);
 }
 ck("reverse-order-exact-original",inverse===old,"Every other byte remains exact");
 ck("exact-edit-count",I.edits.length===12,12);
 ck("imports-unchanged",JSON.stringify(oi.imports)===JSON.stringify(ni.imports),ni.imports);
 ck("audits-unchanged",JSON.stringify(oi.audits)===JSON.stringify(ni.audits)&&ni.audits.length===3,ni.audits);
 const opts=t=>(t.match(/^set_option .+$/gm)||[]);
 ck("all-options-unchanged",JSON.stringify(opts(old))===JSON.stringify(opts(s)),opts(s));
 ck("no-resource-guard-change",opts(s).includes("set_option maxHeartbeats 4000000")&&opts(s).includes("set_option maxRecDepth 10000"),"Source guards remain unchanged; no runtime controls in scope");
 ck("namespace-open-prefix-identical",old.slice(0,old.indexOf("def phase52FifteenResidual"))===s.slice(0,s.indexOf("def phase52FifteenResidual")),"Same namespace and opens");
 ck("six-old-headers",Object.keys(oi.declarations).length===6,6);
 for(const [n,d] of Object.entries(oi.declarations))ck("old-header:"+n,ni.declarations[n]?.header===d.header,H.sha256(d.header));
 ck("thirteen-current-bodies",Object.keys(ni.declarations).length===13,13);
 ck("four-definitions-retained",I.definitions.length===4,4);
 for(const d of I.definitions){
   ck("unchanged-definition:"+d.name,d.old===d.current,H.sha256(d.current));
   ck("full-definition-literal:"+d.name,old.includes(d.old)&&s.includes(d.current),d.name);
 }
 ck("entire-physical-wrapper-unchanged",I.wrapper.old===I.wrapper.current,H.sha256(I.wrapper.current));
 const newNames=["fifteen_carry_arithmetic","zero_quotient_head_port","one_ne_add_two","zero_quotient_source_bounds","double_source_sum","fifteen_nine_head_choices","fifteen_nine_high_head_port"];
 const added=Object.keys(ni.declarations).filter(n=>!oi.declarations[n]);
 ck("exact-seven-added-helpers",JSON.stringify(added.map(n=>n.split(".").pop()))===JSON.stringify(newNames),newNames);
 for(const n of newNames){
   const b=I.bodies.find(x=>x.name.endsWith("."+n));
   ck("private-helper:"+n,!!b&&b.header.startsWith("private theorem "+n),n);
   ck("scalar-helper-header:"+n,!!b&&!/\b(?:List|Q|ReturningLeftCap|exitCarry|aligned)\b/.test(b.header),n);
   ck("helper-complete-literal:"+n,!!b&&I.helper.includes(b.body),n);
 }
 for(const b of I.list_scope)ck("no-direct-omega-in-list-body:"+b.name,!b.direct_omega,b.full_body_sha256);
 ck("phase52-scalar-simplifies-closed-goals",s.includes("all_goals (simp [FifteenNineSourceRows] <;> omega)"),"No list-valued context");
 ck("phase50-scalar-simplifies-closed-goals",s.includes("all_goals rcases hx with rfl\n  all_goals (simp <;> omega)"),"No list-valued context");
 const assoc="exact heq.symm.trans (Nat.add_assoc _ _ _).symm";
 ck("exact-two-reassociation-terms",s.split(assoc).length-1===2,2);
 ck("phase52-association-original-equality",s.includes("have heq : (y+1)%10+(5+(y+e)/10)=s := by"),"s=A+(5+C) -> s=(A+5)+C");
 ck("phase50-association-original-equality",s.includes("have heq : (x+1)%10+(5+(x+r)/10)=j := by"),"j=A+(5+C) -> j=(A+5)+C");
 ck("standard-associativity-hash",H.sha256(I.standard_contract.text)===I.standard_contract.sha256,I.standard_contract.sha256);
 ck("standard-associativity-full-source",I.standard_source.text.includes(I.standard_contract.text)&&H.sha256(I.standard_source.text)===I.standard_contract.source_sha256,I.standard_contract.source_sha256);
 ck("standard-associativity-direction",I.standard_contract.text.includes("(n + m) + k = n + (m + k)"),"The new terms use symm");
 ck("empty-J-length-term",s.includes("exact False.elim ((one_ne_add_two T.length) hbad)"),"Same original hbad");
 ck("double-sum-local-let",s.includes("let x := 2*z+d")&&s.includes("have hsum : z+(z+d)=x := double_source_sum z d"),"Definitional match");
 ck("actual-zero-quotient-used",s.includes("zero_quotient_source_bounds z d hquot"),"Original actual source quotient");
 ck("actual-head-port-used",s.includes("zero_quotient_head_port s (exitCarry T.reverse 1) ht hsquot"),"Original actual target quotient and outlet");
 ck("phase52-fixed15-actual-port",s.includes("fifteen_carry_arithmetic (exitCarry Y.reverse 1) hr"),"Same Y reverse1");
 ck("phase50-fixed15-actual-port",s.includes("(fifteen_carry_arithmetic (exitCarry X.reverse 0) hXr).2"),"Same X reverse0");
 ck("same-scalar-row-projection",s.includes("simpa only [List.headD_cons,List.tail_cons] using h52rows"),"No replacement J");
 ck("same-row-head-selector",s.includes("(Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) hscalarRows"),"Actual carried scalars");
 ck("original-full-peer-sha",H.sha256(I.original_peer.text)==="3e7e9ffa9089cd5d7a38b3a5d650b6a27948b47e7c50c3b5414c9da891666dff","Full Env502 report retained");
 ck("original-full-peer-git",H.gitBlobOfText(I.original_peer.text)==="6bfa2a608f81c84b573c1c4b05a41ec3a8940744","Prior unchanged mathematics/API authority");
 ck("no-new-bypass",!/\b(?:sorry|admit|axiom|unsafe|opaque|partial|native_decide)\b/.test(H.stripLeanCommentsAndStrings(s)),"Static scan only");
 ck("all-thirteen-full-bodies-bound",I.bodies.length===13&&I.bodies.every(x=>s.includes(x.body)),13);
 ck("new-private-helpers-only",added.every(n=>ni.declarations[n].header.startsWith("private theorem")),"No new public premise or endpoint");
 return {schema:"p196-three-same-j-minimal-context-independent-data-review/v1",checks:checks.length,passed:checks.filter(x=>x.pass).length,all_pass:checks.every(x=>x.pass),failed:checks.filter(x=>!x.pass),results:checks,execution:"Pure source-text/API/hash validation. No compiler, checker, scalar enumeration, original evidence, provider or native action."};
}
