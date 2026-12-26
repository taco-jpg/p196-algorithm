function reviewSixThreeNine(I,U,G,decl){
const checks=[],ck=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>{const b=U.utf8encode(s),git_blob=G(b,U);return{bytes:b.length,sha256:U.sha256(b),git_blob,git_blob_sha1:git_blob};};
const S=I.source.content,A=I.audit.content,D=decl(S),pub=D.filter(x=>x.kind==="theorem"&&!x.private),M=I.module;
ck("fixed paired origin",I.pair==="bf594357384f16bd49ba7b312519a6c35f525d78");
for(const [role,s,bytes,git,sha]of[["source",S,22130,"0f1f8dbac8d549ec1fa0ababfafd8de96f1526e9","406b85e63df605820d6bafd60cdff578c858953cbfa6ed64b654334884e81657"],["audit",A,3196,"0f1e61537b0799fa907e1639cc23053a1999bc54","5ae278e3e25921e36ddb16c0be946698307cbc94b63914b08c0f4b199c4be433"]]){
 const p=pin(s);ck(role+" bytes",p.bytes===bytes);ck(role+" sha256",p.sha256===sha);ck(role+" Git",p.git_blob===git&&I[role].sha===git);
}
ck("one public theorem",pub.length===1&&pub[0].name==="actual196_six_three_nine_four_predecessor_profile");
const name=M+"."+pub[0].name,raw=pub[0].raw_type,ex=[...A.matchAll(/^example\b/gm)];
ck("one full imported example",ex.length===1);
const ar=A.slice(ex[0].index+ex[0][0].length,A.indexOf(":=",ex[0].index)),full=raw.trim(),header=raw.slice(0,raw.indexOf(" :\n"));
const names=[...header.matchAll(/\(([A-Za-z_][A-Za-z0-9_\s]*)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
ck("exact nine caller inputs",eq(names,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
ck("whole raw imported type equality",raw===ar);
ck("whole trimmed imported type equality",full===ar.trim()&&U.utf8encode(full).length===2741);
ck("exact imported application",A.includes(name+" k W d hk hcanon hW h0 h1 h2\n"));
ck("Foundation-only source",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
ck("single current imported module",eq([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[M]));
ck("one source namespace",eq([...S.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[M])&&eq([...S.matchAll(/^end (\S+)$/gm)].map(x=>x[1]),[M]));
for(const flag of["set_option autoImplicit false","set_option Elab.async false"])ck("both strict flags "+flag,S.includes(flag)&&A.includes(flag));
ck("fixed proof resources",S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000"));
for(const token of["sorry","admit","axiom","native_decide","sorryAx","unsafe","extern"])ck("no prohibited code token "+token,!new RegExp("\\b"+token+"\\b").test(S+"\n"+A));
ck("one exact source axiom command",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name])&&S.indexOf("#print axioms "+name)>S.indexOf("namespace "+M)&&S.indexOf("#print axioms "+name)<S.lastIndexOf("end "+M));
ck("one exact imported axiom command",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[name]));
ck("current API paired bytes",I.api.source.commit===I.pair&&I.api.audit.commit===I.pair&&I.api.source.git_blob===I.source.sha&&I.api.audit.git_blob===I.audit.sha);
ck("current API full types",I.api.full_public_types[name]===full&&I.api.full_expanded_types[name]===ar.trim());
ck("author input exact paired content",I.authorInput.source===S&&I.authorInput.audit===A&&I.authorInput.module===M);
ck("twelve declared literal donors",I.authorInput.donors.length===12);
for(const d of I.authorInput.donors){
 const original=I.actualDonors[d.origin.git_blob],q=decl(original.content).find(x=>x.name===d.name),n=D.find(x=>x.name===d.name);
 ck("donor actual source "+d.name,original.sha===d.origin.git_blob&&pin(original.content).git_blob===d.origin.git_blob&&d.source.sha===original.sha&&d.source.content===original.content);
 ck("donor actual declaration "+d.name,!!q&&q.text===d.text&&q.text===n?.text&&q.private===n.private);
}

ck("original caller bound unchanged",header.includes("(hk : 4 ≤ k)")&&header.includes("(hW : 4 ≤ W)"));
for(const [j,v]of[[0,6],[1,3],[2,9]])ck("fixed current coefficient "+j,header.includes("(h"+j+" : columnSum d W "+j+" = "+v+")"));
ck("derived width not premise",raw.includes("6 ≤ W ∧")&&raw.includes("5 ≤ L ∧ L+1 = W")&&!header.includes("5 ≤ W")&&!header.includes("6 ≤ W"));
ck("both binary arms and upper carry retained",raw.includes("a ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1")&&!raw.includes("a = 0")&&!raw.includes("c = 0"));
const rows=[["p","W",1,"W","d","W",0,"[3,1,9+5*a]","[0,0,0,a]","[0,0,1,1]"],["q","W",2,"W","p","W",0,"[1,10,14+2*a]","[0,0,1,1]","[0,1,1,a]"],["r","L",3,"W","q","W",1,"[10,18,5+2*a+9*c]","[0,1,1,c]","[1,1,c,h]"],["s","L",4,"L","r","L",0,"[5,9,2+a+5*c]","[0,0,0,0]","[0,0,0,1-c]"]];
for(const [v,w,t,out,prior,pw,clock,prefix,lo,hi]of rows){
 const begin=raw.indexOf("Canonical (orbit 196 (k-"+t+")) "+v+" "+w),end=t<4?raw.indexOf("Canonical (orbit 196 (k-"+(t+1)+"))"):raw.length,part=raw.slice(begin,end);
 ck("same orbit row "+v,begin>=0&&end>begin);ck("actual admissibility "+v,part.includes("Admissible "+w+" (columnSum "+v+" "+w+")"));
 ck("exact width join "+v,part.includes("nextWidth (columnSum "+v+" "+w+") "+w+" = "+out));
 ck("whole column join "+v,part.includes("∀ i : Nat, i < "+out+" →")&&part.includes("nextColumns (columnSum "+v+" "+w+") "+w+" i = columnSum "+prior+" "+pw+" i"));
 ck("exact outgoing clock "+v,part.includes("carry (columnSum "+v+" "+w+") "+w+" = "+clock));
 ck("entire prefix "+v,part.includes("= "+prefix));
 ck("four low carry cuts "+v,part.includes("= "+lo)&&[0,1,2,3].every(i=>part.includes("carry (columnSum "+v+" "+w+") "+i)));
 ck("four reflected carry cuts "+v,part.includes("= "+hi)&&[1,2,3].every(i=>part.includes("carry (columnSum "+v+" "+w+") ("+w+"-"+i+")")));
}
const body=pub[0].text.slice(pub[0].text.indexOf(":=")+2),byName=n=>D.find(d=>d.name===n).text;
ck("four actual predecessor applications",(body.match(/\bactual_predecessor /g)||[]).length===4);
for(const [j,expr]of[[1,"actual_predecessor k W d"],[2,"actual_predecessor (k-1) W p"],[3,"actual_predecessor (k-2) W q"],[4,"actual_predecessor (k-3) L r"]])ck("previous selected row passed "+j,body.includes(expr));
for(const j of[2,3,4])ck("subtraction normalized "+j,body.includes("have hclock"+j+" : (k-"+(j-1)+")-1 = k-"+j+" := by omega"));
ck("first boundary reflection",body.includes("by_cases hf : W = 4")&&body.includes("columnSum_symmetric d W 1")&&body.includes("rw [hi,h1,h2] at hs"));
ck("postgrowth boundary before final adapter",body.includes("by_cases hf : L = 4")&&body.includes("columnSum_symmetric r L 1")&&body.includes("rw [hi,hr1,hr2] at hs")&&body.indexOf("have hL5")<body.indexOf("actual_predecessor (k-3)"));
for(const n of["growing_six_three_impossible","growing_three_one_impossible","growing_ten_eighteen_impossible"]){ck("growth exclusion exact emission "+n,byName(n).includes("growing_emission p L 1")&&byName(n).includes("rw [h1,hp0,hl1"));ck("growth exclusion closes by arithmetic "+n,byName(n).trimEnd().endsWith("omega"));}
ck("one-head nongrowth uses existing theorem",byName("pullback_one_ten_affine").includes("nongrowing_impossible p L ha hz h0"));
for(const n of["ng_nine_affine_after_ones","ng_final_affine","growing_ten_after_one","growing_fourteen_affine_third"])ck("finite carry split explicit "+n,byName(n).includes("rcases ")&&byName(n).includes("with rfl | rfl"));
for(const n of["ng_six","ng_three","ng_nine_after_zero_one","ng_one_after_zero_one","ng_nine_affine_after_ones","ng_ten","ng_final_affine","growing_ten_head","growing_ten_after_one","growing_fourteen_affine_third"])ck("scalar conjunction assembled "+n,byName(n).includes("exact ⟨"));
ck("failed OneNine helper absent",!S.includes("seven_third_after_seventeen"));
ck("all row fields passed to public conclusion",["hpc,hpa,hpwidth,hpcols,hpng","hqc,hqa,hqwidth,hqcols,hqng","hrc,hra,hrwidth,hrcols,hrg","hsc,hsa,hswidth,hscols,hsng"].every(t=>body.includes(t)));

const blockers=checks.filter(x=>!x.pass).map(x=>x.name),source={commit:I.pair,path:I.prefix+"/sources/SixThreeNineIncomingProfile.lean.txt",...pin(S)},audit={commit:I.pair,path:I.prefix+"/sources/ImportedAudit.lean.txt",...pin(A)};
return{schema:"p196-independent-source-api-review-v1",status:blockers.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95/Bowen",reviewer_agent:"/root",source_author:"/root/incoming_repair_gate",independent_of_source_author:true,authorship_disclosure:"Root proposed the earlier preliminary symbolic four-row chain. Incoming independently authored the paired Lean implementation. Root made no source or audit edits and independently reviewed the actual implementation, full caller contract and retained joins. This is a source review; native acceptance remains pending.",reviewed_commit:I.pair,source_documentary_snapshot:I.docs,module:M,endpoints:[name],source,audit,imports:["P196.Foundations.LychrelDigitSums"],options:["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"],full_audit:true,full_public_types:{[name]:full},full_expanded_types:{[name]:ar.trim()},raw_public_types:{[name]:raw},raw_expanded_types:{[name]:ar},full_expanded_audit_matches_public_type_byte_for_byte:raw===ar,raw_public_audit_types_equal:raw===ar,explicit_argument_counts:{[name]:names.length},public_argument_counts:{[name]:names.length},argument_order:{[name]:names},source_axiom_commands:[name],audit_axiom_commands:[name],source_axiom_commands_inside_namespace:true,required_future_native_axiom_allowlist:["propext","Quot.sound","Classical.choice"],native_axiom_output_status:"PENDING_NOT_INFERRED_FROM_SOURCE",checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,findings:I.findings,check_accounting:{fresh_static_checks:checks.length,manual_mathematical_findings:I.findings.length,author_checks_counted_as_peer:0,new_scalar_enumerations:0},source_correction_required:false,requested_source_changes:[],source_or_audit_edits_by_reviewer:false,native_acceptance:false,operations:{native:0,original_endpoints:0,binary_reads:0,validators:0,ref_mutations:0,new_scalar_enumerations:0},limitations:["No current compiled object or kernel replay is claimed.","The profile is necessary for an actual canonical row; it proves neither an occurrence nor an exclusion.","The twelve literal donor helpers retain original accepted bytes, but every new current theorem still requires native verification.","No first-palindrome, original196 entry or global P196 resolution is asserted."],original196_status:"UNDECIDED"};
}

