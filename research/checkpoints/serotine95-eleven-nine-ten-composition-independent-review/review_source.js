function reviewTenComposition(I,U,G,decl){
const checks=[],ck=(name,v)=>checks.push({name,pass:v===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=s=>{const b=U.utf8encode(s),git_blob=G(b,U);return{bytes:b.length,sha256:U.sha256(b),git_blob,git_blob_sha1:git_blob};};
const S=I.source.content,A=I.audit.content,D=decl(S),pub=D.filter(x=>x.kind==="theorem"&&!x.private),M=I.module;
ck("fixed paired current source",I.pair==="8a3edf17432a022441402b87a2cd44d050d1b3e2");
for(const role of ["source","audit"]){const p=pin(I[role].content),wanted=I.api[role];ck(role+" immutable paired origin",wanted.commit===I.pair);ck(role+" complete bytes",p.bytes===wanted.bytes);ck(role+" SHA256",p.sha256===wanted.sha256);ck(role+" actual Git blob",p.git_blob===wanted.git_blob_sha1&&I[role].sha===p.git_blob);}
ck("one public theorem and no private declarations",D.length===1&&pub.length===1&&pub[0].name==="actual196_eleven_fourteen_nine_ten_predecessor_profile");
const f=M+"."+pub[0].name,raw=pub[0].raw_type,full=raw.trim(),ex=[...A.matchAll(/^example\b/gm)];
ck("one complete audit example",ex.length===1);
const ar=A.slice(ex[0].index+ex[0][0].length,A.indexOf(":=",ex[0].index)),header=raw.slice(0,raw.indexOf(" :\n")),names=[...header.matchAll(/\(([A-Za-z_][A-Za-z0-9_\s]*)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
ck("all nine explicit inputs in order",eq(names,["k","W","d","hk","hc","hW","h0","h1","h2"]));
ck("entire raw audit equals public type",raw===ar);
ck("entire trimmed audit equals public type",full===ar.trim());
ck("current API binds same complete raw type",raw===I.api.raw_public_types[f]&&ar===I.api.raw_expanded_types[f]);
ck("current API binds same complete trimmed type",full===I.api.full_public_types[f]&&full===I.api.full_expanded_types[f]);
ck("audit applies nine exact inputs",A.includes("exact "+f+" k W d hk hc hW h0 h1 h2\n"));
ck("three exact source imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),I.providers.map(p=>p.module)));
ck("audit imports only current target",eq([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[M]));
for(const [role,t,ns]of[["source",S,M],["audit",A,M+".ImportedAudit"]]){
ck(role+" unique namespace",eq([...t.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[ns]));
ck(role+" namespace closes",t.endsWith("end "+ns+"\n"));
for(const op of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck(role+" option "+op,t.includes("set_option "+op+"\n"));
ck(role+" one inside-namespace axiom command",(t.match(/^#print axioms /gm)||[]).length===1&&t.indexOf("#print axioms "+f)<t.indexOf("\nend "+ns));
ck(role+" no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(t));
}
const body=pub[0].text.slice(pub[0].text.indexOf(":= by")+5);
ck("three actual public calls",(body.match(/^\s+P196\.Actual196NongrowthAdjacency\./gm)||[]).length===3);
for(const p of I.providers){
for(const role of ["source","audit"]){const got=pin(p[role].content),want=p[role+"_pin"];ck(p.role+" "+role+" bytes",got.bytes===want.bytes);ck(p.role+" "+role+" sha256",got.sha256===want.sha256);ck(p.role+" "+role+" actual Git",got.git_blob===want.git_blob_sha1&&p[role].sha===want.git_blob_sha1);}
const n=p.used_endpoint.split(".").pop(),d=decl(p.source.content).find(d=>!d.private&&d.name===n),call=p.audit.content.indexOf("exact "+p.used_endpoint),ix=p.audit.content.lastIndexOf("\nexample",call),auditType=p.audit.content.slice(ix+8,p.audit.content.indexOf(":=",ix));
ck(p.role+" actual used declaration exists",!!d);
ck(p.role+" provider full imported audit equality",!!d&&d.raw_type.trim()===auditType.trim());
ck(p.role+" actual public application present",body.includes(p.used_endpoint+"\n"));
const peer=I.peers.map(x=>({locator:x,data:JSON.parse(x.actual.content)})).find(x=>x.data.reviewed_commit===p.source_pin.commit);
ck(p.role+" genuine current source peer exists",!!peer);
if(peer){const x=peer.locator,v=peer.data,pp=pin(x.actual.content);ck(p.role+" peer full bytes/hash",pp.bytes===x.bytes&&pp.sha256===x.sha256&&pp.git_blob===x.git_blob_sha1&&x.actual.sha===x.git_blob_sha1);ck(p.role+" peer source API PASS",v.status==="SOURCE_API_PASS_NATIVE_PENDING"&&v.checks_failed===0&&v.blockers.length===0);ck(p.role+" peer exact provider type",v.full_public_types[p.used_endpoint]===d.raw_type.trim());}
}
const rows=[
["W","W",0,[5,17,9],[0,0,1,1],[0,1,0,0]],
["W","W",0,[2,18,14],[0,0,1,1],[0,1,1,0]],
["W","W",0,[1,9,7],[0,0,0,0],[0,0,0,0]],
["(W-1)","W",1,[10,17,9],[0,1,1,1],[1,1,0,0]],
["(W-1)","(W-1)",0,[5,8,9],[0,0,0,0],[0,0,1,1]],
["(W-2)","(W-1)",1,[14,3,6],[0,1,0,0],[1,0,0,"h6"]],
["(W-2)","(W-2)",0,[7,1,13],[0,0,0,1],[0,0,1,0]],
["(W-2)","(W-2)",0,[3,10,16],[0,0,1,1],[0,1,1,0]],
["(W-3)","(W-2)",1,[12,"7+9*b","9+9*b"],[0,1,"b","b"],[1,"b","b","h9"]],
["(W-3)","(W-3)",0,[6,"3+5*b","9+5*e"],[0,0,0,"e"],[0,0,"1-b","1-b"]]];
const matches=[...raw.matchAll(/Canonical \(orbit 196 \(k-(\d+)\)\)/g)],compact=s=>s.replace(/\s+/g,"").replace(/∧$/,"");
ck("ten actual canonical rows",matches.length===10);
const fieldNames=["canonical","admissible","clock","next_width","complete_join","prefix","lower_cuts","reflected_cuts"];
for(let i=0;i<10;i++){
 const n=i+1,[w,tw,clock,pre,lo,hi]=rows[i],d="d"+n,target=n===1?"d":"d"+(n-1),c="columnSum "+d+" "+w,cr="carry ("+c+") ";
 const highIndices=[w,w==="W"?"(W-1)":"("+w+"-1)",w==="W"?"(W-2)":"("+w+"-2)",w==="W"?"(W-3)":"("+w+"-3)"];
 const fields=["Canonical (orbit 196 (k-"+n+")) "+d+" "+w,"Admissible "+w+" ("+c+")",cr+w+" = "+clock,"nextWidth ("+c+") "+w+" = "+tw,"(∀ i : Nat, i < "+tw+" → nextColumns ("+c+") "+w+" i = columnSum "+target+" "+tw+" i)","["+[0,1,2].map(j=>"("+c+") "+j).join(", ")+"] = ["+pre.join(",")+"]","["+[0,1,2,3].map(j=>cr+j).join(", ")+"] = ["+lo.join(",")+"]","["+highIndices.map(j=>cr+j).join(", ")+"] = ["+hi.join(",")+"]"];
 const actual=raw.slice(matches[i].index,i+1<10?matches[i+1].index:raw.length);
 ck("row "+n+" all eight exact complete fields",compact(actual)===compact(fields.join(" ∧ ")));
 ck("row "+n+" same time",Number(matches[i][1])===n);
 const fs=["c"+n,"a"+n,"g"+n,"w"+n,"j"+n,n===6?"p6zero":"p"+n,"l"+n,"r"+n].join(",");
 ck("row "+n+" all eight named proofs returned",body.includes(fs));
}
ck("target original canonical and prefix",header.includes("Canonical (orbit 196 k) d W")&&header.includes("0 = 11")&&header.includes("1 = 14")&&header.includes("2 = 9"));
ck("original guards",header.includes("(hk : 10 ≤ k)")&&header.includes("(hW : 4 ≤ W)"));
ck("same fourth provider application",body.includes("(k-4) (W-1) d4 hk32 c4 hWm1 hd40 hd41 hd42"));
ck("same sixth provider application",body.includes("(k-6) (W-2) x y d6 hkd31 c6 hWm2 hx hy hd60 hd61 hd62"));
ck("derived width lower bound",raw.includes("9 ≤ W ∧")&&body.includes("have hW9 : 9 ≤ W := by omega"));
for(const [id,equation] of [["ht5","(k-4)-1 = k-5"],["ht6","(k-4)-2 = k-6"],["ht7","(k-6)-1 = k-7"],["ht8","(k-6)-2 = k-8"],["ht9","(k-6)-3 = k-9"],["ht10","(k-6)-4 = k-10"]])ck("time "+id,body.includes("have "+id+" : "+equation+" := by omega")&&body.includes("rw ["+id));
ck("sixth all width-dependent fields rewritten",body.includes("rw [hw2] at a6 w6 j6 g6 p6 l6 r6"));
ck("last two all width-dependent fields rewritten",body.includes("rw [hw3] at a9 g9 w9 j9 p9 l9 r9 a10 g10 w10 j10 p10 l10 r10"));
ck("sixth bit substitutions",body.includes("subst x\n  subst y\n  subst c"));
ck("selected sixth prefix normalized",body.includes("simpa only [Nat.mul_zero,Nat.add_zero] using p6"));
ck("all residual bounds retained",raw.includes("h6 ≤ 1 ∧ b ≤ 1 ∧ h9 ≤ 1 ∧ h9 ≤ b ∧ e ≤ 1 ∧ b+e ≤ 1"));
const accepted=I.accepted_selected.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TenSeventeenNineIncomingProfile"),selected=I.providers.find(x=>x.role==="selected");
ck("actual selected source accepted",I.accepted_selected.identity.run_id===51973942418&&I.accepted_selected.checks_failed===0&&accepted?.source_sha256===selected.source_pin.sha256&&accepted.source_bytes===selected.source_pin.bytes&&accepted.explicit_imported_types===2);
ck("accepted selected stage trio",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
ck("accepted selected foundation axioms only",Object.values(accepted.observed_axioms).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
ck("manual mathematical findings present",I.findings.length===11&&I.findings.every(x=>x.status==="PASS"));
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-independent-source-api-review-v1",status:failed.length?"SOURCE_API_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95",reviewer_agent:"/root",source_author:"R126",independent_of_source_author:true,authorship_disclosure:"Root previously allocated the research direction and reviewed adjacent APIs; Root did not author or edit this paired composition, its proof, public statement or audit. Current review independently checks actual paired provider files, complete output and native/source status.",reviewed_commit:I.pair,source_documentary_snapshot:I.docs,module:M,endpoints:[f],source:{...I.api.source},audit:{...I.api.audit},imports:I.providers.map(p=>p.module),options:{autoImplicit:false,"Elab.async":false,maxRecDepth:100000,maxHeartbeats:4000000},full_audit:true,full_public_types:{[f]:full},full_expanded_types:{[f]:ar.trim()},raw_public_types:{[f]:raw},raw_expanded_types:{[f]:ar},full_expanded_audit_matches_public_type_byte_for_byte:raw===ar,raw_public_audit_types_equal:raw===ar,explicit_argument_counts:{[f]:9},public_argument_counts:{[f]:9},argument_order:{[f]:names},source_axiom_commands:[f],audit_axiom_commands:[f],source_axiom_commands_inside_namespace:true,required_future_native_axiom_allowlist:["propext","Quot.sound","Classical.choice"],native_axiom_output_status:"CURRENT_TARGET_NOT_INVOKED",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),findings:I.findings,check_accounting:{fresh_static_checks:checks.length,manual_mathematical_findings:I.findings.length,author_checks_counted_as_peer:0,new_scalar_enumerations:0},source_correction_required:false,requested_source_changes:[],source_or_audit_edits_by_reviewer:0,native_acceptance:false,operations:{original_endpoint_requests:0,native_calls:0,scalar_executions:0,binary_reads:0,ref_mutations:0},limitations:["Current composition and two direct source-reviewed suppliers still require original native verification.","This necessary history is not an occurrence, exclusion, first-palindrome or original196 closure."],original196_status:"UNDECIDED"};
}
