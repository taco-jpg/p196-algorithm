"use strict";
function checkFifth(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of E.references)C("whole ordinary input "+r.id,eq(H(T[r.id]),r.pin));
 const s=T.source,a=T.audit,A=JSON.parse(T.api),B=JSON.parse(T.binding),P=JSON.parse(T.provenance),X=JSON.parse(T.extension),R=JSON.parse(T.repair),old=T.original_source;
 C("actual current source",E.source_metadata.sha===A.source_origin_commit&&E.source_metadata.sha===B.source_commit&&E.source_metadata.tree.sha===B.source_tree);
 C("actual original audit",E.audit_metadata.sha===A.audit_origin_commit&&A.audit_origin_commit==="3e22ae201e95a7b8caeeca540f5d54dbc8ef767b");
 for(const [role,path]of [["source",E.source_path],["audit",E.audit_path]]){C("actual "+role+" path leaf",path.leaf.sha===H(T[role]).git_blob&&path.leaf.size===H(T[role]).bytes&&path.leaf.type==="blob"&&path.leaf.mode==="100644");C("whole "+role+" API pin",A[role].bytes===H(T[role]).bytes&&A[role].git_blob===H(T[role]).git_blob&&A[role].sha256===H(T[role]).sha256);}
 C("bound source origin strings",A.source_origin===A.source_origin_commit&&A.audit_origin===A.audit_origin_commit&&A.reviewed_commit===A.source_origin_commit&&A.source_identity_binding_pending===false);
 let inverse=s;for(const f of [...R.frames].reverse()){C("unique narrow width frame",inverse.split(f.after).length-1===f.count);inverse=inverse.replace(f.after,f.before);}
 C("whole original source inverse",inverse===old&&R.frames.length===1&&H(s).bytes-H(old).bytes===30);
 C("original audit wholly unchanged",a===T.original_audit);
 const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);C("sole parent source import",eq(imports,["P196.Actual196NongrowthAdjacency.TwoElevenNineOneIncoming"]));
 C("sole target audit import",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module]));
 const declarations=x=>[...x.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)].map((m,i,all)=>({name:m[1],text:x.slice(m.index,i+1<all.length?all[i+1].index:x.indexOf("\nend ",m.index)).trim(),header:x.slice(m.index,x.indexOf(":=",m.index))}));
 const now=declarations(s),prior=declarations(old),donor=declarations(T.helper_donor);
 C("all15 declaration headers literal",now.length===15&&eq(now.map(x=>x.header),prior.map(x=>x.header)));
 C("fourteen other whole declarations literal",now.filter(x=>x.name!=="actual196_one_five_thirteen_nine_five_predecessors").every(x=>x.text===prior.find(y=>y.name===x.name)?.text));
 for(const r of P.literal_helpers){const n=now.find(x=>x.name===r.name),d=donor.find(x=>x.name===r.name);C("literal accepted helper "+r.name,!!n&&!!d&&n.text===d.text&&H(n.text).sha256===r.sha256);}
 C("ten accepted helper declarations",P.literal_helpers.length===10);
 const union=JSON.parse(T.providers),supplier=union.providers.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions");
 C("accepted helper supplier exact",supplier.source.git_blob===H(T.helper_donor).git_blob&&supplier.source.sha256===H(T.helper_donor).sha256&&supplier.accepted_proof_replay_allowed===false);
 const ps=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:A.module+"."+m[1],raw:s.slice(m.index+m[0].length,s.indexOf(":=",m.index))}));
 const as=[...a.matchAll(/^example\b/gm)].map(m=>a.slice(m.index+m[0].length,a.indexOf(":=",m.index)));
 C("three complete endpoints/imported types",ps.length===3&&as.length===3&&eq(ps.map(x=>x.name),A.endpoints)&&A.explicit_imported_types===3);
 for(let i=0;i<3;i++){const p=ps[i],order=i===0?["p","L","ha","_hL","h0","h1","h2","h3"]:["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 C("complete public raw "+i,p.raw===A.raw_public_types[p.name]);C("complete imported raw "+i,as[i]===A.raw_expanded_types[p.name]);C("complete public trimmed "+i,p.raw.trim()===A.full_public_types[p.name]);C("complete imported trimmed "+i,as[i].trim()===A.full_expanded_types[p.name]);C("whole type identity and exact byte length "+i,p.raw===as[i]&&H(p.raw).bytes===[626,1215,6069][i]);C("literal explicit caller "+i,eq(A.argument_order[p.name],order)&&A.explicit_argument_counts[p.name]===order.length&&a.includes("exact "+p.name+" "+order.join(" ")));C("source/audit axiom commands "+i,s.split("#print axioms "+p.name).length===2&&a.split("#print axioms "+p.name).length===2);}
 const parentName="actual196_one_five_thirteen_nine_four_predecessors",pos=T.parent_source.indexOf("theorem "+parentName),parentType=T.parent_source.slice(pos+("theorem "+parentName).length,T.parent_source.indexOf(":=",pos));
 C("complete actual parent4980 type",pos>=0&&parentType===X.parent_raw_type&&H(parentType).bytes===4980);
 C("complete new6069 type",ps[2].raw===X.new_raw_type&&H(ps[2].raw).bytes===6069);
 C("whole1089-byte-insertion inverse preserves parent",X.new_raw_type.slice(0,X.insertion_offset_characters)+X.new_raw_type.slice(X.insertion_offset_characters+X.insertion.length)===X.parent_raw_type&&X.new_raw_type.slice(X.insertion_offset_characters,X.insertion_offset_characters+X.insertion.length)===X.insertion&&H(X.new_raw_type).bytes-H(X.parent_raw_type).bytes===1089);
 const parentReview=JSON.parse(T.parent_genuine);
 C("current parent genuine pins exact",parentReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&parentReview.source.git_blob===H(T.parent_source).git_blob&&parentReview.raw_public_types[P.parent.module+"."+parentName]===parentType);
 C("parent remains honestly native-pending",parentReview.native_acceptance===false&&P.parent.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("same parent field tuple50",X.old_proof_fields.length===50&&s.includes("hstepT,t,hcanT,haT,hngT,hnextT,hjoinT,hpreT,\n    hlowT,hhighT⟩ :="));
 C("same new field tuple26",X.new_proof_fields.length===26&&s.includes("hlowT,hhighT,hkT,hstepU,u,M,a,b,\n    c,e,hcanU,haU,hM,hMW,hab,hbb,\n    hcb,heb,hgU,hnextU,hjoinU,haeq,hbeq,hceq,\n    heeq,hpreU,hlowU,hhighU⟩"));
 C("one full parent application",s.split("TwoElevenNineOneIncoming."+parentName+"\n").length===2);
 C("retained t used in fifth invocation",s.includes("((((k-1)-1)-1)-1) (W-1) t hcanT (Nat.le_trans (by decide : 5 ≤ 8) hW8)\n      ht.1 ht.2.1 ht.2.2.1 ht.2.2.2"));
 C("all original50 fields reassembled",s.includes("exact ⟨hW9,hk,hstep,p,hcanP,haP,hgP,hnextP,\n    hjoinP,hpreP,hlowP,hhighP,hstepQ,q,hcanQ,haQ,\n    hngQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,hkQ,hstepR,\n    r,s,hs,hcanR,haR,hngR,hnextR,hjoinR,\n    hpreR,hlowR,hhighR,hcases,hs1,hW8,hclockR,hkR,\n    hstepT,t,hcanT,haT,hngT,hnextT,hjoinT,hpreT,"));
 C("nongrowing outer1 excluded by accepted bound",s.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"));
 C("actual reflected carry definitions retained",["let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","let e := carry p (L-4)"].every(x=>s.includes(x)));
 C("no let-bound rfl substitution in main incoming proof",s.includes("rcases ha01 with ha0 | ha1")&&!s.slice(s.indexOf("theorem admissible_one_five_nine_ten_incoming"),s.indexOf("theorem actual196_one_five_nine_ten_incoming")).includes("with rfl"));
 C("both new scalar lemmas have only Nat parameters",["one_five_nine_third_scalar\n    (x a b c : Nat)","one_five_nine_ten_fourth_scalar\n    (x b c e : Nat)"].every(x=>s.includes(x)));
 C("full growing profile and correlated vectors",ps[0].raw.includes("[10,4+9*a,5+9*b,5+9*c]")&&ps[0].raw.includes("[0,1,a,b,c]")&&ps[0].raw.includes("[1,a,b,c,e]"));
 C("four reflected carry identities",["a = carry p (L-1)","b = carry p (L-2)","c = carry p (L-3)","e = carry p (L-4)"].every(x=>ps[0].raw.includes(x)));
 C("actual predecessor width and complete join",ps[1].raw.includes("L+1 = W")&&ps[1].raw.includes("Canonical (orbit 196 (k-1)) p L")&&ps[1].raw.includes("∀ i : Nat, i < W"));
 C("fifth witness nested at exact earlier clock",ps[2].raw.includes("Canonical (orbit 196 (((((k-1)-1)-1)-1)-1)) u M")&&ps[2].raw.includes("M+1 = (W-1)")&&ps[2].raw.includes("nextColumns (columnSum u M) M i = columnSum t (W-1) i"));
 C("no assumed period return or global exclusion",!/\b(First228|Q228|periodic|False\.elim)\b/.test(ps.map(x=>x.raw).join("\n")));
 C("no admitted or unsafe declarations",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(a));
 C("no diagnostic or proof replay in review",E.scalar_diagnostic_executions===0&&E.original_requests===0&&E.native_processes===0);
 return{schema:"p196-one-five-nine-ten-root-whole-source-review-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false};
}module.exports={checkFifth};