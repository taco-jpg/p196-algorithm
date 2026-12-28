"use strict";
function checkObstruction(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 for(const r of E.references)C("whole ordinary reference "+r.id,pin(T[r.id],r.pin));
 const s=T.source,a=T.audit,A=JSON.parse(T.api),B=JSON.parse(T.binding),D=JSON.parse(T.dependency),V=JSON.parse(T.accepted),I=JSON.parse(T.author_inputs);
 C("actual source origin",E.source_metadata.sha===A.source_origin&&A.source_origin===A.audit_origin&&B.reviewed_commit===A.source_origin&&E.source_metadata.tree.sha===B.actual_commit.tree.sha);
 for(const role of ["source","audit"]){const p=E[role+"_path"];C("actual "+role+" leaf",p.chain[0].sha===E.source_metadata.tree.sha&&p.leaf.type==="blob"&&p.leaf.mode==="100644"&&p.leaf.sha===H(T[role]).git_blob&&p.leaf.size===H(T[role]).bytes);C("complete "+role+" source pin",pin(T[role],A[role])&&pin(T[role],B[role]));}
 C("author final actual subtree",E.final_metadata.sha==="adf73929efc457e93057b5c101cf1acc1e85e790"&&E.final_path.chain[0].sha===E.final_metadata.tree.sha&&E.final_path.leaf.sha==="1bf9cfa0299647b59014022799c4287e4fe89ebd");
 C("exact two verified imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),D.direct_lean_imports)&&eq(D.direct_lean_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 C("single audit module",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module]));
 C("whole accepted donor source",pin(T.donor,D.donor)&&H(T.donor).sha256===V.source_sha256&&H(T.donor).bytes===V.source_bytes&&pin(T.accepted,D.donor_acceptance));
 C("donor body equals explicit embedded input",T.donor===I.donor.content&&T.source===I.source&&T.audit===I.audit);
 const declarations=x=>[...x.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)].map((m,i,all)=>{let text=x.slice(m.index,i+1<all.length?all[i+1].index:x.indexOf("\nend ",m.index)).trim();text=text.replace(/\n\/--[\s\S]*?-\s*\/\s*$/,"").trim();return{name:m[1],text};});
 const ds=declarations(s),donor=declarations(T.donor);
 C("twenty literal donor declarations",D.literal_private_declarations.length===20);
 for(const r of D.literal_private_declarations){const n=ds.find(x=>x.name===r.name),d=donor.find(x=>x.name===r.name);C("literal accepted helper "+r.name,!!n&&!!d&&n.text===d.text&&pin(n.text,r.pin));}
 const publics=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...a.matchAll(/^example\b/gm)],expectedCounts=[7,8,9],expectedBytes=[197,211,222];
 C("three exact public endpoints",publics.length===3&&examples.length===3&&A.explicit_imported_types===3&&eq(publics.map(x=>A.module+"."+x[1]),A.endpoints));
 for(let i=0;i<3;i++){
  const ep=A.endpoints[i],pm=publics[i],em=examples[i],raw=s.slice(pm.index+pm[0].length,s.indexOf(":= by",pm.index)),eraw=a.slice(em.index+em[0].length,a.indexOf(":= by",em.index)),body=a.slice(a.indexOf(":= by",em.index),i+1<examples.length?examples[i+1].index:a.indexOf("#print axioms",em.index));
  C("full raw source audit type "+i,raw===eraw&&raw===A.raw_public_types[ep]&&raw===A.raw_expanded_types[ep]&&H(raw).bytes===expectedBytes[i]);
  C("trimmed full type maps "+i,A.full_public_types[ep]===raw.trim()&&A.full_expanded_types[ep]===raw.trim()&&B.full_public_types[ep]===raw.trim()&&B.raw_public_types[ep]===raw);
  const call=body.match(/\bexact ([A-Za-z0-9_.]+) ([^\n]+)/);C("complete explicit caller "+i,!!call&&call[1]===ep&&eq(call[2].trim().split(/\s+/),A.argument_order[ep])&&A.argument_order[ep].length===expectedCounts[i]&&A.explicit_argument_counts[ep]===expectedCounts[i]);
  C("source audit axiom commands "+i,s.split("#print axioms "+ep).length===2&&a.split("#print axioms "+ep).length===2);
 }
 const stripped=(s+"\n"+a).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 C("no proof escapes",!/\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b/.test(stripped.replace(/#print axioms[^\n]*/g,"")));
 C("closed implicit variables",s.includes("set_option autoImplicit false")&&a.includes("set_option autoImplicit false"));
 const get=n=>ds.find(x=>x.name===n)?.text||"";
 C("physical bound keeps binary reflected carries",get("admissible_one_five_ten_fourth_ge_five").includes("let a := carry p (L-1)")&&get("admissible_one_five_ten_fourth_ge_five").includes("let b := carry p (L-2)")&&get("admissible_one_five_ten_fourth_ge_five").includes("let c := carry p (L-3)"));
 C("physical bound uses admitted scalar helpers",get("admissible_one_five_ten_fourth_ge_five").includes("one_five_second_scalar")&&get("admissible_one_five_ten_fourth_ge_five").includes("one_five_ten_third_scalar")&&get("admissible_one_five_ten_fourth_ge_five").includes("one_five_ten_reflected_ge_five b c hbb hcb"));
 C("binary bound avoids let-carry substitution",get("one_five_ten_reflected_ge_five").includes("rcases hbCases with hb0 | hb1")&&get("one_five_ten_reflected_ge_five").includes("rw [hb0]")&&get("one_five_ten_reflected_ge_five").includes("rw [hb1]"));
 C("first row preserves both wraps",get("incoming_ten_four_three_nine_profile").includes("[5,2,1,9+5*e]")&&get("incoming_ten_four_three_nine_profile").includes("[0,0,0,0,e]")&&get("incoming_ten_four_three_nine_profile").includes("[0,0,0,1,1]")&&get("incoming_ten_four_three_nine_profile").includes("refine ⟨carry p 4,he,hng"));
 C("second row preserves same bit",get("incoming_five_two_one_nine_plus_five_profile").includes("[2,11,0,4+3*e]")&&get("incoming_five_two_one_nine_plus_five_profile").includes("[0,0,1,0,0]")&&get("incoming_five_two_one_nine_plus_five_profile").includes("[0,1,0,0,1-e]"));
 C("third row preserves same bit",get("incoming_two_eleven_zero_four_plus_three_profile").includes("[1,5,10,1+2*e]")&&get("incoming_two_eleven_zero_four_plus_three_profile").includes("[0,0,0,1,0]")&&get("incoming_two_eleven_zero_four_plus_three_profile").includes("[0,0,1,0,1-e]"));
 const proof=get("actual196_ten_four_three_nine_impossible");
 C("three canonical predecessors",proof.split(":= actual_predecessor ").length===2&&proof.split("    actual_predecessor ").length===3);
 C("exact predecessor clocks",proof.includes("actual_positive_clock (k-1) W p hcanP hW")&&proof.includes("actual_positive_clock ((k-1)-1) W q hcanQ hW")&&proof.includes("(((k-1)-1)-1) W r hcanR hW"));
 for(const name of ["P","Q","R"]){C("same width and full join "+name,proof.includes("[nextWidth,hng"+name+",if_pos rfl] using hnext"+name)&&proof.includes("hjoin"+name+" 0")&&proof.includes("hjoin"+name+" 1")&&proof.includes("hjoin"+name+" 2")&&proof.includes("hjoin"+name+" 3"));}
 C("both bit alternatives retained to contradiction",proof.includes("incoming_five_two_one_nine_plus_five_profile (columnSum q M) M e haQ hM he")&&proof.includes("incoming_two_eleven_zero_four_plus_three_profile (columnSum r N) N e haR hN he")&&!proof.includes("subst e")&&!proof.includes("e = 0"));
 C("same terminal canonical row supplies lower bound",proof.includes("actual196_one_five_ten_fourth_ge_five\n    (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1")&&proof.includes("simpa only [hr.2.2.2] using hbound")&&proof.includes("exact terminal_small_fourth_contradiction e he hsmall"));
 C("terminal contradiction has no extra hypotheses",get("terminal_small_fourth_contradiction").includes("(e : Nat) (he : e ≤ 1) (hbound : 5 ≤ 1+2*e) : False := by\n  omega"));
 C("no native credit",A.native_acceptance===false&&B.native_acceptance===false&&D.new_lean_executions===0&&E.operations.native_processes===0&&E.operations.archive_requests===0);
 return{schema:"p196-root-ten-four-three-nine-focused-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_processes:0,scalar_diagnostic_executions:0};
}module.exports={checkObstruction};
