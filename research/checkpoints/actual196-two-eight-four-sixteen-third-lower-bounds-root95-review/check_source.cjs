"use strict";
function delimiters(s){
 const pairs={"(":")","[":"]","{":"}"},closing=new Set(Object.values(pairs)),stack=[],errors=[];
 let line=false,block=0,str=false,escape=false;
 for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
  if(line){if(c==="\n")line=false;continue;}
  if(block){if(c==="/"&&n==="-"){block++;i++;}else if(c==="-"&&n==="/"){block--;i++;}continue;}
  if(str){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c==='"')str=false;continue;}
  if(c==="-"&&n==="-"){line=true;i++;continue;}if(c==="/"&&n==="-"){block=1;i++;continue;}if(c==='"'){str=true;continue;}
  if(pairs[c])stack.push({c,i});else if(closing.has(c)){const t=stack.pop();if(!t||pairs[t.c]!==c)errors.push({i,c,top:t||null});}
 }
 return{balanced:!stack.length&&!errors.length&&!block&&!str,unclosed:stack,errors,block,str};
}

function verify(X,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=X.files,B=JSON.parse(F["ACTUAL_SOURCE_BINDING.json"]),A=JSON.parse(F["API_BINDINGS.json"]),I=JSON.parse(F["TYPE_INVENTORY.json"]),D=JSON.parse(F["DEPENDENCY_BINDINGS.json"]),P=JSON.parse(F["HELPER_PROVENANCE.json"]),M=X.metadata;
 const src=F["sources/TwoEightFourSixteenThirdLowerBounds.lean.txt"],aud=F["sources/ImportedAudit.lean.txt"];
 check("actual_current_core",M.core.sha==="b57d1dff2dc0bb40cb6aae829a7bee5baac54c50"&&B.source_commit===M.core.sha&&B.source_tree===M.core.tree.sha);
 check("actual_binding",M.binding.sha==="5e61428876a1df67bf511ae7dfe3f8b4a3407617"&&eq(M.binding.parents.map(x=>x.sha),[M.core.sha]));
 check("actual_core_subtree",M.core_path.leaf.sha===B.source_subtree&&M.core_tree.sha===B.source_subtree&&M.core_tree.truncated===false);
 check("actual_binding_subtree",M.binding_path.leaf.sha===M.binding_tree.sha&&M.binding_tree.truncated===false);
 for(const[n,s]of Object.entries(F)){const p=H(s),l=M.binding_tree.tree.find(l=>l.path===n);check("whole_actual_leaf:"+n,!!l&&l.sha===p.git_blob&&l.size===p.bytes&&l.mode==="100644");if(!["API_BINDINGS.json","ACTUAL_SOURCE_BINDING.json"].includes(n)){const q=M.core_tree.tree.find(l=>l.path===n);check("current_core_leaf:"+n,!!q&&q.sha===p.git_blob&&q.size===p.bytes);}}
 check("source_pin",eq(H(src),pin(A.source))&&eq(H(src),pin(B.source)));
 check("audit_pin",eq(H(aud),pin(A.audit))&&eq(H(aud),pin(B.audit)));
 check("complete_current_bytes",H(src).bytes===12518&&H(aud).bytes===1139);
 check("complete_source_delimiters",delimiters(src).balanced);check("complete_audit_delimiters",delimiters(aud).balanced);
 check("module_identity",A.module==="P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds"&&src.includes("namespace "+A.module+"\n"));
 const declarations=[...src.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];
 check("18declarations16private2public",declarations.length===18&&declarations.filter(x=>x[1]).length===16&&declarations.filter(x=>!x[1]).length===2);
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),union=JSON.parse(X.refs.union141);
 check("only_accepted_direct_imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"])&&eq(D.direct_imports,imports)&&D.unaccepted_lean_imports.length===0);
 for(const p of D.direct_accepted_providers){const q=union.providers.find(q=>q.module===p.module);check("accepted_full_provider:"+p.module,eq(p,q));const s=p.module.endsWith("Actual196OuterOneGlobal")?X.refs.outer:X.refs.foundation;check("accepted_source_identity:"+p.module,eq(H(s),pin(p.source)));}
 const outer=D.consumed_actual_api,needle="theorem actual196_outer_one_tail",ix=X.refs.outer.indexOf(needle)+needle.length,raw=X.refs.outer.slice(ix,X.refs.outer.indexOf(":=",ix));
 check("accepted_complete_tail_type",raw===outer.raw_type&&raw.trim()===outer.full_type&&eq(H(X.refs.outer),outer.source_pin));
 check("accepted_tail_callers",eq(outer.argument_order,["t","d","W","hc","hzero"])&&outer.explicit_argument_count===5&&eq(outer.current_callers,["(k-1)","p","W","hp","hp0'"]));
 check("same_canonical_tail_application",src.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n      (k-1) p W hp hp0'")&&src.includes("have hlower := (htail.2.2.2 hpos).1"));
 check("twelve_literal_helpers",P.literal_helpers.length===12&&P.new_private_declarations.length===4&&P.new_public_declarations.length===2);
 for(const p of P.literal_helpers){const old=(p.name==="growing_two_second"?X.refs.high:X.refs.donor).slice(p.start_utf16,p.end_utf16);check("complete_donor_helper:"+p.name,old===p.body&&eq(H(old),p.pin));check("literal_current_helper:"+p.name,src.includes(old));}
 const pub=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:A.module+"."+m[1],raw:src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length))})),ex=[...aud.matchAll(/^example\b/gm)].map(m=>aud.slice(m.index+m[0].length,aud.indexOf(":=",m.index+m[0].length)));
 check("two_public_endpoints",eq(pub.map(p=>p.name),A.endpoints)&&pub.length===2&&ex.length===2);check("raw179_180",eq(pub.map(p=>H(p.raw).bytes),[179,180]));
 for(let i=0;i<pub.length;i++){const p=pub[i];check("balanced_public:"+i,delimiters(p.raw).balanced);check("balanced_expanded:"+i,delimiters(ex[i]).balanced);check("exact_public_expanded:"+i,p.raw.trim()===ex[i].trim());for(const[label,a]of [["inventory",I],["actualAPI",A]]){check(label+"_raw_public:"+i,a.raw_public_types[p.name]===p.raw);check(label+"_raw_audit:"+i,a.raw_expanded_types[p.name]===ex[i]);check(label+"_full_public:"+i,a.full_public_types[p.name]===p.raw.trim());check(label+"_full_audit:"+i,a.full_expanded_types[p.name]===ex[i].trim());check(label+"_seven_callers:"+i,a.explicit_argument_counts[p.name]===7&&eq(a.argument_order[p.name],["k","W","d","hcanon","hW","h0","h1"]));}
 check("complete_call:"+i,aud.includes("exact "+p.name+" k W d hcanon hW h0 h1"));check("axiom_commands:"+i,src.split("#print axioms "+p.name).length===2&&aud.split("#print axioms "+p.name).length===2);
 check("only_canonical_width_and_first_two_columns:"+i,p.raw.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&!/\(h[234]/.test(p.raw));}
 for(const[k,v]of Object.entries(I))check("inventory_binding:"+k,eq(A[k],v));
 const bits=["have hh1z : carry p (L-1) = 0 := hh1.trans hy0","have hh2z : carry p (L-2) = 0 := hh2.trans hy1","p 2 = nextColumns p L 2 / 2","have hp0 : p 0 = 13 := by omega","have hl1 : carry p 1 = 1 := by omega","have hmod := Nat.mod_lt (p 1+1) (by decide : 0 < 10)","5 ≤ (6+9*a+b)%10","have hp0 : p 0 = 11 := by omega","have hl2 : carry p 2 = a := by","rw [hpjoin 2 (by omega)] at hp2","actual196_two_eight_third_ge_four (k-1) W p hp hW hp0' hp1'"];
 bits.forEach((s,i)=>check("reviewed_bridge:"+i,src.includes(s)));
 check("nongrowing_width_preserved_twice",(src.match(/simpa only \[nextWidth,if_pos hng\] using hpnext/g)||[]).length===2);
 check("positive_clock_before_predecessor_twice",(src.match(/actual_positive_clock k W d hcanon hW/g)||[]).length===2);
 check("positive_second_from_same_row",src.includes("have hp1' : columnSum p W 1 = 4")&&src.includes("have hpos : 0 < columnSum p W 1 := by omega"));
 check("four_sixteen_conclusion",pub[1].raw.trim().endsWith("8 ≤ columnSum d W 2"));
 check("two_eight_conclusion",pub[0].raw.trim().endsWith("4 ≤ columnSum d W 2"));
 const clean=(src+"\n"+aud).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const t of ["sorry","admit","native_decide","unsafe","implemented_by","extern"])check("no_"+t,!new RegExp("\\b"+t+"\\b").test(clean));
 check("no_assumed_declarations",!/^\s*(axiom|constant|opaque)\b/m.test(clean));
 check("no_eval_metaprogram",!/#eval|run_tac|elab\s|macro\s/.test(clean));
 check("source_only",B.status==="SOURCE_ONLY_UNCOMPILED"&&B.native_acceptance===false&&B.fixed_six_scope_changed===false);
 check("actual_author_final",M.final.sha==="a33fd0e06abf253eb06e25b6e8e0f743a7b2c697"&&M.final.tree.sha==="19583c4c81fe37d496b41c93662310255f447f71");
 check("final_subtree_complete",M.final_path.leaf.sha==="5ff7f840113943e0dbcebbb1de50c2dcbbd087cf"&&M.final_tree.sha===M.final_path.leaf.sha&&M.final_tree.truncated===false);
 for(const[n,s]of Object.entries(F)){const p=H(s),l=M.final_tree.tree.find(l=>l.path===n);check("author_final_preserves:"+n,!!l&&l.sha===p.git_blob&&l.size===p.bytes);}
 return{schema:"p196-root95-m192-source-api-checks-v1",passed:rows.filter(q=>q.pass).length,failed:rows.filter(q=>!q.pass).length,checks:rows,native_invocations:0,scalar_diagnostics:0,qualification:"Whole source/API and supplied theorem review; not native Lean acceptance."};
}
module.exports={verify,delimiters};
