"use strict";
function order(x){return Array.isArray(x)?x.map(order):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])])):x;}
function eq(a,b){return JSON.stringify(order(a))===JSON.stringify(order(b));}
function flat(raw){
 const body=raw.slice(raw.indexOf(":\n")+2),out=[];let depth=0,current="";
 const emit=()=>{if(current.trim())out.push(current.trim());current="";};
 for(let i=0;i<body.length;i++){const c=body[i];
  if(c==="∃"&&depth===0){emit();const m=body.slice(i).match(/^∃ ([^,:]+)\s*:\s*([^,]+),/);if(!m)throw Error("Existential syntax");for(const n of m[1].trim().split(/\s+/))out.push("witness:"+n);i+=m[0].length-1;continue;}
  if(c==="∧"&&depth===0){emit();continue;}
  current+=c;if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;
 }emit();return out;
}
const items=p=>p.replace(/[⟨⟩\s]/g,"").split(",");
const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
function verify(T,E,H){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),J=k=>JSON.parse(T[k]);
 for(const e of E)ck("complete ordinary input "+e.key,eq(H(T[e.key]),pin(e)));
 const S=T["sources/TwoTenFifteenFourWidthClockSelection.lean.txt"],A=T["sources/ImportedAudit.lean.txt"],api=J("API_BINDINGS.json"),b=J("ACTUAL_SOURCE_BINDING.json"),t=J("RAW_PUBLIC_TYPES.json"),dep=J("DEPENDENCIES.json"),st=J("SOURCE_STATUS.json"),parent=J("parent_api"),a0=J("a0_api"),sib=J("sibling:API_BINDINGS.json"),ci=J("sibling:author_checks/CONSUMER_INTERFACE.json"),g=J("a0_genuine");
 const ns="P196.Actual196NongrowthAdjacency.TwoTenFifteenFourWidthClockSelection",names=["actual196_two_ten_fifteen_four_width_clock_selection","actual196_two_ten_fifteen_four_width_clock_bound"].map(n=>ns+"."+n),args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 const raw=Object.fromEntries([...S.matchAll(/^theorem ([A-Za-z_]\w*)([\s\S]*?) := by/gm)].map(m=>[ns+"."+m[1],m[2]+" "])),aud=[...A.matchAll(/^example([\s\S]*?) := by/gm)].map(m=>m[1]+" ");
 ck("exact two public and two private declarations",eq(Object.keys(raw),names)&&[...S.matchAll(/^private theorem /gm)].length===2);
 ck("complete raw source audit equality",aud.length===2&&names.every((n,i)=>raw[n]===aud[i]));
 for(const k of ["raw_public_types","raw_expanded_types"])ck("whole "+k,eq(api[k],raw)&&eq(b[k],raw)&&eq(t[k],raw));
 for(const k of ["full_public_types","full_expanded_types"])ck("whole "+k,eq(api[k],Object.fromEntries(names.map(n=>[n,raw[n].trim()])))&&eq(b[k],api[k]));
 ck("numeric2 imported endpoints and nine callers",api.explicit_imported_types===2&&names.every(n=>eq(api.argument_order[n],args)&&api.explicit_argument_counts[n]===9&&eq(api.calls[n],{name:n,args})));
 ck("complete two explicit audit calls",names.every(n=>A.includes("exact "+n+" "+args.join(" "))));
 ck("exact three imports",eq(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),api.imports)&&api.imports.length===3&&eq(api.imports,dep.imports.map(x=>x.module)));
 const pr=parent.raw_public_types[api.imports[0]+".actual196_two_ten_fifteen_four_width_selection"],ar=a0.raw_public_types[api.imports[1]+".actual196_ten_four_twelve_eighteen_four_predecessors"];
 ck("entire2098 parent plus209 append",H(pr).bytes===2098&&H(t.exact_append).bytes===209&&raw[names[0]]===pr+t.exact_append&&H(raw[names[0]]).bytes===2307);
 ck("minimal239 type has unchanged nine premises",H(raw[names[1]]).bytes===239&&raw[names[1]].slice(0,raw[names[1]].indexOf(":\n")+2)===pr.slice(0,pr.indexOf(":\n")+2)&&raw[names[1]].endsWith("10 ≤ W ∧ 15 ≤ k "));
 ck("sealed a0 full type reused",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.raw_public_types[api.imports[1]+".actual196_ten_four_twelve_eighteen_four_predecessors"]===ar);
 ck("sibling full consumer interface reused",sib.raw_public_types[ci.endpoint]===ci.full_raw_type&&ci.module===api.imports[2]&&eq(ci.explicit_argument_order,args));
 const fa=flat(ar),fs=flat(ci.full_raw_type),fp=flat(pr),fn=flat(raw[names[0]]),pa=items(t.projection_patterns.a0),ps=items(t.projection_patterns.sibling);
 ck("a0 outer43 exact clock position without inner branches",fa.length===43&&fa[41]==="13 ≤ k"&&fa[42].startsWith("((e = 0"));
 ck("a0 exact43-item projection",pa.length===43&&pa.every((x,i)=>x===(i===41?"hk13":"_"))&&S.includes(t.projection_patterns.a0));
 ck("sibling60 final two positions",fs.length===60&&fs[58]==="10 ≤ W"&&fs[59]==="15 ≤ k");
 ck("sibling exact60-item projection",ps.length===60&&ps.every((x,i)=>x===(i===58?"hW10":i===59?"hk15":"_"))&&S.includes(t.projection_patterns.sibling));
 const pi=items(t.full_parent_unpack),ni=items(t.full_current_unpack);
 ck("complete45 parent tuple retained in52 result",fp.length===45&&fn.length===52&&pi.length===45&&ni.length===52&&eq(pi,ni.slice(0,45))&&eq(ni.slice(45),["hAclock","hC","hL9","hW10","hk15","hW10case","hSmall"]));
 ck("actual prior pattern and full current return",T.parent_source.includes(t.full_parent_unpack)&&S.split(t.full_current_unpack).length-1===2);
 ck("both applications use SAME q clock and canonical witness",S.includes("ten_four_twelve_eighteen_clock ((k-1)-1) L q hcanQ")&&S.includes("ten_thirteen_twelve_eighteen_bounds ((k-1)-1) L q hcanQ"));
 ck("a0 uses existing b1 selection and c1",S.includes("have hb1 : b = 1 := hselectb ha0")&&S.includes("simp only [ha0,hb1,hc1"));
 ck("a1b1 uses both bits and same c1",S.includes("intro ha1 hb1")&&S.includes("simp only [ha1,hb1,hc1"));
 ck("two exact width guards from hL7",S.split("(Nat.le_trans (by decide : 5 ≤ 7) hL7)").length-1===2);
 ck("existing b0 clock19 width11 used directly",S.includes("obtain ⟨hL11,hk19⟩ := hB hb0"));
 ck("exhaustive bit cases",S.includes("by_cases ha0 : a = 0")&&S.includes("by_cases hb0 : b = 0")&&S.includes("have ha1 : a = 1 := by omega")&&S.includes("have hb1 : b = 1 := by omega"));
 ck("width10 branch restriction uses stronger L lower bounds",S.includes("have hL11 := (hB hb0).1")&&S.includes("have hL10 := (hC ha1 hb1).1")&&S.includes("have hW10case : W = 10 → a = 0 ∧ b = 1"));
 ck("small width restriction keeps b1",S.includes("have hSmall : W ≤ 11 → b = 1")&&raw[names[0]].endsWith("(W ≤ 11 → b = 1) "));
 ck("global L+1=W and minimal projection retained",t.full_parent_unpack.includes("hplus")&&S.includes("have hW10 : 10 ≤ W := by omega")&&S.includes("exact ⟨hW10,hk15⟩"));
 ck("actual source audit complete pins",eq(H(S),pin(api.source))&&eq(H(A),pin(api.audit)));
 ck("actual immutable source strings and tree",api.source_origin===b.reviewed_commit&&api.audit_origin===b.reviewed_commit&&b.reviewed_commit==="4a493b3f9284bb629461a42e5946b92384dd26ac"&&b.source_metadata.tree.sha===b.reviewed_tree);
 ck("actual source and audit leaves",b.actual_source_path.leaf.sha===api.source.git_blob&&b.actual_source_path.leaf.size===api.source.bytes&&b.actual_audit_path.leaf.sha===api.audit.git_blob&&b.actual_audit_path.leaf.size===api.audit.bytes);
 ck("fully qualified two axiom requests in each file",names.every(n=>S.includes("#print axioms "+n)&&A.includes("#print axioms "+n))&&[...S.matchAll(/^#print axioms /gm)].length===2&&[...A.matchAll(/^#print axioms /gm)].length===2);
 ck("no proof holes axioms unsafe code or evaluation",!/\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\s|^#(eval|reduce)\b/m.test(S+"\n"+A));
 ck("synchronous standard options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>S.includes("set_option "+x)&&A.includes("set_option "+x)));
 ck("native pending source and supplier qualifications",api.native_acceptance===false&&b.native_acceptance===false&&st.status==="SOURCE_ONLY_UNCOMPILED"&&st.source_paths_excluded_from_main_build===true&&dep.imports.every(x=>x.native_acceptance===false));
 ck("zero dedup matches and central assignment",st.deduplication.code_search_matches===0&&st.deduplication.issue_search_matches===0&&st.deduplication.issue===505);
 ck("P196 undecided",st.original196_status==="UNDECIDED");
 return {schema:"p196-width-clock-selection-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reference_count:E.length,reference_bytes:E.reduce((s,e)=>s+e.bytes,0),native_processes:0,Lean_compiler_invoked:false,old_diagnostic_replays:0,original_parser_invocations:0};
}
module.exports={verify};
