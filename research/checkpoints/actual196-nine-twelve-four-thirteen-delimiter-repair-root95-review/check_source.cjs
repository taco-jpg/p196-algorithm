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
function declarations(s){const matches=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return matches.map((m,i)=>{const end=i+1<matches.length?matches[i+1].index:s.length,raw=s.slice(m.index,end),at=raw.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw,body:raw.slice(at),header:raw.slice(0,at)};});}
function verify(X,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),slim=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=X.files,B=JSON.parse(F["ACTUAL_SOURCE_BINDING.json"]),A=JSON.parse(F["API_BINDINGS.json"]),I=JSON.parse(F["TYPE_INVENTORY.json"]),D=JSON.parse(F["REPAIR_DELTA.json"]);
 const src=F["sources/NineTwelveFourThirteenIncomingCover.lean.txt"],aud=F["sources/ImportedAudit.lean.txt"],oldA=JSON.parse(X.prior.api),M=X.metadata;
 check("current_core",M.core.sha==="c6e81833421946e80b0db78e2774b2cc65d19571"&&M.core.tree.sha===B.source_tree&&B.source_commit===M.core.sha);
 check("core_parent",eq(M.core.parents.map(p=>p.sha),["0603b26938857bdecbc5daafb8480ac94995b003"]));
 check("current_binding",M.binding.sha==="e36906a6a3d61b409eb9e729edce3a93d63d1639"&&eq(M.binding.parents.map(p=>p.sha),[M.core.sha]));
 check("actual_core_subtree",M.core_path.leaf.sha===B.source_subtree&&M.core_tree.sha===B.source_subtree&&M.core_tree.truncated===false);
 check("actual_binding_subtree",M.binding_tree.sha===M.binding_path.leaf.sha&&M.binding_tree.truncated===false);
 check("actual_author_final",M.final.sha==="76e9e16eb3c8f476c57667efd8b0638997503957"&&M.final.tree.sha==="f6a3de420f38b267098a4fac134fbdbc9acaba66"&&M.final_path.leaf.sha==="ec8a3f4a65472e93f718d10fdbc314ed8de2aff7");
 for(const[name,text]of Object.entries(F)){const p=H(text),leaf=M.binding_tree.tree.find(l=>l.path===name);check("whole_actual_leaf:"+name,!!leaf&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&leaf.mode==="100644");if(!["API_BINDINGS.json","ACTUAL_SOURCE_BINDING.json"].includes(name)){const l=M.core_tree.tree.find(l=>l.path===name);check("unchanged_core_leaf:"+name,!!l&&l.sha===p.git_blob&&l.size===p.bytes);}}
 check("source_pin",eq(H(src),slim(A.source))&&eq(H(src),slim(B.source)));
 check("audit_pin",eq(H(aud),slim(A.audit))&&eq(H(aud),slim(B.audit)));
 check("source_bytes27324_audit3624",H(src).bytes===27324&&H(aud).bytes===3624);
 check("current_origin",A.source_origin===M.core.sha&&A.audit_origin===M.core.sha&&B.source_origin===M.core.sha&&B.audit_origin===M.core.sha);
 check("only_two_frames",D.frames.length===2&&D.frames.every(f=>f.occurrences===1&&f.byte_delta===1));
 for(const f of D.frames){const before=f.role==="source"?X.prior.source:X.prior.audit,after=f.role==="source"?src:aud;check("unique_forward:"+f.role,before.split(f.before).length===2&&before.replace(f.before,f.after)===after);check("unique_reverse:"+f.role,after.split(f.after).length===2&&after.replace(f.after,f.before)===before);check("one_closing_paren:"+f.role,f.after.replace("8))))) := by","8)))) := by")===f.before);check("new_balanced:"+f.role,delimiters(after).balanced);check("old_exactly_one_unclosed:"+f.role,delimiters(before).unclosed.length===1&&delimiters(before).errors.length===0);}
 const old=declarations(X.prior.source),cur=declarations(src);check("24declarations22private2public",cur.length===24&&cur.filter(d=>d.private).length===22&&cur.filter(d=>!d.private).length===2);
 check("declaration_order_unchanged",eq(old.map(d=>[d.name,d.kind,d.private]),cur.map(d=>[d.name,d.kind,d.private])));
 for(let i=0;i<cur.length;i++){check("literal_proof_body:"+cur[i].name,cur[i].body===old[i].body);if(cur[i].name!=="actual196_nine_twelve_four_thirteen_incoming_cover")check("whole_other_declaration:"+cur[i].name,cur[i].raw===old[i].raw);}
 const pubs=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:A.module+"."+m[1],raw:src.slice(m.index+m[0].length,src.indexOf(":=",m.index+m[0].length))}));
 const ex=[...aud.matchAll(/^example\b/gm)].map(m=>aud.slice(m.index+m[0].length,aud.indexOf(":=",m.index+m[0].length)));
 check("two_endpoints",eq(pubs.map(p=>p.name),A.endpoints)&&pubs.length===2&&ex.length===2);
 check("raw_types2478_284",eq(pubs.map(p=>H(p.raw).bytes),[2478,284]));
 for(let i=0;i<pubs.length;i++){const p=pubs[i];check("balanced_public:"+i,delimiters(p.raw).balanced);check("balanced_audit:"+i,delimiters(ex[i]).balanced);check("full_audit_equals_public:"+i,p.raw.trim()===ex[i].trim());for(const [label,api]of [["inventory",I],["boundAPI",A]]){check(label+"_raw_public:"+i,api.raw_public_types[p.name]===p.raw);check(label+"_raw_audit:"+i,api.raw_expanded_types[p.name]===ex[i]);check(label+"_full_public:"+i,api.full_public_types[p.name]===p.raw.trim());check(label+"_full_audit:"+i,api.full_expanded_types[p.name]===ex[i].trim());check(label+"_callers10:"+i,api.explicit_argument_counts[p.name]===10&&eq(api.argument_order[p.name],["k","W","d","u","hcanon","hW","hu","h0","h1","h2"]));}
 check("complete_explicit_audit_call:"+i,aud.includes("exact "+p.name+" k W d u hcanon hW hu h0 h1 h2"));check("source_and_audit_axiom_commands:"+i,src.split("#print axioms "+p.name).length===2&&aud.split("#print axioms "+p.name).length===2);}
 for(const k of ["module","endpoints","argument_order","explicit_argument_counts","calls","explicit_imported_types","full_type_count","source_axiom_commands","audit_axiom_commands"])check("unchanged_API:"+k,eq(A[k],oldA[k]));
 for(const[k,v]of Object.entries(I))check("bound_core_inventory:"+k,eq(A[k],v));
 check("old_raw_type_measured",oldA.raw_public_types[D.endpoint]===D.old_raw_type&&H(D.old_raw_type).bytes===2477);
 check("current_raw_type_measured",A.raw_public_types[D.endpoint]===D.current_raw_type&&H(D.current_raw_type).bytes===2478);
 check("width_type_literal",pubs[1].raw===oldA.raw_public_types[pubs[1].name]);
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("same_accepted_imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"]));
 const clean=(src+"\n"+aud).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const t of ["sorry","admit","native_decide","unsafe","implemented_by","extern"])check("no_"+t,!new RegExp("\\b"+t+"\\b").test(clean));
 check("no_unjustified_declarations",!/^\s*(axiom|constant|opaque)\b/m.test(clean));
 check("current_source_status",B.status==="SOURCE_ONLY_UNCOMPILED"&&B.native_acceptance===false&&B.proof_body_changes===0&&B.proposition_field_changes===0);
 check("prior_review_erratum_retained",JSON.parse(X.prior.erratum).status==="SOURCE_SYNTAX_CORRECTION_REQUIRED");
 return{schema:"p196-root95-m190-delimiter-repair-checks-v1",passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,checks:rows,native_invocations:0,qualification:"Complete repaired-source/API and exact correction review; no native acceptance."};
}
module.exports={verify,delimiters};
