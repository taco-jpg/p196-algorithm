"use strict";
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s/g,"");
function decls(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)],o={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length);const cut=t.search(/\n(?:\/--|end P196\.|#print axioms)/);if(cut>=0)t=t.slice(0,cut);const j=t.indexOf(":=");o[m[1]]={private:m[0].startsWith("private "),text:t.trimEnd()+"\n",header:t.slice(0,j),raw:t.slice(m[0].length,j),proof:t.slice(j+2).trim()};}return o;}
function head(raw){let depth=0,start=-1,names=[];for(let i=0;i<raw.length;i++){const c=raw[i];if(c==="("||c==="{"){if(depth++===0)start=i+1;}else if(c===")"||c==="}"){if(--depth===0){const m=raw.slice(start,i).match(/^\s*([A-Za-z0-9_\s]+)\s*:/);if(!m)throw Error("binder");names.push(...m[1].trim().split(/\s+/));}}else if(c===":"&&depth===0)return{names,result:raw.slice(i+1).trim()};}throw Error("conclusion");}
module.exports=function check(I,H){
const checks=[],c=(id,ok)=>checks.push({id,pass:!!ok}),t=id=>I.files[id].text,j=id=>JSON.parse(t(id)),P=I.config,E=I.expected;
for(const[id,r]of Object.entries(I.files))c("whole-ref:"+id,eq(H(r.text),r.pin));
const s=t("source"),old=t("source_before"),audit=t("audit"),A=j("api"),G=j("prior_genuine"),D=j("PATCHES.json"),S=decls(s),T=decls(old),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
c("current-pin",eq(H(s),pin(A.source))&&eq(H(s),D.current_pin));
c("before-pin",eq(H(old),pin(D.baseline))&&eq(H(old),pin(G.source)));
c("audit-pin",eq(H(audit),pin(A.audit))&&eq(H(audit),pin(G.audit)));
c("whole-source-sizes",H(s).bytes===33715&&H(old).bytes===33721&&H(audit).bytes===5227);
c("six-byte-delta",H(s).bytes-H(old).bytes===-6&&D.byte_delta===-6&&A.byte_delta===-6);
c("six-exact-lines",D.patches.length===6&&eq(D.patches.map(x=>x.line),E.patch_lines));
const beforeLines=old.split("\n"),afterLines=s.split("\n");c("line-count-literal",beforeLines.length===afterLines.length);
let fwd=[...beforeLines],inv=[...afterLines];
for(const[p,f]of D.patches.entries()){
c("frame-before:"+p,beforeLines[f.line-1]===f.before);c("frame-after:"+p,afterLines[f.line-1]===f.after);
c("single-a-deletion:"+p,f.before.replace("simpa only","simp only")===f.after&&H(f.before).bytes-H(f.after).bytes===1);
c("exact-rewrite-set:"+p,f.before===((p%2===0)?"  · simpa only [Nat.reduceAdd,hl0,hl1,hl2,hl3,hl4]":"  · simpa only [Nat.reduceAdd,hng,hh1,hh2,hh3,hh4]"));
fwd[f.line-1]=f.after;inv[f.line-1]=f.before;
}
c("whole-forward",fwd.join("\n")===s);c("whole-inverse",inv.join("\n")===old);
c("only-six-differing-lines",eq(beforeLines.map((x,i)=>x!==afterLines[i]?i+1:null).filter(x=>x!==null),E.patch_lines));
c("all39-headers",Object.keys(S).length===39&&eq(Object.keys(S),Object.keys(T)));
const changed=Object.keys(S).filter(n=>S[n].text!==T[n].text);
c("only-three-private-declarations",eq(changed,E.changed_declarations)&&changed.every(n=>S[n].private));
for(const n of Object.keys(S)){c("header:"+n,S[n].header===T[n].header);if(!changed.includes(n))c("literal-declaration:"+n,S[n].text===T[n].text);}
c("36-unrelated-declarations",Object.keys(S).length-changed.length===36);
for(const n of changed){
c("two-sites-in-private:"+n,(T[n].text.match(/^  · simpa only \[Nat\.reduceAdd,/gm)||[]).length===2);
c("complete-private-delta:"+n,T[n].text.replace(/^  · simpa only \[Nat\.reduceAdd,/gm,"  · simp only [Nat.reduceAdd,")===S[n].text);
c("unchanged-arithmetic-tail:"+n,T[n].proof.split("\n").filter(x=>!/^  · simpa only \[Nat\.reduceAdd,/.test(x)).join("\n")===S[n].proof.split("\n").filter(x=>!/^  · simp only \[Nat\.reduceAdd,/.test(x)).join("\n"));
}
const names=Object.keys(S).filter(n=>!S[n].private),endpoints=names.map(n=>A.module+"."+n),examples=[...audit.matchAll(/^example\b/gm)],maps={raw_public_types:{},raw_expanded_types:{},full_public_types:{},full_expanded_types:{}},args={},counts={},callers={};
c("two-current-public-endpoints",names.length===2&&examples.length===2&&eq(endpoints,A.endpoints)&&eq(endpoints,G.endpoints));
c("numeric-imported2",Number.isInteger(A.explicit_imported_types)&&A.explicit_imported_types===2&&G.explicit_imported_types===2);
for(const[i,n]of names.entries()){
const ep=endpoints[i],raw=S[n].raw,ar=audit.slice(examples[i].index+7,audit.indexOf(":=",examples[i].index)),stop=i+1<examples.length?examples[i+1].index:audit.indexOf("#print axioms",examples[i].index),callText=audit.slice(audit.indexOf(":=",examples[i].index)+2,stop).trim();
const call=callText.match(/^(P196\.[A-Za-z0-9_.]+)\s+([A-Za-z0-9_\s]+)$/);
const vals={raw_public_types:raw,raw_expanded_types:ar,full_public_types:raw.trim(),full_expanded_types:ar.trim()};
for(const[k,v]of Object.entries(vals)){maps[k][ep]=v;c("current-full-map:"+k+":"+n,A[k][ep]===v);c("prior-full-map:"+k+":"+n,G[k][ep]===v);}
args[ep]=head(raw).names;counts[ep]=args[ep].length;callers[ep]=call?call[2].trim().split(/\s+/):[];
c("full-public-proof-literal:"+n,S[n].text===T[n].text);c("raw-audit-type-equality:"+n,raw===ar&&raw===T[n].raw);
c("raw-byte-count:"+n,H(raw).bytes===E.raw_bytes[i]);c("nine-callers:"+n,counts[ep]===E.callers[i]);c("exact-audit-application:"+n,call&&call[1]===ep&&eq(callers[ep],args[ep]));
c("argument-order:"+n,eq(A.argument_order[ep],args[ep])&&eq(G.argument_order[ep],args[ep]));c("explicit-count:"+n,A.explicit_argument_counts[ep]===counts[ep]&&G.explicit_argument_counts[ep]===counts[ep]);
}
for(const role of ["source","audit"]){const f=I.files[role];c("entry-path:"+role,A[role].path===f.origin.path&&A[role].commit===f.origin.commit);for(const alias of [role+"_origin",role+"_origin_commit"])c("current-string-alias:"+alias,A[alias]===f.origin.commit&&typeof A[alias]==="string");}
c("original-audit-origin",A.audit.commit===E.before_commit&&G.audit.commit===E.before_commit);c("current-source-origin",A.source.commit===P.core&&A.source_origin===P.core);c("prior-source-origin",G.reviewed_commit===E.before_commit&&G.source.commit===E.before_commit);
const imports=x=>[...x.matchAll(/^import (\S+)$/gm)].map(y=>y[1]),prints=x=>[...x.matchAll(/^#print axioms (\S+)$/gm)].map(y=>y[1]);
c("imports-literal",eq(imports(s),imports(old))&&eq(imports(s),A.lean_imports)&&eq(imports(s),G.lean_imports));
c("options-literal",eq(s.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)));c("source-print-order",eq(prints(s),endpoints)&&eq(prints(s),prints(old)));c("audit-print-order",eq(prints(audit),endpoints));
const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");for(const word of ["sorry","admit","axiom","unsafe","partial"])c("no-placeholder:"+word,!new RegExp("\\b"+word+"\\b").test(clean));c("no-evaluation",!/^#(?:eval|reduce|synth)\b/m.test(clean));c("no-new-lint-relaxation",!/^set_option\s+.*(?:linter|warning)/m.test(clean));
const core=j("commit_core"),bound=j("commit_binding"),final=j("commit_final");
c("actual-source-commit",core.sha===P.core&&core.tree.sha===E.core_tree&&core.parents.length===1&&core.parents[0].sha==="9de89761479d68446ab8d09dadaed91fe22029ad");
c("actual-bound-author",bound.sha===P.binding&&bound.parents.length===1&&bound.parents[0].sha===P.core);
c("actual-final",final.sha===P.final&&final.tree.sha===E.final_tree&&final.parents.length===1&&final.parents[0].sha===P.binding);
for(const[mid,ids]of [["metadata_current_sources",["source","audit"]],["metadata_original_sources",["source_before","audit"]]]){
for(const id of ids){const base=I.files[id].origin.path.split("/").pop(),e=j(mid).find(x=>x.name===base),p=H(t(id));c("actual-contents-leaf:"+mid+":"+id,e&&e.type==="file"&&e.sha===p.git_blob&&e.size===p.bytes);}}
const st=j("source_tree");c("actual-final-source-tree",j("directory").find(x=>x.name==="sources")?.sha===st.sha);
for(const id of ["source","audit"]){const n=I.files[id].origin.path.split("/").pop(),e=st.tree.find(x=>x.path===n),p=H(t(id));c("actual-final-leaf:"+id,e&&e.mode==="100644"&&e.type==="blob"&&e.sha===p.git_blob&&e.size===p.bytes);}
const pe=j("metadata_prior_review").find(x=>x.name==="COMBINED_REVIEW.json");c("actual-baseline-genuine-leaf",pe&&pe.sha===H(t("prior_genuine")).git_blob&&pe.size===H(t("prior_genuine")).bytes);
c("historical-whole-genuine",G.schema==="p196-independent-source-api-review-v1"&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.checks_failed===0&&G.blockers.length===0&&G.checks_passed===170);
c("whole-genuine-literal-metadata",eq(pin(j("BASELINE_GENUINE.json").origin),H(t("prior_genuine")))&&j("BASELINE_GENUINE.json").origin.commit===E.prior_report_commit);
const F=j("NATIVE_FAILURE.json");c("saved-measured-scope",F.run_id===52400079200&&F.job_id===162085988298&&F.failed_stage==="06-compile"&&F.module===A.module&&F.failure_stage_diagnostics_are_not_native_acceptance===true);
c("six-saved-diagnostics",F.measured_diagnostics.length===6&&F.measured_diagnostics.every((x,i)=>x.includes(":"+E.patch_lines[i]+":4: error: try 'simp' instead of 'simpa'")));
c("acceptance-not-promoted",A.native_acceptance===false&&A.lean_compiler_invoked===false&&A.p196_resolved===false);
const AR=j("AUTHOR_REVIEW.json");c("actual-repair-author",AR.author==="Root95 /root"&&AR.source_core===P.core&&AR.current_checks_passed===40&&AR.current_checks_failed===0);
c("author-unchanged-scope",AR.changed_declarations===3&&AR.unchanged_declarations===36&&AR.total_headers===39&&AR.public_endpoints===2);
c("strict-adapter-schema",t("strict_adapter").includes('STANDARD = "p196-independent-source-api-review-v1"')&&t("strict_adapter").includes('reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"'));
const failed=checks.filter(x=>!x.pass);return{schema:"p196-native117-six-simpa-source-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,failed,checks,derived:{module:A.module,endpoints,...maps,argument_order:args,explicit_argument_counts:counts,audit_callers:callers,source_axiom_commands:prints(s),audit_axiom_commands:prints(audit),lean_imports:imports(s),changed_declarations:changed,unchanged_declarations:Object.keys(S).filter(n=>!changed.includes(n)),prior_whole_genuine:{origin:I.files.prior_genuine.origin,pin:I.files.prior_genuine.pin,checks_passed:G.checks_passed,checks_failed:G.checks_failed,rerun:false}}};
};
